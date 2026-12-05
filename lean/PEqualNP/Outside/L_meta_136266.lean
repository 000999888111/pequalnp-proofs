import PEqualNP.Defs.MetaComplexity
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace PEqualNP.Outside.L_meta_136266
section hz1
variable {R : ℕ → ℕ}
def op (d : Bool) (a b : ℕ) : ℕ := bif d then a ||| b else a &&& b
def Al (R : ℕ → ℕ) (d : Bool) (a b : ℕ) : Prop := (R a &&& R b) ≤ (bif d then 1 else 0)
def Z0 : ℕ → ℕ := fun _ => 0
inductive Sol (R : ℕ → ℕ) (m T : ℕ) : ℕ → Set ℕ → Prop
  | done {q : ℕ} {S : Set ℕ} : T ∈ S → Sol R m T q S
  | un {q : ℕ} {S : Set ℕ} {a : ℕ} : a ∈ S → Sol R m T q (insert (a ^^^ m) S) → Sol R m T (q + 1) S
  | bi {q : ℕ} {S : Set ℕ} {d : Bool} {a b : ℕ} : a ∈ S → b ∈ S → Al R d a b →
      Sol R m T q (insert (op d a b) S) → Sol R m T (q + 1) S
inductive Live (R : ℕ → ℕ) (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | stop : Live R m T 0 0 {T}
  | un {k t : ℕ} {a : ℕ} {U : Finset ℕ} : Live R m T k t (insert (a ^^^ m) U) →
      Live R m T (k + 1) (t + 1) (insert a U)
  | bi {k t : ℕ} {d : Bool} {a b : ℕ} {U : Finset ℕ} : a ≠ b → Al R d a b → Live R m T k t (insert (op d a b) U) →
      Live R m T (k + 1) t (insert a (insert b U))
def C (m : ℕ) (S : Set ℕ) : Set ℕ := S ∪ {0, m}
def Un (m a : ℕ) (S S' : Finset ℕ) : Prop := ∃ U, S = insert a U ∧ S' = insert (a ^^^ m) U
def Bi (R : ℕ → ℕ) (d : Bool) (a b : ℕ) (S S' : Finset ℕ) : Prop :=
  a ≠ b ∧ ∃ U, S = insert a (insert b U) ∧ S' = insert (op d a b) U ∧ Al R d a b
def Min (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := Live R m T k t S ∧ ∀ q < k, ¬ Sol Z0 m T q (C m S)
def phi (a n : ℕ) (X : Finset ℕ) : Finset ℕ := insert a (X.erase n)
abbrev Cst (n x : ℕ) : Prop := x &&& n = 0 ∨ x &&& n = n
def Im (n : ℕ) (S : Finset ℕ) : Set ℕ := (fun x => x &&& n) '' (S : Set ℕ)
def sepb (N : ℕ) (d : Bool) (w i : ℕ) : Bool :=
  bif d then xor (w.testBit i) (w.testBit (N + i)) else w.testBit i && !w.testBit (N + i)
def pos' (t : ℕ) : Bool := decide (0 < t)
def Uq (N : ℕ) (e : Bool) (S : Finset ℕ) (a i : ℕ) : Prop :=
  sepb N e a i = true ∧ ∀ c ∈ S, c ≠ a → sepb N e c i = false
end hz1
section hz2
variable {R : ℕ → ℕ}
variable {N m T : ℕ}
def Lg (N m T i : ℕ) : Prop := m.testBit i = true ∧ m.testBit (N + i) = true ∧ T.testBit i = true ∧ T.testBit (N + i) = false
def Ht (N m T : ℕ) (e : Bool) (S : Finset ℕ) (a b : ℕ) : Prop := ∃ i1 i2 j1 j2, Lg N m T i1 ∧ Lg N m T i2 ∧ Lg N m T j1 ∧ Lg N m T j2 ∧
  (∀ w ∈ S, w.testBit i1 = w.testBit i2) ∧ (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) ∧
  Uq N e S a i1 ∧ Uq N e S b i2 ∧ Uq N e S a j1 ∧ Uq N e S b j2 ∧ a.testBit i1 = a.testBit j1 ∧ b.testBit i2 = b.testBit j2
end hz2
section hz3
variable {R : ℕ → ℕ}
open Finset in
def Acc (n T k b : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ U ⊆ S, ∀ q, q + b < k + ∑ w ∈ S \ U, D w → ¬ Sol Z0 n (T &&& n) q (C n (Im n U))
inductive Kd
  | N | K0 | KA | KC
def Kd.ok (n : ℕ) (d : Bool) (a c : ℕ) : Kd → Prop
  | .N => True
  | .K0 => Cst n (op d a c)
  | .KA => op d a c &&& n = a &&& n
  | .KC => op d a c &&& n = c &&& n
def Kd.del (la lc : ℕ) : Kd → ℕ
  | .N => 0
  | .K0 => 1 + la + lc
  | .KA => 1 + lc
  | .KC => 1 + la
def Kd.out (la lc : ℕ) : Kd → ℕ
  | .N => 1 + la + lc
  | .K0 => 0
  | .KA => la
  | .KC => lc
def Kd.kpa (x : ℕ) : Kd → ℕ
  | .N => 0
  | .K0 => x
  | .KA => 0
  | .KC => x
def Kd.kpc (x : ℕ) : Kd → ℕ
  | .N => 0
  | .K0 => x
  | .KA => x
  | .KC => 0
structure DStep (κ : Kd) (D D' : ℕ → ℕ) (g a c : ℕ) (S' : Finset ℕ) : Prop where
  hg : D' g ≤ κ.out (if a ∈ S' then 0 else D a) (if c ∈ S' then 0 else D c)
  ha : a ∈ S' → D' a ≤ κ.kpa (D a)
  hc : c ∈ S' → D' c ≤ κ.kpc (D c)
  ho : ∀ w ∈ S', w ≠ g → w ≠ a → w ≠ c → D' w ≤ D w
structure W where
  s : Nat
  a : Nat
  b : Nat
  c : Nat
  r : Nat
  d : Nat
structure Cm where
  a : List Nat
  b : List Nat
def NN : Nat := 1899
def AA : Nat := 0x3ffff7efdffffdf7fffefdfbffffbefbefbf7bffff7effffdfbefbffff7fffefbf7deffffdffffbefdf7befbdf7bbffff7fffefbf7deffffdffffbefdf7befbdf7bbffff7dfbf7bffff7efbf7bef7bdbffff7dfbf7bffff7efbf7bef7bdbddef6f7bbdbb6dffeaaaaaaaaab5b5556b7ffffd5555555556dab6fffffb6db6db6db6fffffb6db6db6db6fffffb6db5b5b5b6d6d6d6b5b5b5ad6d6d6b6db6d56d6b5b6d6ab6b5adb6b55b5ad6fffffb6bffffedb6daaadb6b6d6d556db5b6b6aab6fffffb5b6bffffedb6db6db6db7ffffdb6dadadadb6db5b5b5b6db7ffffd6d6d7ffffdfffff0000000000000000
def HX : Nat := 0x15555555554a4aaa94800002aaaaaaaaa9254900000492492492490000049249249249000004924a4a4a492929294a4a4a5292929492492a9294a49295494a52494aa4a5290000049400001249255524949292aa924a49495549000004a49400001249249249248000024925252524924a4a4a49248000029292800002000000000000000000000
def HY : Nat := 0x4000081020000208000102040000410410408400008100002041040000800010408210000200004102084104208440000800010408210000200004102084104208440000820408400008104084108424000082040840000810408410842422109084424492000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
end hz3
noncomputable section hz4
variable {R : ℕ → ℕ}
def st (n : Nat) (f : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f m) (Nat.succ n)
def sp (d : Bool) (l s : Nat) : Nat :=
  Nat.land (Nat.xor s (Nat.land (Nat.shiftRight s NN) l)) (Bool.rec (motive := fun _ => Nat) (Nat.land s l) l d)
def cov (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Nat.lor (sp d l w.s) ih) v
def twice (d : Bool) (l : Nat) (v : List W) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.land (sp d l w.s) (cov d l t)) ih) v
def hit (f e : Nat) : Bool := (Bool.rec (motive := fun _ => Bool) ((Bool.rec (motive := fun _ => Bool) (true) (false) (Nat.beq (Nat.land (Nat.land f e) HY) 0))) (false) (Nat.beq (Nat.land (Nat.land f e) HX) 0))
def hits (f : Nat) (m : List Nat) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun e _ ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (hit f e))) (m))
def flag (d : Bool) (l o : Nat) (w : W) : Nat := Nat.add (Nat.land (sp d l w.s) o) AA
def rect (d : Bool) (l o : Nat) (v : List W) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => false)
    (fun w _ ih m => (Bool.rec (motive := fun _ => Bool) (ih (flag d l o w :: m)) (true) (hits (flag d l o w) m))) v
def app (x y : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) y (fun e _ ih => e :: ih) x
def join (k : List Cm → Bool) (f : Nat) (cs : List Cm) : List Nat → List Nat → List Cm → Bool :=
  List.rec (motive := fun _ => List Nat → List Nat → List Cm → Bool) (fun S O R => k (⟨S, O⟩ :: R))
    (fun c _ ih S O R => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (ih S O (c :: R)) (ih (app c.a S) (app c.b O) R) (hits f c.b))
      (Bool.rec (motive := fun _ => Bool) (ih (app c.b S) (app c.a O) R) true (hits f c.b)) (hits f c.a)) cs
def bip (l o : Nat) (v : List W) : List Cm → Bool :=
  List.rec (motive := fun _ => List Cm → Bool) (fun _ => false)
    (fun w _ ih cs => (fun f => join ih f cs [f] [] []) (flag false l o w)) v
def anyE (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun f t ih => Bool.rec (motive := fun _ => Bool) ih true (hits f t)) m
def rmF (f : Nat) (m : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e t ih => Bool.rec (motive := fun _ => List Nat) (e :: ih) t (hit f e)) m
def star (m : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun f t ih => Bool.rec (motive := fun _ => Bool) ih
  (Bool.rec (motive := fun _ => Bool) true (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) true false (anyE (rmF f t))) false (hits f (rmF f t))) (anyE t)) (hits f t)) m
def flk (l o : Nat) (v : List W) : (List Nat → Bool) → Bool :=
  List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k []) (fun w _ ih k => (fun f => ih (fun r => k (f :: r))) (flag false l o w)) v
def rm (x y : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (ih h) (Nat.beq w.s y)) (ih h) (Nat.beq w.s x)) v
def ins (o : W) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [o]) (fun w t ih h => Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (h (o :: w :: t)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s)) v
def child (f : Nat → List W → Bool) (g : Nat) (kb : Bool) (mk : (List W → Bool) → Bool) (z : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (st z (fun z => mk (f z))) false kb) (Nat.beq (Nat.land z g) g)
def laneL (w : Nat) (L : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih w) d) L
def WL (N : Nat) : Nat := Nat.succ (Nat.mul 2 N)
def FM2 (N : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.mul 2 N)) 1
def R16 (N : Nat) : Nat := laneL (WL N) (List.replicate 16 1)
def MM16 (N : Nat) : Nat := laneL (WL N) (List.replicate 16 (FM2 N))
def GG16 (N : Nat) : Nat := laneL (WL N) (List.replicate 16 (Nat.pow 2 (Nat.mul 2 N)))
def MD16 (N : Nat) : Nat := Nat.sub (Nat.pow 2 (WL N)) 32
def U16 : Nat := laneL 5 (List.replicate 16 1)
def zflG (N np q nc : Nat) : Nat := Nat.land (Nat.sub U16 (Nat.mod (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land q (FM2 N)) (R16 N)) np) (MM16 N)) (GG16 N)) (Nat.mul 2 N)) (MD16 N))) nc
def zfl (np q nc : Nat) : Nat := zflG NN np q nc
def MU (f : Nat) : Nat := Nat.mul 31 f
def rmk (sa : Nat) (ka : Bool) (da : Nat) (sc : Nat) (kc : Bool) (dc : Nat) (v : List W) : (List W → Bool) → Bool :=
  List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h []) (fun w _ ih h => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (ih (fun r => h (w :: r))) (Bool.rec (motive := fun _ => Bool) (ih h) (st dc fun d => W.rec (motive := fun _ => Bool) (fun s a b c r0 _ => ih (fun r => h (⟨s, a, b, c, r0, d⟩ :: r))) w) kc) (Nat.beq w.s sc))
    (Bool.rec (motive := fun _ => Bool) (ih h) (st da fun d => W.rec (motive := fun _ => Bool) (fun s a b c r0 _ => ih (fun r => h (⟨s, a, b, c, r0, d⟩ :: r))) w) ka) (Nat.beq w.s sa)) v
def rmkB (sa da sc dc d0 : Nat) (v : List W) (h : List W → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (rmk sa true da sc true dc v h) (h v) (Nat.beq d0 0)
def put (m s x y : Nat) (v : List W) (d : Nat) (h : List W → Bool) : Bool :=
  st s fun s => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (st x fun x1 => st y fun y1 => st (Nat.lor x y) fun w => st d fun d => ins ⟨s, x1, y1, w, 0, d⟩ v h) false (Nat.beq s m)) false (Nat.beq s 0)
def kids (c : Bool → ((List W → Bool) → Bool) → Nat → Bool) (e n z u w fA fC : Nat) (a c' : W) (oa oc ka kc kb : Bool) (mk : Nat → (List W → Bool) → Bool) : Bool :=
  (fun fN sA sC =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
        (c kb (fun h => mk fN (fun r => rmkB a.s (Nat.land sC a.d) c'.s (Nat.land sA c'.d) (Nat.add a.d c'.d) r h)) (Nat.sub (Nat.sub z a.c) c'.c))
        (Nat.ble (Nat.succ (Nat.succ n)) e)) true
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
          (c kc (fun h => mk (Nat.add fN (Nat.land (MU (Nat.add fN fA)) a.d)) (fun r => rmk a.s false 0 c'.s true (Nat.land sA c'.d) r h)) (Nat.sub (Nat.sub z (Nat.land sC a.d)) c'.c)) oa) true
        (Bool.rec (motive := fun _ => Bool) false
          (c ka (fun h => mk (Nat.add fN (Nat.land (MU (Nat.add fN fC)) c'.d)) (fun r => rmk a.s true (Nat.land sC a.d) c'.s false 0 r h)) (Nat.sub (Nat.sub z a.c) (Nat.land sA c'.d))) oc)) (Nat.ble (Nat.succ n) e))) true
      (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
        (c false (fun h => mk (Nat.add (Nat.add fN (Nat.land (MU (Nat.add fN fA)) a.d)) (Nat.land (MU (Nat.add fN fC)) c'.d)) (fun r => rmk a.s false 0 c'.s false 0 r h)) (Nat.sub (Nat.sub z (Nat.land sC a.d)) (Nat.land sA c'.d))) oc) oa))
  (Nat.sub (Nat.sub (Nat.sub u w) fA) fC) (MU (Nat.add w fA)) (MU (Nat.add w fC))
def mid (f : Nat → List W → Bool) (m g np e n z : Nat) (v : List W) (a c : W) (oa oc ka kc kb : Bool) (s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false
    ((fun u w => (fun nc => st (zfl np (Nat.xor a.s s) nc) fun eA => st (zfl np (Nat.xor c.s s) (Nat.sub nc eA)) fun eC =>
      Bool.rec (motive := fun _ => Bool) false
        (st (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) w) (Nat.add eA eC)) fun z =>
          kids (child f g) e n z u w (Nat.add eA (Nat.sub c.c (Nat.land c.c w))) (Nat.add eC (Nat.sub a.c (Nat.land a.c w))) a c oa oc ka kc kb (put m s x y v))
        (Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) w) (Nat.add eA eC)) g) g))
      (Nat.sub u (Nat.lor (Nat.lor a.c c.c) w))) (Nat.shiftRight g 4) (Nat.lor x y))
    (Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) (Nat.lor x y)) g) g)
def nck (d : Bool) (l C T : Nat) (kp : Bool) (a o : Nat) : Bool := Bool.rec (motive := fun _ => Bool)
  (Nat.beq (Nat.lor (Bool.rec (motive := fun _ => Nat) (Nat.lor T (Nat.xor C (Nat.land C (sp false l a)))) C kp) (sp false l o)) l) true d
def nots (f : Nat → Nat → List W → Bool) (K : Bool → Nat → Nat → Bool) (m g e n z q lo : Nat) (v r : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true (Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (st (Nat.sub z a.c) fun z => (fun u =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (st (Nat.xor a.s m) fun s => Bool.rec (motive := fun _ => Bool) false (st u fun d1 => ins ⟨s, a.b, a.a, a.c, 0, d1⟩ v (fun v => child (f s) g false (rmk a.s true 0 a.s true 0 v) (Nat.sub z a.c))) (K true a.s s))
          (Nat.beq (Nat.land (Nat.sub z a.c) g) g)) (Nat.ble (Nat.succ n) e)) true
        (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (st (Nat.xor a.s m) fun s => Bool.rec (motive := fun _ => Bool) false (st (Nat.add u a.d) fun d1 => ins ⟨s, a.b, a.a, a.c, 0, d1⟩ v (fun v => child (f s) g false (rmk a.s false 0 a.s false 0 v) z)) (K false a.s s))
          (Nat.beq (Nat.land z g) g)) (Nat.ble n e)))
      (Nat.sub (Nat.shiftRight g 4) a.c)) false (Nat.ble (Nat.succ a.s) lo)) false (Nat.beq (Nat.succ a.s) q))) r
def pos (t : Nat) : Bool := Nat.rec (motive := fun _ => Bool) false (fun _ _ => true) t
def wst (d : Bool) (l : Nat) (v : List W) : Nat := Nat.xor l (twice d l v)
def prd (t : Nat) (h : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) false (fun s _ => h s) t
def cv (d : Bool) (l : Nat) (v : List W) (b : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false b (Nat.beq (cov d l v) l)) b d
end hz4
section hz5
variable {R : ℕ → ℕ}
def Rep (v : List W) (S : Finset ℕ) : Prop := (v.map W.s).Nodup ∧ (v.map W.s).toFinset = S
def segsX : List (ℕ × ℕ) := [(63, 85), (85, 107), (107, 109), (109, 112), (112, 115), (115, 117), (117, 120), (120, 123), (123, 125), (125, 147), (147, 150), (150, 153), (153, 156), (156, 159), (159, 162), (162, 165), (165, 167), (167, 170), (170, 173), (173, 175), (175, 178), (178, 181), (181, 183), (183, 186), (186, 189), (189, 192), (192, 195), (195, 198), (198, 201), (201, 204), (204, 206), (206, 209), (209, 212), (212, 214), (214, 217), (217, 220), (220, 222), (222, 225), (225, 228), (228, 231), (231, 234), (234, 237), (237, 259), (259, 262), (262, 265), (265, 268), (268, 271), (271, 274), (274, 277), (277, 280), (280, 283), (283, 286), (286, 289), (289, 292), (292, 295), (295, 298), (298, 301), (301, 304), (304, 326), (326, 328), (328, 331), (331, 334), (334, 337), (337, 339), (339, 342), (342, 364), (364, 367), (367, 370), (370, 372), (372, 374), (374, 376), (376, 378), (378, 380), (380, 383), (383, 386), (386, 388), (388, 391), (391, 394), (394, 397), (397, 399), (399, 402), (402, 405), (405, 408), (408, 411), (411, 413), (413, 415), (415, 417), (417, 419), (419, 421), (421, 424), (424, 427), (427, 429), (429, 432), (432, 435), (435, 438), (438, 440), (440, 443), (443, 446), (446, 449), (449, 452), (452, 454), (454, 456), (456, 458), (458, 460), (460, 462), (462, 465), (465, 468), (468, 471), (471, 474), (474, 477), (477, 480), (480, 502), (502, 504), (504, 507), (507, 510), (510, 532), (532, 535), (535, 537), (537, 540), (540, 542), (542, 545), (545, 547), (547, 550), (550, 553), (553, 555), (555, 557), (557, 559), (559, 562), (562, 564), (564, 567), (567, 570), (570, 573), (573, 576), (576, 578), (578, 581), (581, 583), (583, 586), (586, 588), (588, 591), (591, 594), (594, 596), (596, 598), (598, 600), (600, 603), (603, 605), (605, 608), (608, 611), (611, 614), (614, 617), (617, 619), (619, 622), (622, 624), (624, 627), (627, 629), (629, 632), (632, 635), (635, 637), (637, 639), (639, 641), (641, 644), (644, 647), (647, 650), (650, 653), (653, 656), (656, 659), (659, 662), (662, 664), (664, 667), (667, 669), (669, 672), (672, 675), (675, 677), (677, 680), (680, 683), (683, 685), (685, 688), (688, 690), (690, 693), (693, 695), (695, 698), (698, 701), (701, 703), (703, 706), (706, 709), (709, 711), (711, 714), (714, 716), (716, 719), (719, 721), (721, 724), (724, 727), (727, 729), (729, 732), (732, 735), (735, 737), (737, 740), (740, 743), (743, 746), (746, 749), (749, 751), (751, 754), (754, 757), (757, 759), (759, 762), (762, 765), (765, 767), (767, 770), (770, 773), (773, 776), (776, 779), (779, 782), (782, 804), (804, 807), (807, 810), (810, 813), (813, 816), (816, 819), (819, 822), (822, 825), (825, 828), (828, 831), (831, 834), (834, 837), (837, 840), (840, 843), (843, 846), (846, 868), (868, 871), (871, 874), (874, 877), (877, 880), (880, 883), (883, 886), (886, 889), (889, 892), (892, 895), (895, 898), (898, 901), (901, 904), (904, 907), (907, 910), (910, 932), (932, 935), (935, 938), (938, 940), (940, 942), (942, 945), (945, 948), (948, 951), (951, 953), (953, 955), (955, 957), (957, 959), (959, 961), (961, 963), (963, 965), (965, 967), (967, 969), (969, 971), (971, 973), (973, 975), (975, 977), (977, 979), (979, 981), (981, 983), (983, 985), (985, 987), (987, 989), (989, 1011), (1011, 1014), (1014, 1016), (1016, 1019), (1019, 1021), (1021, 1023), (1023, 1025), (1025, 1027), (1027, 1029), (1029, 1031), (1031, 1034), (1034, 1037), (1037, 1039), (1039, 1042), (1042, 1044), (1044, 1046), (1046, 1048), (1048, 1050), (1050, 1052), (1052, 1054), (1054, 1056), (1056, 1058), (1058, 1060), (1060, 1062), (1062, 1064), (1064, 1066), (1066, 1068), (1068, 1070), (1070, 1072), (1072, 1074), (1074, 1076), (1076, 1078), (1078, 1080)]
def segsY : List (ℕ × ℕ) := [(1080, 1093), (1093, 1096), (1096, 1099), (1099, 1102), (1102, 1106), (1106, 1109), (1109, 1114), (1114, 1118), (1118, 1123), (1123, 1128), (1128, 1131), (1131, 1136), (1136, 1141), (1141, 1145), (1145, 1150), (1150, 1153), (1153, 1158), (1158, 1163), (1163, 1168), (1168, 1174), (1174, 1179), (1179, 1186), (1186, 1192), (1192, 1199), (1199, 1218), (1218, 1223), (1223, 1230), (1230, 1237), (1237, 1243), (1243, 1262), (1262, 1265), (1265, 1270), (1270, 1275), (1275, 1280), (1280, 1286), (1286, 1291), (1291, 1298), (1298, 1304), (1304, 1311), (1311, 1330), (1330, 1335), (1335, 1342), (1342, 1349), (1349, 1355), (1355, 1374), (1374, 1378), (1378, 1383), (1383, 1389), (1389, 1394), (1394, 1400), (1400, 1406), (1406, 1411), (1411, 1417), (1417, 1424), (1424, 1430), (1430, 1449), (1449, 1468), (1468, 1473), (1473, 1479), (1479, 1486), (1486, 1492), (1492, 1511), (1511, 1530), (1530, 1534), (1534, 1539), (1539, 1545), (1545, 1550), (1550, 1556), (1556, 1562), (1562, 1567), (1567, 1573), (1573, 1580), (1580, 1586), (1586, 1605), (1605, 1624), (1624, 1629), (1629, 1635), (1635, 1642), (1642, 1648), (1648, 1667), (1667, 1686), (1686, 1692), (1692, 1698), (1698, 1705), (1705, 1724), (1724, 1731), (1731, 1750), (1750, 1755), (1755, 1762), (1762, 1768), (1768, 1774), (1774, 1780), (1780, 1786), (1786, 1806), (1806, 1813), (1813, 1820), (1820, 1839), (1839, 1845), (1845, 1865), (1865, 1872), (1872, 1879), (1879, 1898)]
def segOk (s : ℕ × ℕ) : Bool := decide (s.1 < s.2) && decide (AA % 2 ^ s.2 + 2 ^ (s.1 + 1) = 2 ^ s.2 + AA % 2 ^ s.1) &&
  !AA.testBit s.1 && !AA.testBit s.2
def bitsOf (L : List (ℕ × ℕ)) : ℕ := L.foldr (fun s x => 2 ^ s.2 ||| x) 0
def Same (L : List (ℕ × ℕ)) (i j : ℕ) : Prop := ∃ s ∈ L, s.1 < i ∧ i < s.2 ∧ s.1 < j ∧ j < s.2
def Good (l s : ℕ) : Prop := (∀ i j, Same segsX i j → l.testBit i = true → l.testBit j = true → s.testBit i = s.testBit j) ∧
  (∀ i j, Same segsY i j → l.testBit i = true → l.testBit j = true → s.testBit (NN + i) = s.testBit (NN + j))
def pk (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (5 * j)
def isPk (n x : ℕ) : Prop := ∀ i, x.testBit i = true → i % 5 = 0 ∧ i / 5 < n
def fl (w : W) (j : ℕ) : ℕ := (w.c.testBit (5 * j)).toNat
def cnt (v : List W) (j : ℕ) : ℕ := (v.map (fun w => fl w j)).sum
structure WOk (P : List ℕ) (w : W) : Prop where
  pa : isPk P.length w.a
  pb : isPk P.length w.b
  ec : w.c = w.a ||| w.b
  ca : ∀ j < P.length, w.a.testBit (5 * j) = true → w.s &&& P.getD j 0 = 0
  cb : ∀ j < P.length, w.b.testBit (5 * j) = true → w.s &&& P.getD j 0 = P.getD j 0
def lane (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ j ∈ Finset.range n, f j * 2 ^ (w * j)
def fb (x j : ℕ) : ℕ := (x.testBit (5 * j)).toNat
structure StOk (P : List ℕ) (T l k z : ℕ) (v : List W) (S : Finset ℕ) : Prop where
  rep : Rep v S
  wok : ∀ w ∈ v, WOk P w
  good : ∀ w ∈ v, Good l w.s
  bud : ∃ (b : ℕ → ℕ) (D : ℕ → ℕ → ℕ), (∀ j < P.length, b j ≤ 15) ∧ (∀ j < P.length, Acc (P.getD j 0) T k (b j) (D j) S) ∧
    (∀ w ∈ v, w.d = pk P.length (fun j => D j w.s)) ∧ (∀ j < P.length, k + ∑ s ∈ S, D j s ≤ 20) ∧ z = pk P.length (fun j => 16 + b j - cnt v j)
structure Ctx (P : List ℕ) (l m g np T : ℕ) : Prop where
  lg : ∀ i, l.testBit i = true → Lg NN m T i ∧ AA.testBit i = true
  hP : ∀ j < P.length, P.getD j 0 &&& m = P.getD j 0 ∧ T &&& P.getD j 0 ≠ 0 ∧ T &&& P.getD j 0 ≠ P.getD j 0
  hg : g = pk P.length (fun _ => 16)
  hnp : ∃ f : ℕ → ℕ, (∀ j < 16, f j < 2 ^ (2 * NN)) ∧ np = lane (WL NN) 16 f ∧ ∀ j < P.length, j < 16 → P.getD j 0 &&& f j = P.getD j 0
inductive Shape (o a c : W) (v : List W) : Bool → Bool → List W → Prop
  | ff {r} : (a :: c :: r).Perm (o :: v) → Shape o a c v false false r
  | tf {r} : (c :: r).Perm (o :: v) → Shape o a c v true false r
  | ft {r} : (a :: r).Perm (o :: v) → Shape o a c v false true r
  | tt {r} : r.Perm (o :: v) → Shape o a c v true true r
def opW (d : Bool) (a c : W) : W := bif d then ⟨a.s ||| c.s, a.a &&& c.a, a.b ||| c.b, (a.a &&& c.a) ||| (a.b ||| c.b), 0, 0⟩
  else ⟨a.s &&& c.s, a.a ||| c.a, a.b &&& c.b, (a.a ||| c.a) ||| (a.b &&& c.b), 0, 0⟩
def wd (w : W) (d : ℕ) : W := ⟨w.s, w.a, w.b, w.c, w.r, d⟩
def upd (sa da sc dc : ℕ) (w : W) : W := bif Nat.beq w.s sa then wd w da else bif Nat.beq w.s sc then wd w dc else w
def kp (sa : ℕ) (ka : Bool) (sc : ℕ) (kc : Bool) (w : W) : Bool := bif Nat.beq w.s sa then ka else bif Nat.beq w.s sc then kc else true
def kdOf (fo FA FC : ℕ) : Kd := if fo = 1 then .K0 else if FA = 1 then .KA else if FC = 1 then .KC else .N
def fAo (e o c : ℕ) : ℕ := Nat.add e (Nat.sub c (Nat.land c o))
def fNo (u w fA fC : ℕ) : ℕ := Nat.sub (Nat.sub (Nat.sub u w) fA) fC
def notW (m : ℕ) (a : W) : W := ⟨a.s ^^^ m, a.b, a.a, a.c, 0, 0⟩
end hz5
noncomputable section hz6
variable {R : ℕ → ℕ}
def len (v : List W) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) v
def geo (w n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.add (Nat.shiftLeft ih w) 1) n
def LNN : Nat := Nat.mul 12 NN
def LN2 : Nat := Nat.mul 24 NN
def LN4 : Nat := Nat.mul 48 NN
def LM1 : Nat := Nat.mul 13 NN
def LM2 : Nat := Nat.mul 26 NN
def LM4 : Nat := Nat.mul 52 NN
def RL : Nat := geo NN 12
def PLN : Nat := Nat.pow 2 LNN
def AAR : Nat := Nat.mul AA RL
def HXR : Nat := Nat.mul HX (geo NN 84)
def HYR : Nat := Nat.mul HY (geo NN 84)
def MRR : Nat := Nat.mul (Nat.sub (Nat.pow 2 NN) (Nat.pow 2 64)) (geo NN 84)
def TOPR : Nat := Nat.shiftLeft (geo NN 72) LM1
def GMD : Nat := Nat.sub (Nat.pow 2 (Nat.sub NN 1)) 1
def pkd (d : Bool) (l : Nat) (v : List W) : Nat := List.rec (motive := fun _ => Nat) 0 (fun w t ih => Nat.lor (Nat.shiftLeft (sp d l w.s) (Nat.mul NN (len t))) ih) v
def dbl (m x : Nat) : Nat := Nat.lor x (Nat.shiftLeft x m)
def eg2 (G : Nat) : Nat := Nat.shiftRight (Nat.mod (Nat.land (Nat.land (Nat.add (Nat.land G HXR) MRR) (Nat.add (Nat.land G HYR) MRR)) TOPR) GMD) 1
def eg1 (F : Nat) : Nat := eg2 (Nat.land (dbl LN4 (dbl LN2 (dbl LNN F))) (dbl LM4 (dbl LM2 (dbl LM1 F))))
def edg (d : Bool) (l o : Nat) (v : List W) : Nat := eg1 (Nat.mod (Nat.add (Nat.land (pkd d l v) (Nat.mul o RL)) AAR) PLN)
def f12c (b : Nat) : Nat := Nat.land (Nat.lor b (Nat.shiftRight b 12)) 4095
def f12b (a : Nat) : Nat := f12c (Nat.lor a (Nat.shiftRight a 24))
def f12 (w : Nat) : Nat := f12b (Nat.lor w (Nat.shiftRight w 48))
def f13c (b : Nat) : Nat := Nat.land (Nat.lor b (Nat.shiftRight b 13)) 4095
def f13b (a : Nat) : Nat := f13c (Nat.lor a (Nat.shiftRight a 26))
def f13 (w : Nat) : Nat := f13b (Nat.lor w (Nat.shiftRight w 52))
def nbr (e S : Nat) : Nat := Nat.lor (f12 (Nat.land e (Nat.mul S 302268352895954163081217))) (f13 (Nat.land e (Nat.mul S 4723519685917965029377)))
def bfs (e : Nat) (fuel : Nat) : Nat → Nat → (Nat → Bool) → Bool := Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ _ _ => false)
  (fun _ ih A B k => st (Nat.lor A (nbr e B)) (fun a => st (Nat.lor B (nbr e a)) (fun b => Bool.rec (motive := fun _ => Bool) true
    (Bool.rec (motive := fun _ => Bool) (ih a b k) (k (Nat.lor a b)) (Nat.beq (Nat.lor A B) (Nat.lor a b))) (Nat.beq (Nat.land a b) 0)))) fuel
def nonb (e : Nat) (fuel : Nat) : Nat → Bool := Nat.rec (motive := fun _ => Nat → Bool) (fun _ => false)
  (fun _ ih r => Bool.rec (motive := fun _ => Bool) (bfs e 12 (Nat.gcd r 2048) 0 (fun c => ih (Nat.sub r (Nat.land r c)))) false (Nat.beq r 0)) fuel
def nonbip (e : Nat) : Bool := nonb e 12 (Nat.lor (f12 e) (f13 e))
def tch (i : Nat) : Nat := Nat.lor (Nat.mul i 302268352895954163081217) (Nat.mul i 4723519685917965029377)
def del (e i : Nat) : Nat := Nat.xor (Nat.lor e (tch i)) (tch i)
def ne0 (e : Nat) : Bool := Bool.rec (motive := fun _ => Bool) true false (Nat.beq e 0)
def kF (_ : Nat) : Bool := false
def kF2 (_ _ : Nat) : Bool := false
def kT2 (_ _ : Nat) : Bool := true
def tst1 (h : Nat) (F : (Nat → Bool) → (Nat → Nat → Bool) → Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) (F (fun i => ne0 (del h i)) kT2) false (nonbip h)
def tri5 (a L r : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (Nat.lor a (Nat.gcd L 4096)) r (Nat.beq L 0)
def tri4 (h i N k r : Nat) : Nat := tri5 (Nat.lor i k) (Nat.land (nbr h k) N) r
def tri3 (h i N M r : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (tri4 h i N (Nat.gcd M 4096) r) r (Nat.beq M 0)
def tri2 (h i N r : Nat) : Nat := tri3 h i N (Nat.land (nbr h N) N) r
def tri1 (h i r : Nat) : Nat := tri2 h i (nbr h i) r
def tri (h : Nat) (fuel : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
  (fun _ ih r => Bool.rec (motive := fun _ => Nat) (tri1 h (Nat.gcd r 2048) (ih (Nat.sub r (Nat.gcd r 2048)))) 0 (Nat.beq r 0)) fuel
def k1 (h i : Nat) : Bool := nonbip (del h i)
def k2 (h i j : Nat) : Bool := ne0 (del (del h i) j)
def k3 (h T i : Nat) : Bool := Bool.rec (motive := fun _ => Bool) (nonbip (del h i)) true (Nat.beq (Nat.land i T) 0)
def k4 (h T i j : Nat) : Bool := Bool.rec (motive := fun _ => Bool) true (ne0 (del (del h i) j)) (Nat.beq (Nat.land (Nat.lor i j) T) (Nat.lor i j))
def tst2 (h : Nat) (F : (Nat → Bool) → (Nat → Nat → Bool) → Bool) : Bool := st (tri h 12 (f12 h)) (fun T => Bool.rec (motive := fun _ => Bool) (F (k3 h T) (k4 h T)) (F (k1 h) (k2 h)) (Nat.beq T 0))
def tsn (d : Bool) (l e : Nat) (v : List W) (F : (Nat → Bool) → (Nat → Nat → Bool) → Bool) : Bool :=
  (fun n => (fun o => Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (F kF kF2) (st (edg false l o v) (fun h => tst2 h F)) (Nat.beq (Nat.succ (Nat.succ n)) e))
      (st (edg false l o v) (fun h => tst1 h F)) (Nat.beq (Nat.succ n) e))
    (Bool.rec (motive := fun _ => Bool) false (F kF kF2) (Nat.beq (edg d l o v) 0)) (Nat.beq n e)) (wst d l v)) (len v)
end hz6
section hz7
variable {R : ℕ → ℕ}
structure X where
  w : W
  s : Nat
  q : Nat
  u : Nat
  i : Nat
end hz7
noncomputable section hz8
variable {R : ℕ → ℕ}
def mkX (d : Bool) (l o : Nat) (v : List W) : List X :=
  List.rec (motive := fun _ => List X) [] (fun w t ih => ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o, Nat.shiftLeft 1 (len t)⟩ :: ih) v
def f0 (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (ia ic da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (h a c true true true true true s x y) (Nat.beq (Nat.lor da dc) 0)
def f1 (κ : Nat → Bool) (κ2 : Nat → Nat → Bool) (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (ia ic da dc s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (h a c false false true true false s x y) false (κ2 ia ic))
      (Bool.rec (motive := fun _ => Bool) (h a c false true false true (κ2 ia ic) s x y) (Bool.rec (motive := fun _ => Bool) (h a c false false true true false s x y) false (κ2 ia ic)) (κ ia)) (Nat.beq dc 0))
    (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (h a c true false true false (κ2 ia ic) s x y) (Bool.rec (motive := fun _ => Bool) (h a c false false true true false s x y) false (κ2 ia ic)) (κ ic))
      (h a c true true (κ ia) (κ ic) (κ2 ia ic) s x y) (Nat.beq dc 0))
    (Nat.beq da 0)
def f2 (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (ia ic da dc s x y : Nat) : Bool :=
  h a c (Nat.beq da 0) (Nat.beq dc 0) false false false s x y
def pair (h : W → W → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (a c : X) : Bool :=
  X.rec (motive := fun _ => Bool) (fun a s q u i => X.rec (motive := fun _ => Bool) (fun c s' q' u' j => Bool.rec (motive := fun _ => Bool)
    (h a c i j (Nat.land u q') (Nat.land u' q) (Nat.lor s s') (Nat.land a.a c.a) (Nat.lor a.b c.b)) true
    (h a c i j (Nat.xor (Nat.land u s') u) (Nat.xor (Nat.land u' s) u') (Nat.land s s') (Nat.lor a.a c.a) (Nat.land a.b c.b))) c) a
def scan (p : X → Bool) (xs : List X) : Bool := (List.rec (motive := fun _ => Bool) (false) (fun c _ jh => (Bool.rec (motive := fun _ => Bool) (jh) (true) (p c))) (xs))
def pairs (h : X → X → Bool) (xs : List X) : Bool :=
  (List.rec (motive := fun _ => Bool) (false) (fun a r ih => (Bool.rec (motive := fun _ => Bool) (ih) (true) (scan (h a) r))) (xs))
def pairsP (q : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (h a c) (false) (Nat.beq c.s q))) xs) (Nat.beq a.s q))) xs
def pairsQ (q q' : Nat) (h : X → X → Bool) (xs : List X) : Bool :=
  scan (fun a => (Bool.rec (motive := fun _ => Bool) (false) (scan (fun c => (Bool.rec (motive := fun _ => Bool) (false) (h a c) (Nat.beq c.s q'))) xs) (Nat.beq a.s q))) xs
def fr (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) ih (a :: ih) (Nat.beq a.w.r 0)) xs
def fs (xs : List X) : List X := List.rec (motive := fun _ => List X) [] (fun a _ ih => Bool.rec (motive := fun _ => List X) (a :: ih) ih (Nat.beq a.w.r 0)) xs
def pairsN (h : X → X → Bool) (xs : List X) : Bool :=
  Bool.rec (motive := fun _ => Bool) (scan (fun a => scan (h a) (fs xs)) (fr xs)) true (pairs h (fr xs))
def pairsS (h : X → X → Bool) (xs : List X) : Bool := pairs h (fs xs)
def nodeH (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (d : Bool) (l e n : Nat) (v : List W) (κ : Nat → Bool) (κ2 : Nat → Nat → Bool) (go : (X → X → Bool) → List X → Bool) : Bool :=
  (fun xs => Bool.rec (motive := fun _ => Bool) (go (pair (f0 h)) xs)
    (Bool.rec (motive := fun _ => Bool) (go (pair (f1 κ κ2 h)) xs) (go (pair (f2 h)) xs) (Nat.ble (Nat.succ (Nat.succ n)) e)) (Nat.ble n e))
    (mkX d l (wst d l v) v)
def node (f : Nat → List W → Bool) (d : Bool) (l m g np e n z : Nat) (v : List W) (κ : Nat → Bool) (κ2 : Nat → Nat → Bool) (go : (X → X → Bool) → List X → Bool) : Bool :=
  nodeH (mid f m g np e (Nat.pred n) z v) d l e n v κ κ2 go
def forb (fm fh s : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight fh (Nat.mod s fm)) 1) 1
def lof (v : List W) : Nat := List.rec (motive := fun _ => Nat) 0 (fun w _ ih => Bool.rec (motive := fun _ => Nat) ih w.s (Nat.beq w.r 0)) v
def mid1 (lo fm fh : Nat) (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (a c : W) (oa oc ka kc kb : Bool) (s x y : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (h a c oa oc ka kc kb s x y) false (forb fm fh s)) false (Nat.ble s lo)
def node1 (f : Nat → List W → Bool) (d : Bool) (l m g np fm fh lo e n z : Nat) (v : List W) (κ : Nat → Bool) (κ2 : Nat → Nat → Bool) (go : (X → X → Bool) → List X → Bool) : Bool :=
  nodeH (mid1 lo fm fh (mid f m g np e (Nat.pred n) z v)) d l e n v κ κ2 go
def mv (F : Nat → Nat → Nat → List W → Bool) (l m g np k t z : Nat) (v : List W) (κ : Nat → Bool) (κ2 : Nat → Nat → Bool) : Bool :=
  (fun n => Bool.rec (motive := fun _ => Bool) (prd t (fun s => nots (fun q z v => cv (pos s) l v (tsn (pos s) l (Nat.sub k s) v (fun κ κ2 =>
      Bool.rec (motive := fun _ => Bool) (prd s (fun s => nots (fun q' z v => cv (pos s) l v (tsn (pos s) l (Nat.sub (Nat.sub k 1) s) v (fun κ κ2 =>
          st (Nat.sub k 3) fun k3 => node (F k3 s) (pos s) l m g np (Nat.sub (Nat.sub k 2) s) (len v) z v κ κ2 (pairsQ q q'))))
          (nck (pos s) l (cov false l v) (twice false l v)) m g (Nat.sub (Nat.sub k 1) s) (len v) z (Nat.succ q) (Nat.xor q m) v v)) true
        (st (Nat.sub k 2) fun k2 => node (F k2 s) (pos s) l m g np (Nat.sub (Nat.sub k 1) s) (len v) z v κ κ2 (pairsP q)))))
      (nck (pos s) l (cov false l v) (twice false l v)) m g (Nat.sub k s) n z 0 0 v v)) true
    (st (Nat.sub k 1) fun k1 => node (F k1 t) (pos t) l m g np (Nat.sub k t) n z v κ κ2 pairsN)) (len v)
def look (l m g np : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tsn (pos t) l (Nat.sub (Nat.succ k) t) v (fun κ κ2 => mv ih l m g np k t z v κ κ2)) true (Nat.ble (len v) 1)) fuel
def look1 (l m g np fm fh K : Nat) (fuel : Nat) : Nat → Nat → Nat → List W → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List W → Bool) (fun _ _ _ _ => true)
    (fun _ ih k t z v => Bool.rec (motive := fun _ => Bool) (tsn (pos t) l (Nat.sub (Nat.succ k) t) v (fun κ κ2 =>
      Bool.rec (motive := fun _ => Bool) (mv (look l m g np k) l m g np k t z v κ κ2) true
        (st (Nat.sub k 1) fun k1 => st (lof v) fun lo => node1 (ih k1 t) (pos t) l m g np fm fh lo (Nat.sub k t) (len v) z v κ κ2 pairsS))) true (Nat.ble (len v) 1)) fuel
end hz8
section hz9
variable {R : ℕ → ℕ}
def Pos (v : List W) (w : W) (i : ℕ) : Prop := ∃ pre t, v = pre ++ w :: t ∧ t.length = i
structure KP (R : ℕ → ℕ) (m T k' t : ℕ) (S : Finset ℕ) (v : List W) (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool) : Prop where
  g1 : ∀ {d : Bool} {a b : ℕ} {S1 : Finset ℕ} {k0 : ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → a ∈ S1 → b ∉ S1 →
    ∀ w i, Pos v w i → w.s = a → κ (2 ^ i) = false
  g2 : ∀ {d : Bool} {a b : ℕ} {S1 : Finset ℕ} {k0 : ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → a ∈ S1 → b ∈ S1 →
    ∀ wa i wb j, Pos v wa i → wa.s = a → Pos v wb j → wb.s = b → κ2 (2 ^ i) (2 ^ j) = false
def segOkR (s : ℕ × ℕ) : Bool := decide (s.2 < NN) && (List.range 12).all (fun i =>
  decide (AAR % 2 ^ (NN * i + s.2) + 2 ^ (NN * i + s.1 + 1) = 2 ^ (NN * i + s.2) + AAR % 2 ^ (NN * i + s.1)) && !AAR.testBit (NN * i + s.2))
def laneOk (p : ℕ) : Bool := decide (MRR % 2 ^ (NN * p + NN) + 2 ^ (NN * p + 63 + 1) = 2 ^ (NN * p + NN) + MRR % 2 ^ (NN * p + 63)) &&
  !MRR.testBit (NN * p + NN) && !HXR.testBit (NN * p + NN) && !HXR.testBit (NN * p + 63) && !HYR.testBit (NN * p + NN) && !HYR.testBit (NN * p + 63)
def Hq (d : Bool) (l o a b : ℕ) : Prop :=
  (∃ s ∈ segsX, ∃ i1 i2, s.1 < i1 ∧ i1 < s.2 ∧ s.1 < i2 ∧ i2 < s.2 ∧ (Nat.land (sp d l a) o).testBit i1 = true ∧ (Nat.land (sp d l b) o).testBit i2 = true) ∧
  (∃ s ∈ segsY, ∃ i1 i2, s.1 < i1 ∧ i1 < s.2 ∧ s.1 < i2 ∧ i2 < s.2 ∧ (Nat.land (sp d l a) o).testBit i1 = true ∧ (Nat.land (sp d l b) o).testBit i2 = true)
def Adj (e x y : ℕ) : Prop := ∃ p, e.testBit p = true ∧ ((p % 13 = x ∧ p % 12 = y) ∨ (p % 13 = y ∧ p % 12 = x))
def Eb (e : ℕ) : Prop := ∀ p, e.testBit p = true → 12 ≤ p ∧ p < 84
def Pc (e : ℕ) (c : ℕ → Bool) : Prop := ∀ x y, Adj e x y → c x ≠ c y
def Cod (R : ℕ → ℕ) (v : List W) : Prop := ∀ w ∈ v, w.r = 0 ∨ w.r = R w.s
def RR (R : ℕ → ℕ) : Prop := ∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b
def xof (d : Bool) (l o : ℕ) (w : W) (i : ℕ) : X := ⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o, 2 ^ i⟩
def modeH (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (n e : ℕ) (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool) : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  bif Nat.ble n e then (bif Nat.ble (Nat.succ (Nat.succ n)) e then f2 h else f1 κ κ2 h) else f0 h
def dfc (d d' : Bool) (l o : ℕ) (a c : W) : ℕ := bif d' then Nat.land (Nat.land (sp d l a.s) o) (Nat.shiftRight c.s NN)
  else Nat.xor (Nat.land (Nat.land (sp d l a.s) o) c.s) (Nat.land (sp d l a.s) o)
def rawP : List ℕ := [0xffffe0000000001ffffc000001f81ffff807fffe01f0000003ffff0003e000000ffffc000f8007c003c000003ffff0003e000000ffffc000f8007c003c000000001f8000000001f800001e000000001f8000000001f800001e0000780001e000600044410410400c0080195a940208208020060032b550000c00180032b550000c00180032b550000c048484b03030840c0c21030308406030202800c0281014006014080a0032ea50014ba9400c060400c041082200602084110032eaa002084baa802006000c001975500006024242400c04848480197550012121755045d541000000000000000000103020555c0c000206040aab81800820bf021f030087c0c03e00010343e060017c00040d0f818005f002f8017800043227860017c00010c89e18005f002f801780000b040bf00000b020bf00210bc0000b040bf00000b020bf00210bc0442f0108bc092c006888208208018010030000004104100400c006000000018003000600000001800300060000000185b5b5b6060610818184206061080c06040d00180d0206800c06810340060000006800000180c0801808610c400c0430862006000000430800000c00c001800300000000c2dadad80185b5b5b0030000016d6d7ffffdfffffe7fce07cd800ff0f, 0x1ffff807e0000003ffff00fc0000007c07c0000000000000000000000000000000000000000000000000000000001ffff8000001f8007fffe0000007e001f000f801ffff80fc001ffff807c001f03c01ffff80fc001ffff807c001f03c01e0f00781c01c30000000000000420220842802bc82082088230118500a7986030c0618500ad986030c0618500af18602121210000800080200020080008000001014201010080a100808040508500af081402be603010460302604823018130241185014f181314053c4c30186030c280ad8c30109090986021212130c280af08484a80af0a02be00000000000000002ab4100fc0050405568201f800a080f80f810001410200504082080241002820820420090400a082081084084208917c10088203f04045f04022080fc103e081f080965901f8100965900f8103e07840565901f8100565900f8103e07843c1e10f0384386408200000000084044108000001041041104602300000030c06180c300000030c06180c300000030c04343430001000b004002c01000b000000616840616030b42030b0185a100000030bffffec060208c0606c0d04603036068230000003036000000d86030c061800000186021a1a1b0c04343436180000010d0d000001fffff057c863d89ee5e13, 0x1ffffbf000000003ffff7e000000007df000000000000000000001ffff8000001f8007fffe0000007e001f000f800000000000000000000000000000000000000001ffffbe00001ffffbf00001f78001ffffbe00001ffffbf00001f78001ee0007bc001d80000000410410580280b028503c000000a028014050a079b0036006c050a0d9b0036006c050a0f1b0028282800800010200004080001030180834058034041a02c01a020d01605140f1a14503c000000500108210028008410801405140f084114503e0d801b0036028a0d8d801414141b0028282836028a0f0a0a0a8a0f8a283c00000000000000002ab127e0000848055624fc00010900fbe0020002120400848104121f120042403f08087c48010900fc203e101f10000920012408208200248004902082084104210892da7c0020092da7e00203ef008052da7c0020052da7e00203ef0083dc020f78083b08024000820820b0050160000000000001405002800000036006c00d800000036006c00d800000036005858580100016040005810001606030106c0b006c0836058036041b02c00000036000000000000a006b0d6005003586b00280000003586bffffe1b0036006c0000001b002c2c2c36005858586c000000161617ffffc0000006bc983e51f5ad2c, 0x3ffff7efdffffdf000000000000000000000000000000000000000000000000000000000000001ffffbffff7c00007fffeffffdf00001f7de000000000000001ffffbf7dfbc00000000000000001ffffbf7dfbc000000000007bddec0000000000000000002aa000c03d4a80a80002b6c00180f2800036db000180f4800036db000180f50924802d800000920000248000092000000000004a480000002524000000129180f5800603d46d801500035b000a8001ad8005400181e51ad806079400001b6d8000c0f484924016c00924802d801248c0f5400b60c0f50303d4000000000000000000284040801210155708fdfaabc23e0000000004840801210208200484009081041040121002420410410820842111bc423788f8000046f108de23e00003efbc0000081408104089a5c7efbf78000000081408104085a5c7efbf7800000088442f7bbd8000108000000000000554000000015015000056d8000000000006db60000000000006db60000000036db005b0000016c00005b000016c00000015000b5b000a8005ad80054002d6fffff80000000db002a0006b6001500035b000a8000000035b0000000000036db000000001b6d802d8036db005b006db7ffffc016c00000000000c1f1fec3439bdf40, 0x1ffffbf7effffef800000000000000000000000000000000000001ffffbffff7c00007fffeffffdf00001f7de0000000000000000000000000000000000000000001ffffbefdfbc00000000000000001ffffbefdfbc00000000000000001eef7b0000000000000005405405ad80000307828000000aa80000060f051b6d800000060f091b6d800000060f0a12492d800000920000248000092000036c00ab6b00000055b58000002adac0061e0a001878280000005248000000292400000014961e0a80001878280db6c00000030f09092496c00012492d800024930f0a8b60030f0a0c3c2800000000000000002ab247efd55c91f0044808100212020000000008241002090410421f2443e48f8000087c910f923e00003efbc0000012400248104104004900092041041082084210935c7dfbf7801140410408000000535c7dfbf7801140410408000003ddef6211108000048000a80a80b5b00000000000000001550000000000036db00000000000036db00000000000036db5b0000016c00005b000016c00006d80156d6000000ab6b00000055b5800000000000000000002aadb000001556d800000aab6fffff80000000001b6d8000000000001b6dad800036db5b00006db7ffffd6c0000000000000c2ceff43847bef40, 0x7fffefc0000000000000000007fffeffffdf7efbc000000000000000000000007fffeffffdf7efbc000000000000000000000000000000000001ffffbefdfbdffffbf7dfbdf7bdec00000000000000000050000555000000000098cc000aaa0000000001331800000000000133189249249249013338000000000120000002dadad600000012492000000000055b5ad6db5800000002633000098cc249240000000000aab6dadb5b000002663000000998c0492492492481331c0000000001b6dadadad800013330000001333004ccc000000000000000000c0808100602020181010200c0404104104083008208fc21f80002808050102082088fc211f843efdf78000000002208044102082084cf2099e43efdf7800000000206010208102060082081042110872787dfbf7872787efbf7bef7bd8000000000000002100a0000aaa000000000000000015540000000000000000000000000000036db6db6db6fffff80000000006c0000005b5b5ac0000006db6c0000000000ab6b5adb6b00000000000000000000db6d80000000001556db5b6b600000000000000000001b6db6db6db7ffffc00000000036db5b5b5b00000000000000000000000063d4ea17e6bff485, 0x1ffffbf0000000001ffffbffff7dfbef000000000000000000000001ffffbffff7dfbef000000000000000000000001ffffbefdfbdffffbf7dfbdf7bdec00000000000000000000000000000000000000000000050055500000000000016330aaa0000000000002cc60924924924902cce0000000000002ccc000000000024b6b6b5800000000000024924ab6b5adb6b00000000000000000058cc0001633049249556db5b6b6000000000000000598c00000166300924924924902cce0db6d6d6d6c00000000000002ccc0000002ccc00b3300000000000000000030081020180204060102040300408208208125f087e14020800025f084be10fbf7de12020240408208200000000153c82a790fbf7de108202104082082000000000d2787dfbf78d2787efbf7bef7bd8806010208108060082081042110800000000000000410a00aaa00000000000000001554000000000000000036db6db6db6fffff800000000000000000000000006d6d6d6b00000000000006db6d56d6b5b6d6000000000000000000000000000000db6daaadb6b6d6c000000000000000000000000000001b6db6db6db7ffffdb6dadadad8000000000000000000000000000000000a3e8f42be75ff88a, 0x1ffffbf7fffefdf7c000000000000000000000000000000000000001ffffbffff7dfbef7fffeffffdf7efbdf7defbdc0000000000000000000000000000000000000000000000000000000000000000000000000555000000000000000183c0aaaaaa00012409030f800000000000030f000000000000030f000000000003624b6a5892da9624b6a580000000000000000000000000000000060f0000183c06db6d50492534a6a824929a535412061f0129a4187c060000000000030f000000000000000000000000030f000000030f000c3c000000000000000000c0302040600c08180604080c01810410410229f307ea7cc1fbef8903012060410000240c0481810400010410800193f0327e0fbf7de64fc0c9f83efdf7befbdf7b90380204102103801000000840001038020410210380100000084000110884420001200860aaa000000000000000000015555555556dab6fffff8000000000000000000000000000000000000000006d6d6d6b5b5b5ad6d6d6b000000000000000000000000000000000000000000000db6daaadb6b6d6d556db5b6b6aab6fffffb5b6bffffec000000000000000000000000000000000000000000000000000000000002c0fa68d2a7d0d30, 0x1ffffbf7fffefdf7dffffbffff7dfbef7fffeffffdf7efbdf7defbdc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005555555550848001081fc000000000000000003f000000000000003f000000000000003f00000000000036b624b52d892d4b624b536db6aa6a10926a55350849352a9a84207f001341fc000000000000000000000000000000007e00000001f8000000000000003f000000000000000000000000003f000000003f0000fc000000000000000000300c04081803010601808103006020820820431fc07ec7f01fbefb1fc063f80fbf7dec7f018fe03efdf7befbdf7ba1c0043800410000870010e001040001041080021c0000800021c0020410210020021c0000800021c00204102100200201000842212041180aaaaaaaaab5b5556b7ffffc00000000000000000000000000000000000000000000000000000000000006d6d6d6b5b5b5ad6d6d6b6db6d56d6b5b6d6ab6b5adb6b55b5ad6fffffb6bffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003433d932359e0e30, 0x1ffffbf7effffefbffff7efdffffdf7df7dfbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005292aaa53e0000000000aaaa49527c000124924924927c000124924924927c0001b6dadadad8000000000000000000000000000000000000000000000000000078000001e0000000000000000000000000000000007800000001e0000000000000003c000000000000000000000000003c000000003c0000f000000000000000000003ff007efdffc01f7fe00fdfbff803efbefbf7be00040f800102083e0007c000820410f8001f000208104208210423e0007c000820410f8001f000208104208210423e0004102043e0004082042084213e0004102043e000408204208421000000000000001e00aaaaaaaaab5b5556b7ffffd5555555556dab6fffffb6db6db6db6fffffb6db6db6db6fffffb6db5b5b5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b03e180f9fcc03f]
def TG : ℕ := 0x3ffff7efdffffdf7fffefdfbffffbefbefbf7bffff7effffdfbefbffff7fffefbf7deffffdffffbefdf7befbdf7bbffff7fffefbf7deffffdffffbefdf7befbdf7bbffff7dfbf7bffff7efbf7bef7bdbffff7dfbf7bffff7efbf7bef7bdbddef6f7bbdbb6dffeaaaaaaaaab5b5556b7ffffd5555555556dab6fffffb6db6db6db6fffffb6db6db6db6fffffb6db5b5b5b6d6d6d6b5b5b5ad6d6d6b6db6d56d6b5b6d6ab6b5adb6b55b5ad6fffffb6bffffedb6daaadb6b6d6d556db5b6b6aab6fffffb5b6bffffedb6db6db6db7ffffdb6dadadadb6db5b5b5b6db7ffffd6d6d7ffffdfffffffffffffffffffff
def FPM : ℕ := 2 ^ 64 - 1
def FULL : ℕ := 2 ^ NN - 1
def kz (Z : ℕ) : ℕ := (List.range 10).foldr (fun i x => bif Nat.testBit Z i then Nat.lor x (Nat.land (Nat.lor (rawP.getD i 0) (Nat.shiftRight (rawP.getD i 0) NN)) FULL) else
  (bif Nat.testBit Z (i + 10) then Nat.lor x (Nat.xor FULL (Nat.land (rawP.getD i 0) (Nat.lor (Nat.shiftRight (rawP.getD i 0) NN) FPM))) else x)) 0
def lz (Z : ℕ) : ℕ := Nat.land AA (Nat.xor (kz Z) FULL)
def fz (Z : ℕ) : ℕ := Nat.land FPM (Nat.xor (kz Z) FULL)
def mz (Z : ℕ) : ℕ := Nat.lor (Nat.lor (lz Z) (fz Z)) (Nat.shiftLeft (lz Z) NN)
def tz (Z : ℕ) : ℕ := Nat.land TG (mz Z)
def tw (e : Bool × ℕ × ℕ) : ℕ := op e.1 (rawP.getD e.2.1 0) (rawP.getD e.2.2 0)
def rawL (E : List (Bool × ℕ × ℕ)) : List ℕ := rawP ++ E.map tw
def WZ (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : Set ℕ := {x | ∃ w ∈ rawL E, x = w &&& mz Z}
def Imp (E : List (Bool × ℕ × ℕ)) (Z L : ℕ) : Prop := ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z))
def segGood (w o : ℕ) (s : ℕ × ℕ) : Bool :=
  Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) 0 || Nat.beq ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)) (2 ^ (s.2 - s.1 - 1) - 1)
def trivE (e : Bool × ℕ × ℕ) (Z : ℕ) : Bool :=
  (fun m => (fun s => Nat.beq s 0 || Nat.beq s m || rawP.any (fun w => Nat.beq (Nat.land w m) s)) (Nat.land (tw e) m)) (mz Z)
def tabV (e : Bool × ℕ × ℕ) (own : List ℕ) (x : ℕ × ℕ) : ℕ := bif own.any (fun c => Nat.beq c x.1) || trivE e x.1 then x.2 else Nat.sub x.2 1
def tabE (e : Bool × ℕ × ℕ) (own : List ℕ) (raw : List (ℕ × ℕ)) : List (ℕ × ℕ) := raw.map (fun x => (x.1, tabV e own x))
def PZ (Q : List (ℕ × ℕ)) : List ℕ := Q.map (fun e => mz e.1)
def pOk (Z : ℕ) (Q : List (ℕ × ℕ)) : Bool := !Nat.beq (tz Z) 0 && !Nat.beq (tz Z) (mz Z) && Q.all (fun e => Nat.beq (Nat.land (mz e.1) (mz Z)) (mz e.1) &&
  !Nat.beq (tz e.1) 0 && !Nat.beq (tz e.1) (mz e.1))
def npOf (P : List ℕ) : ℕ := laneL (WL NN) ((List.range 16).map (fun j => P.getD j 0))
end hz9
noncomputable section hz10
variable {R : ℕ → ℕ}
def pL (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun d _ ih => Nat.add (Nat.shiftLeft ih 5) d) L
end hz10
section hz11
variable {R : ℕ → ℕ}
def bit01 (b : Bool) : ℕ := bif b then 1 else 0
end hz11
noncomputable section hz12
variable {R : ℕ → ℕ}
def fl0 (s : ℕ) (P : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun n _ ih => Nat.add (Nat.shiftLeft ih 5) (bit01 (Nat.beq (Nat.land s n) 0))) P
def fl1 (s : ℕ) (P : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun n _ ih => Nat.add (Nat.shiftLeft ih 5) (bit01 (Nat.beq (Nat.land s n) n))) P
def mkW (P : List ℕ) (s : ℕ) : W := ⟨s, fl0 s P, fl1 s P, Nat.lor (fl0 s P) (fl1 s P), 3, 0⟩
def addN (o : ℕ) (v : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [o]
  (fun w t ih => Bool.rec (motive := fun _ => List ℕ) (w :: ih) (Bool.rec (motive := fun _ => List ℕ) (o :: w :: t) (w :: t) (Nat.beq o w)) (Nat.ble w o)) v
def avl (m : ℕ) (L : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) []
  (fun w _ ih => Bool.rec (motive := fun _ => List ℕ) (Bool.rec (motive := fun _ => List ℕ) (addN (Nat.land w m) ih) ih (Nat.beq (Nat.land w m) m)) ih (Nat.beq (Nat.land w m) 0)) L
def mkA (P : List ℕ) (L : List ℕ) : (List W → Bool) → Bool := List.rec (motive := fun _ => (List W → Bool) → Bool) (fun h => h [])
  (fun s _ ih h => st s fun s => st (fl0 s P) fun a => st (fl1 s P) fun b => st (Nat.lor a b) fun c => ih fun r => h (⟨s, a, b, c, 3, 0⟩ :: r)) L
def frcP (L : List ℕ) : (List ℕ → Bool) → Bool := List.rec (motive := fun _ => (List ℕ → Bool) → Bool) (fun h => h [])
  (fun s _ ih h => st s fun s => ih fun r => h (s :: r)) L
def anySub (d : Bool) (l : ℕ) (v : List W) : ℕ → (List W → Bool) → Bool := List.rec (motive := fun _ => ℕ → (List W → Bool) → Bool) (fun _ h => h [])
  (fun w t ih c h => Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (ih c h) (Nat.beq (Nat.lor c (cov d l t)) l)) true
    (st (Nat.lor c (sp d l w.s)) fun c => ih c fun r => h (w :: r))) v
def sumc (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.add w.c ih) v
def MM : ℕ := 214
def hb (H x : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight H (Nat.mod x MM)) 1) 1
def fbit (fm fh s : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight fh (Nat.mod s fm)) 1) 1
def hasP (p : ℕ) (v : List W) : Bool := Bool.rec (motive := fun _ => Bool)
  (List.rec (motive := fun _ => Bool) false (fun w _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w.s p)) v) true (Nat.beq p 0)
end hz12
section hz13
variable {R : ℕ → ℕ}
def Srt (v : List ℕ) : Prop := v.Pairwise (fun a b => b < a)
def mFull (M : List (ℕ × ℕ)) : Bool := (List.range MM).all (fun r => M.any (fun p => hb p.1 r)) && M.any (fun p => Nat.beq p.2 1)
def FF : ℕ := 2 ^ MM - 1
def fbOk (E F : List (Bool × ℕ × ℕ)) (fb : ℕ × ℕ) : Bool :=
  (fun m => (fun W => (fun G => W.all (fun x => W.all (fun y => Nat.beq x y ||
      ((!fbit fb.1 fb.2 (Nat.land x y) || G.any (Nat.beq (Nat.land x y))) && (!fbit fb.1 fb.2 (Nat.lor x y) || G.any (Nat.beq (Nat.lor x y)))))))
    (F.map (fun e => Nat.land (tw e) m))) ((rawL E).map (fun w => Nat.land w m))) (mz 0)
def pwr (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : ℕ := (E.map fun e => Nat.land (tw e) (mz Z)).headD 0
open Classical in
noncomputable def RZ (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : ℕ → ℕ := fun s => if s ∈ WZ E Z then 3 else 0
end hz13
noncomputable section hz14
variable {R : ℕ → ℕ}
def frcQ (Q : List (ℕ × ℕ)) : (List (ℕ × ℕ) → Bool) → Bool := List.rec (motive := fun _ => (List (ℕ × ℕ) → Bool) → Bool) (fun h => h [])
  (fun x _ ih h => st x.1 fun c => st x.2 fun L => ih fun r => h ((c, L) :: r)) Q
def lnW (v : List W) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) v
def anyN (h : ℕ → Bool) (L : List ℕ) : Bool := List.rec (motive := fun _ => Bool) false (fun a _ ih => Bool.rec (motive := fun _ => Bool) ih true (h a)) L
def pre (E : List (Bool × ℕ × ℕ)) (Q : List (ℕ × ℕ)) (Z K : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) : Bool :=
  frcQ Q fun Q => frcP (PZ Q) fun P => st (lz Z) fun l => st (mz Z) fun m => st (npOf P) fun np => st (pL (Q.map fun _ => 16)) fun g => st (pL (Q.map fun e => 16 + (K - e.2))) fun B =>
    st (pwr E Z) fun p => frcP (avl m (rawL E)) fun sg => mkA P sg fun v => h l m np g B p v
def startG (f : ℕ → List W → Bool) (g B K t p : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false
    (child f g false (fun h => h v) (Nat.sub B (sumc v)))
    (Nat.ble (lnW v) (Nat.sub (Nat.succ K) t))) (hasP p v)
def chkG (top : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (E : List (Bool × ℕ × ℕ)) (Q : List (ℕ × ℕ)) (fb : ℕ × ℕ) (Z K t H ph : ℕ) : Bool :=
  st fb.1 fun fm => st fb.2 fun fh => pre E Q Z K fun l m np g B p v => anySub (pos t) l v 0 fun r => startG (fun z r => top l m g np fm fh K H ph K t z r) g B K t p r
def chkT (top : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) (E : List (Bool × ℕ × ℕ)) (Q : List (ℕ × ℕ)) (fb : ℕ × ℕ) (Z K : ℕ) (ts : List ℕ) (H ph : ℕ) : Bool :=
  st fb.1 fun fm => st fb.2 fun fh => pre E Q Z K fun l m np g B p v => anyN (fun t => anySub (pos t) l v 0 fun r => startG (fun z r => top l m g np fm fh K H ph K t z r) g B K t p r) ts
end hz14
section hz15
variable {R : ℕ → ℕ}
def TopOk (top : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) : Prop :=
  ∀ {P : List ℕ} {l m g np T : ℕ}, Ctx P l m g np T → ∀ {R : ℕ → ℕ}, (∀ d a b, R a ≠ 0 → R b ≠ 0 → ¬ Al R d a b) → (∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) →
    ∀ {fm fh K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)} {Fs : Set ℕ}, mFull M = true → (∀ p ∈ M, top l m g np fm fh K p.1 p.2 k t z v = false) →
      StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) → ∀ {k' : ℕ}, k' ≤ k → Live Z0 m T k' t S → (∀ q < k', ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) →
      (∀ d x y, x ≠ y → R x ≠ 0 → R y ≠ 0 → fbit fm fh (op d x y) = true → op d x y ∈ Fs) →
      (∀ s ∈ Fs, ∀ q < k', ¬ Sol Z0 m T q (C m (insert s ({x | R x ≠ 0} ∪ (S : Set ℕ))))) → (∀ x ∈ S, R x ≠ 0) → False
def MW (R : ℕ → ℕ) (m T k : ℕ) (S : Finset ℕ) : Prop := ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))
def MF (R : ℕ → ℕ) (m T k : ℕ) (Fs : Set ℕ) (S : Finset ℕ) : Prop := ∀ s ∈ Fs, ∀ q < k, ¬ Sol Z0 m T q (C m (insert s ({x | R x ≠ 0} ∪ (S : Set ℕ))))
end hz15
noncomputable section hz16
variable {R : ℕ → ℕ}
def pairsC (H : ℕ) (h : X → X → Bool) (xs : List X) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a r ih => Bool.rec (motive := fun _ => Bool) ih true
    (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r)) xs
def topC (l m g np fm fh K H ph k t z : ℕ) (v : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (tsn (pos t) l (Nat.sub (Nat.succ k) t) v (fun κ κ2 =>
    Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g np k) l m g np k t z v κ κ2) (Nat.beq ph 1)) true
      (st (Nat.sub k 1) fun k1 => node1 (look1 l m g np fm fh K K k1 t) (pos t) l m g np fm fh 0 (Nat.sub k t) (len v) z v κ κ2 (fun h xs => pairsC H h (fs xs))))) true (Nat.ble (len v) 1)
end hz16
section hz17
variable {R : ℕ → ℕ}
def Ord (R : ℕ → ℕ) (m T k t : ℕ) (S : Finset ℕ) : Prop := ∀ (k0 : ℕ) (d : Bool) (a b : ℕ) (S1 : Finset ℕ), k = k0 + 1 → R a ≠ 0 → R b ≠ 0 →
  Bi Z0 d a b S S1 → Live Z0 m T k0 t S1 → ∀ w ∈ S, R w = 0 → w < op d a b
def P1 (R : ℕ → ℕ) (P : List ℕ) (l m T : ℕ) (Fs : Set ℕ) (f : ℕ → ℕ → ℕ → List W → Bool) : Prop :=
  ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), f k t z v = false → StOk P T l k z v S → (∀ w ∈ v, w.r = R w.s) →
    ∀ k' ≤ k, Live Z0 m T k' t S → MW R m T k' S → MF R m T k' Fs S → Ord R m T k' t S → False
abbrev TopT := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool
noncomputable def okR (top : TopT) (E : List (Bool × ℕ × ℕ)) (Q : List (ℕ × ℕ)) (x : ℕ × ℕ) : Bool :=
  pOk x.1 Q && Nat.ble x.2 16 && (Q.any (fun y => Nat.ble x.2 y.2) || !chkT top E Q (1, 0) x.1 (x.2 - 1) (List.range x.2) FF 1)
def pr (T : List (ℕ × ℕ)) (c : ℕ) : List (ℕ × ℕ) := T.filter (fun y => Nat.beq (Nat.land c y.1) c && !Nat.beq c y.1)
def pick (T : List (ℕ × ℕ)) (cs : List ℕ) : List (ℕ × ℕ) := cs.filterMap (fun c => T.find? (fun x => Nat.beq x.1 c))
noncomputable def okU (top : TopT) (T : List (ℕ × ℕ)) (r : (ℕ × ℕ) × List ℕ) : Bool := okR top [] (pick T r.2) r.1
noncomputable def okO (top : TopT) (e : Bool × ℕ × ℕ) (own : List ℕ) (raw : List (ℕ × ℕ)) (r : (ℕ × ℕ) × List ℕ) : Bool :=
  raw.all (fun x => !Nat.beq x.1 r.1.1 || Nat.beq x.2 r.1.2) && okR top [e] (tabE e own (pick raw r.2)) r.1
def inC (cs : List ℕ) (x : ℕ × ℕ) : Bool := cs.any (fun c => Nat.beq c x.1)
def rho (p : List ℕ) (w : ℕ) : ℕ := p.foldr (fun i x => 2 * x + (w.testBit i).toNat) 0
def rho2 (p : List ℕ) (w : ℕ) : ℕ := p.foldr (fun i x => Nat.add (Nat.mul 2 x) (Nat.land (Nat.shiftRight w i) 1)) 0
def gimg (g : ℕ → ℕ) (e : Bool × ℕ × ℕ) : Bool × ℕ × ℕ := (e.1, g e.2.1, g e.2.2)
def symOk (p : List ℕ) (Z Z' : ℕ) : Bool := Nat.beq (rho2 p (mz Z)) (mz Z') && Nat.beq (rho2 p (tz Z)) (tz Z')
abbrev Gt := Bool × ℕ × ℕ
def okTy (gs : List Gt) (raw : List (ℕ × ℕ)) (K i : ℕ) (e : Gt) (own cs : List ℕ) (fb : ℕ × ℕ) (tt : List (List ℕ)) : Bool :=
  Nat.blt e.2.1 10 && Nat.blt e.2.2 10 && (Nat.ble K 20 && (tabE e own (pick raw cs)).all (fun x => Nat.ble K (x.2 + 15))) && pOk 0 (tabE e own (pick raw cs)) && fbOk [e] (gs.take i) fb && (List.range (K + 1)).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)))
noncomputable def okTs (raw : List (ℕ × ℕ)) (K : ℕ) (e : Gt) (own cs : List ℕ) (fb : ℕ × ℕ) (ts : List ℕ) : Bool := !chkT topC [e] (tabE e own (pick raw cs)) fb 0 K ts FF 1
noncomputable def okLs (Q : List (ℕ × ℕ)) (K : ℕ) (fb : ℕ × ℕ) (ts : List ℕ) : Bool := !chkT topC [] Q fb 0 K ts FF 1
def aut0 (v : ℕ) : ℕ := ([0, 1, 2, 3, 4, 6, 5, 7, 8, 9]).getD v 0
def permHalf0 : List ℕ := [1, 0, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 21, 24, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 34, 37, 36, 38, 39, 40, 42, 41, 44, 43, 45, 46, 47, 48, 49, 51, 50, 53, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 62, 64, 65, 66, 69, 70, 67, 68, 73, 74, 71, 72, 77, 78, 75, 76, 80, 79, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92, 89, 90, 95, 96, 93, 94, 99, 100, 97, 98, 102, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 131, 132, 129, 130, 135, 136, 133, 134, 139, 140, 137, 138, 142, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 199, 200, 162, 202, 203, 165, 205, 167, 207, 208, 170, 210, 211, 173, 213, 175, 215, 216, 178, 218, 219, 181, 221, 183, 223, 224, 186, 226, 227, 189, 229, 230, 192, 232, 233, 195, 235, 236, 198, 160, 161, 201, 163, 164, 204, 166, 206, 168, 169, 209, 171, 172, 212, 174, 214, 176, 177, 217, 179, 180, 220, 182, 222, 184, 185, 225, 187, 188, 228, 190, 191, 231, 193, 194, 234, 196, 197, 237, 238, 242, 243, 244, 239, 240, 241, 247, 248, 245, 246, 251, 252, 249, 250, 254, 253, 255, 256, 257, 258, 259, 261, 260, 262, 264, 263, 265, 267, 266, 268, 270, 269, 271, 273, 272, 274, 276, 275, 277, 279, 278, 280, 282, 281, 283, 285, 284, 286, 288, 287, 289, 291, 290, 292, 294, 293, 295, 297, 296, 298, 300, 299, 301, 302, 303, 304, 305, 306, 309, 310, 307, 308, 311, 314, 315, 312, 313, 318, 319, 316, 317, 321, 320, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 347, 348, 345, 346, 349, 352, 353, 350, 351, 356, 357, 354, 355, 359, 358, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 422, 423, 383, 425, 426, 386, 428, 388, 430, 431, 391, 433, 434, 394, 436, 437, 397, 439, 399, 441, 442, 402, 444, 445, 405, 447, 448, 408, 450, 451, 411, 453, 413, 455, 415, 457, 417, 459, 419, 461, 421, 381, 382, 424, 384, 385, 427, 387, 429, 389, 390, 432, 392, 393, 435, 395, 396, 438, 398, 440, 400, 401, 443, 403, 404, 446, 406, 407, 449, 409, 410, 452, 412, 454, 414, 456, 416, 458, 418, 460, 420, 462, 464, 463, 465, 467, 466, 468, 470, 469, 471, 473, 472, 474, 476, 475, 477, 479, 478, 480, 481, 482, 485, 486, 483, 484, 489, 490, 487, 488, 491, 494, 495, 492, 493, 497, 496, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 515, 516, 513, 514, 519, 520, 517, 518, 521, 524, 525, 522, 523, 527, 526, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541, 542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 601, 602, 562, 604, 564, 606, 607, 567, 609, 610, 570, 612, 613, 573, 615, 616, 576, 618, 578, 620, 621, 581, 623, 583, 625, 626, 586, 628, 588, 630, 631, 591, 633, 634, 594, 636, 596, 638, 598, 640, 600, 560, 561, 603, 563, 605, 565, 566, 608, 568, 569, 611, 571, 572, 614, 574, 575, 617, 577, 619, 579, 580, 622, 582, 624, 584, 585, 627, 587, 629, 589, 590, 632, 592, 593, 635, 595, 637, 597, 639, 599, 641, 643, 642, 644, 646, 645, 647, 649, 648, 650, 652, 651, 653, 655, 654, 656, 658, 657, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 712, 713, 688, 715, 690, 717, 718, 693, 720, 695, 722, 723, 698, 725, 726, 701, 728, 703, 730, 731, 706, 733, 734, 709, 736, 711, 686, 687, 714, 689, 716, 691, 692, 719, 694, 721, 696, 697, 724, 699, 700, 727, 702, 729, 704, 705, 732, 707, 708, 735, 710, 737, 739, 738, 740, 742, 741, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 847, 850, 851, 852, 848, 849, 855, 856, 853, 854, 859, 860, 857, 858, 862, 861, 863, 864, 865, 866, 867, 804, 869, 870, 807, 872, 873, 810, 875, 876, 813, 878, 879, 816, 881, 882, 819, 884, 885, 822, 887, 888, 825, 890, 891, 828, 893, 894, 831, 896, 897, 834, 899, 900, 837, 902, 903, 840, 905, 906, 843, 908, 909, 846, 783, 787, 788, 784, 785, 786, 791, 792, 789, 790, 795, 796, 793, 794, 798, 797, 799, 800, 801, 802, 803, 868, 805, 806, 871, 808, 809, 874, 811, 812, 877, 814, 815, 880, 817, 818, 883, 820, 821, 886, 823, 824, 889, 826, 827, 892, 829, 830, 895, 832, 833, 898, 835, 836, 901, 838, 839, 904, 841, 842, 907, 844, 845, 910, 911, 914, 915, 912, 913, 916, 919, 920, 917, 918, 923, 924, 921, 922, 926, 925, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 978, 967, 980, 969, 982, 971, 984, 973, 986, 975, 988, 977, 966, 979, 968, 981, 970, 983, 972, 985, 974, 987, 976, 989, 990, 993, 994, 991, 992, 997, 998, 995, 996, 999, 1002, 1003, 1000, 1001, 1005, 1004, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 1043, 1044, 1057, 1046, 1059, 1048, 1061, 1050, 1063, 1052, 1065, 1054, 1067, 1056, 1045, 1058, 1047, 1060, 1049, 1062, 1051, 1064, 1053, 1066, 1055, 1068, 1069, 1070, 1071, 1072, 1077, 1074, 1079, 1076, 1073, 1078, 1075, 1080, 1081, 1082, 1083, 1084, 1085, 1086, 1087, 1088, 1090, 1089, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 1120, 1121, 1122, 1123, 1124, 1125, 1126, 1127, 1128, 1129, 1130, 1131, 1132, 1133, 1134, 1135, 1136, 1137, 1138, 1139, 1140, 1141, 1142, 1143, 1144, 1145, 1146, 1147, 1148, 1149, 1150, 1263, 1264, 1153, 1266, 1267, 1268, 1269, 1158, 1271, 1272, 1273, 1274, 1163, 1276, 1277, 1278, 1279, 1168, 1281, 1282, 1283, 1284, 1285, 1174, 1287, 1288, 1289, 1290, 1179, 1292, 1293, 1294, 1295, 1296, 1297, 1186, 1299, 1300, 1301, 1302, 1303, 1192, 1305, 1306, 1307, 1308, 1309, 1310, 1199, 1312, 1313, 1314, 1315, 1316, 1317, 1318, 1319, 1320, 1321, 1322, 1323, 1324, 1326, 1327, 1325, 1328, 1329, 1218, 1331, 1332, 1333, 1334, 1223, 1336, 1337, 1338, 1339, 1340, 1341, 1230, 1343, 1344, 1345, 1346, 1347, 1348, 1237, 1350, 1351, 1352, 1353, 1354, 1243, 1356, 1357, 1358, 1359, 1360, 1361, 1362, 1363, 1364, 1365, 1366, 1367, 1368, 1370, 1371, 1369, 1372, 1373, 1262, 1151, 1152, 1265, 1154, 1155, 1156, 1157, 1270, 1159, 1160, 1161, 1162, 1275, 1164, 1165, 1166, 1167, 1280, 1169, 1170, 1171, 1172, 1173, 1286, 1175, 1176, 1177, 1178, 1291, 1180, 1181, 1182, 1183, 1184, 1185, 1298, 1187, 1188, 1189, 1190, 1191, 1304, 1193, 1194, 1195, 1196, 1197, 1198, 1311, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1215, 1213, 1214, 1216, 1217, 1330, 1219, 1220, 1221, 1222, 1335, 1224, 1225, 1226, 1227, 1228, 1229, 1342, 1231, 1232, 1233, 1234, 1235, 1236, 1349, 1238, 1239, 1240, 1241, 1242, 1355, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 1251, 1252, 1253, 1254, 1255, 1256, 1259, 1257, 1258, 1260, 1261, 1374, 1375, 1376, 1377, 1378, 1379, 1380, 1381, 1382, 1383, 1384, 1385, 1386, 1387, 1388, 1389, 1390, 1391, 1392, 1393, 1394, 1395, 1396, 1397, 1398, 1399, 1400, 1401, 1402, 1403, 1404, 1405, 1406, 1469, 1470, 1471, 1472, 1411, 1474, 1475, 1476, 1477, 1478, 1417, 1480, 1481, 1482, 1483, 1484, 1485, 1424, 1487, 1488, 1489, 1490, 1491, 1430, 1493, 1494, 1495, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1507, 1506, 1508, 1509, 1510, 1449, 1512, 1513, 1514, 1515, 1516, 1517, 1518, 1519, 1520, 1521, 1522, 1523, 1524, 1526, 1525, 1527, 1528, 1529, 1468, 1407, 1408, 1409, 1410, 1473, 1412, 1413, 1414, 1415, 1416, 1479, 1418, 1419, 1420, 1421, 1422, 1423, 1486, 1425, 1426, 1427, 1428, 1429, 1492, 1431, 1432, 1433, 1434, 1435, 1436, 1437, 1438, 1439, 1440, 1441, 1442, 1443, 1445, 1444, 1446, 1447, 1448, 1511, 1450, 1451, 1452, 1453, 1454, 1455, 1456, 1457, 1458, 1459, 1460, 1461, 1462, 1464, 1463, 1465, 1466, 1467, 1530, 1531, 1532, 1533, 1534, 1535, 1536, 1537, 1538, 1539, 1540, 1541, 1542, 1543, 1544, 1545, 1546, 1547, 1548, 1549, 1550, 1551, 1552, 1553, 1554, 1555, 1556, 1557, 1558, 1559, 1560, 1561, 1562, 1625, 1626, 1627, 1628, 1567, 1630, 1631, 1632, 1633, 1634, 1573, 1636, 1637, 1638, 1639, 1640, 1641, 1580, 1643, 1644, 1645, 1646, 1647, 1586, 1649, 1650, 1651, 1652, 1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1663, 1662, 1664, 1665, 1666, 1605, 1668, 1669, 1670, 1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1682, 1681, 1683, 1684, 1685, 1624, 1563, 1564, 1565, 1566, 1629, 1568, 1569, 1570, 1571, 1572, 1635, 1574, 1575, 1576, 1577, 1578, 1579, 1642, 1581, 1582, 1583, 1584, 1585, 1648, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 1599, 1601, 1600, 1602, 1603, 1604, 1667, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 1617, 1618, 1620, 1619, 1621, 1622, 1623, 1686, 1687, 1688, 1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1725, 1726, 1727, 1728, 1729, 1730, 1705, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 1743, 1744, 1746, 1745, 1747, 1748, 1749, 1724, 1699, 1700, 1701, 1702, 1703, 1704, 1731, 1706, 1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1720, 1719, 1721, 1722, 1723, 1750, 1752, 1751, 1753, 1754, 1755, 1756, 1757, 1759, 1758, 1760, 1761, 1762, 1763, 1765, 1764, 1766, 1767, 1768, 1769, 1771, 1770, 1772, 1773, 1774, 1775, 1777, 1776, 1778, 1779, 1780, 1781, 1783, 1782, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 1797, 1800, 1801, 1798, 1799, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1810, 1809, 1811, 1812, 1813, 1814, 1815, 1817, 1816, 1818, 1819, 1820, 1821, 1822, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1833, 1834, 1831, 1832, 1835, 1836, 1837, 1838, 1839, 1840, 1842, 1841, 1843, 1844, 1845, 1846, 1847, 1848, 1849, 1850, 1851, 1852, 1853, 1854, 1855, 1856, 1859, 1860, 1857, 1858, 1861, 1862, 1863, 1864, 1865, 1866, 1867, 1869, 1868, 1870, 1871, 1872, 1873, 1874, 1876, 1875, 1877, 1878, 1879, 1880, 1881, 1882, 1883, 1884, 1885, 1886, 1887, 1888, 1889, 1892, 1893, 1890, 1891, 1894, 1895, 1896, 1897, 1898]
def perm0 : List ℕ := permHalf0 ++ permHalf0.map (· + NN)
def aut1 (v : ℕ) : ℕ := ([0, 2, 1, 4, 3, 5, 6, 8, 7, 9]).getD v 0
def permHalf1 : List ℕ := [2, 3, 0, 1, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12, 15, 14, 17, 16, 18, 20, 19, 23, 24, 21, 22, 26, 25, 28, 27, 29, 31, 30, 33, 32, 36, 37, 34, 35, 38, 40, 39, 43, 44, 41, 42, 46, 45, 47, 49, 48, 52, 53, 50, 51, 55, 54, 57, 56, 58, 60, 59, 61, 62, 63, 86, 87, 88, 90, 89, 92, 91, 97, 98, 99, 100, 93, 94, 95, 96, 101, 102, 105, 106, 103, 104, 85, 64, 65, 66, 68, 67, 70, 69, 75, 76, 77, 78, 71, 72, 73, 74, 79, 80, 83, 84, 81, 82, 107, 108, 109, 121, 122, 112, 118, 119, 115, 124, 117, 113, 114, 120, 110, 111, 123, 116, 125, 126, 128, 127, 130, 129, 132, 131, 137, 138, 139, 140, 133, 134, 135, 136, 141, 142, 145, 146, 143, 144, 147, 149, 148, 150, 155, 154, 153, 152, 151, 156, 158, 157, 159, 163, 164, 162, 160, 161, 165, 166, 167, 179, 180, 170, 176, 177, 173, 182, 175, 171, 172, 178, 168, 169, 181, 174, 183, 185, 184, 186, 188, 187, 189, 194, 193, 192, 191, 190, 195, 197, 196, 198, 202, 203, 201, 199, 200, 204, 205, 206, 218, 219, 209, 215, 216, 212, 221, 214, 210, 211, 217, 207, 208, 220, 213, 222, 224, 223, 225, 227, 226, 228, 233, 232, 231, 230, 229, 234, 236, 235, 237, 238, 239, 241, 240, 242, 244, 243, 249, 250, 251, 252, 245, 246, 247, 248, 253, 254, 257, 258, 255, 256, 259, 260, 261, 262, 266, 267, 265, 263, 264, 268, 269, 270, 271, 287, 288, 274, 290, 291, 277, 296, 297, 280, 293, 294, 283, 299, 300, 286, 272, 273, 289, 275, 276, 292, 281, 282, 295, 278, 279, 298, 284, 285, 301, 505, 506, 304, 481, 482, 484, 483, 486, 485, 491, 492, 493, 494, 495, 487, 488, 489, 490, 496, 497, 500, 501, 498, 499, 326, 503, 328, 508, 509, 331, 548, 549, 334, 543, 544, 337, 546, 339, 551, 552, 342, 511, 512, 514, 513, 516, 515, 521, 522, 523, 524, 525, 517, 518, 519, 520, 526, 527, 530, 531, 528, 529, 364, 533, 534, 367, 538, 539, 370, 536, 372, 541, 374, 554, 376, 556, 378, 558, 380, 565, 566, 383, 560, 561, 386, 563, 388, 568, 569, 391, 589, 590, 394, 584, 585, 397, 587, 399, 592, 593, 402, 571, 572, 405, 574, 575, 408, 579, 580, 411, 577, 413, 582, 415, 595, 417, 597, 419, 599, 421, 606, 607, 424, 601, 602, 427, 604, 429, 609, 610, 432, 630, 631, 435, 625, 626, 438, 628, 440, 633, 634, 443, 612, 613, 446, 615, 616, 449, 620, 621, 452, 618, 454, 623, 456, 636, 458, 638, 460, 640, 462, 642, 643, 465, 645, 646, 468, 648, 649, 471, 651, 652, 474, 654, 655, 477, 657, 658, 480, 305, 306, 308, 307, 310, 309, 316, 317, 318, 319, 311, 312, 313, 314, 315, 320, 321, 324, 325, 322, 323, 502, 327, 504, 302, 303, 507, 329, 330, 510, 343, 344, 346, 345, 348, 347, 354, 355, 356, 357, 349, 350, 351, 352, 353, 358, 359, 362, 363, 360, 361, 532, 365, 366, 535, 371, 537, 368, 369, 540, 373, 542, 335, 336, 545, 338, 547, 332, 333, 550, 340, 341, 553, 375, 555, 377, 557, 379, 559, 384, 385, 562, 387, 564, 381, 382, 567, 389, 390, 570, 403, 404, 573, 406, 407, 576, 412, 578, 409, 410, 581, 414, 583, 395, 396, 586, 398, 588, 392, 393, 591, 400, 401, 594, 416, 596, 418, 598, 420, 600, 425, 426, 603, 428, 605, 422, 423, 608, 430, 431, 611, 444, 445, 614, 447, 448, 617, 453, 619, 450, 451, 622, 455, 624, 436, 437, 627, 439, 629, 433, 434, 632, 441, 442, 635, 457, 637, 459, 639, 461, 641, 463, 464, 644, 466, 467, 647, 469, 470, 650, 472, 473, 653, 475, 476, 656, 478, 479, 659, 665, 666, 662, 668, 664, 660, 661, 667, 663, 669, 678, 679, 672, 681, 682, 675, 684, 677, 670, 671, 680, 673, 674, 683, 676, 685, 691, 692, 688, 694, 690, 686, 687, 693, 689, 695, 704, 705, 698, 707, 708, 701, 710, 703, 696, 697, 706, 699, 700, 709, 702, 711, 717, 718, 714, 720, 716, 712, 713, 719, 715, 721, 730, 731, 724, 733, 734, 727, 736, 729, 722, 723, 732, 725, 726, 735, 728, 737, 738, 739, 740, 741, 742, 743, 747, 748, 746, 744, 745, 749, 750, 751, 763, 764, 754, 760, 761, 757, 766, 759, 755, 756, 762, 752, 753, 765, 758, 767, 769, 768, 770, 772, 771, 773, 778, 777, 776, 775, 774, 779, 781, 780, 782, 783, 784, 786, 785, 788, 787, 793, 794, 795, 796, 789, 790, 791, 792, 797, 798, 799, 802, 803, 800, 801, 804, 805, 806, 807, 811, 812, 810, 808, 809, 813, 814, 815, 816, 832, 833, 819, 835, 836, 822, 841, 842, 825, 838, 839, 828, 844, 845, 831, 817, 818, 834, 820, 821, 837, 826, 827, 840, 823, 824, 843, 829, 830, 846, 847, 849, 848, 850, 852, 851, 857, 858, 859, 860, 853, 854, 855, 856, 861, 862, 863, 866, 867, 864, 865, 868, 869, 870, 871, 875, 876, 874, 872, 873, 877, 878, 879, 880, 896, 897, 883, 899, 900, 886, 905, 906, 889, 902, 903, 892, 908, 909, 895, 881, 882, 898, 884, 885, 901, 890, 891, 904, 887, 888, 907, 893, 894, 910, 990, 992, 991, 994, 993, 999, 1000, 1001, 1002, 1003, 995, 996, 997, 998, 1004, 1005, 1006, 1009, 1010, 1007, 1008, 932, 1012, 1013, 935, 1017, 1018, 938, 1015, 940, 1020, 942, 1032, 1033, 945, 1035, 1036, 948, 1040, 1041, 951, 1038, 953, 1043, 955, 1022, 957, 1024, 959, 1028, 961, 1026, 963, 1030, 965, 1045, 967, 1047, 969, 1049, 971, 1051, 973, 1053, 975, 1055, 977, 1057, 979, 1059, 981, 1061, 983, 1063, 985, 1065, 987, 1067, 989, 911, 913, 912, 915, 914, 921, 922, 923, 924, 916, 917, 918, 919, 920, 925, 926, 927, 930, 931, 928, 929, 1011, 933, 934, 1014, 939, 1016, 936, 937, 1019, 941, 1021, 956, 1023, 958, 1025, 962, 1027, 960, 1029, 964, 1031, 943, 944, 1034, 946, 947, 1037, 952, 1039, 949, 950, 1042, 954, 1044, 966, 1046, 968, 1048, 970, 1050, 972, 1052, 974, 1054, 976, 1056, 978, 1058, 980, 1060, 982, 1062, 984, 1064, 986, 1066, 988, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1082, 1081, 1083, 1084, 1087, 1088, 1085, 1086, 1089, 1090, 1092, 1091, 1093, 1095, 1094, 1096, 1100, 1101, 1099, 1097, 1098, 1102, 1103, 1105, 1104, 1106, 1129, 1130, 1109, 1133, 1132, 1134, 1135, 1114, 1142, 1143, 1144, 1118, 1137, 1138, 1140, 1139, 1123, 1146, 1147, 1149, 1148, 1128, 1107, 1108, 1131, 1111, 1110, 1112, 1113, 1136, 1119, 1120, 1122, 1121, 1141, 1115, 1116, 1117, 1145, 1124, 1125, 1127, 1126, 1150, 1151, 1152, 1153, 1155, 1154, 1156, 1157, 1158, 1164, 1165, 1166, 1167, 1163, 1159, 1160, 1161, 1162, 1168, 1169, 1170, 1172, 1171, 1173, 1174, 1219, 1220, 1221, 1222, 1179, 1225, 1224, 1226, 1227, 1228, 1229, 1186, 1238, 1239, 1240, 1241, 1242, 1192, 1231, 1232, 1233, 1235, 1234, 1236, 1199, 1245, 1244, 1246, 1247, 1248, 1249, 1250, 1254, 1255, 1256, 1251, 1252, 1253, 1257, 1258, 1259, 1261, 1260, 1218, 1175, 1176, 1177, 1178, 1223, 1181, 1180, 1182, 1183, 1184, 1185, 1230, 1193, 1194, 1195, 1197, 1196, 1198, 1237, 1187, 1188, 1189, 1190, 1191, 1243, 1201, 1200, 1202, 1203, 1204, 1205, 1206, 1210, 1211, 1212, 1207, 1208, 1209, 1213, 1214, 1215, 1217, 1216, 1262, 1263, 1264, 1265, 1267, 1266, 1268, 1269, 1270, 1276, 1277, 1278, 1279, 1275, 1271, 1272, 1273, 1274, 1280, 1281, 1282, 1284, 1283, 1285, 1286, 1331, 1332, 1333, 1334, 1291, 1337, 1336, 1338, 1339, 1340, 1341, 1298, 1350, 1351, 1352, 1353, 1354, 1304, 1343, 1344, 1345, 1347, 1346, 1348, 1311, 1357, 1356, 1358, 1359, 1360, 1361, 1362, 1366, 1367, 1368, 1363, 1364, 1365, 1369, 1370, 1371, 1373, 1372, 1330, 1287, 1288, 1289, 1290, 1335, 1293, 1292, 1294, 1295, 1296, 1297, 1342, 1305, 1306, 1307, 1309, 1308, 1310, 1349, 1299, 1300, 1301, 1302, 1303, 1355, 1313, 1312, 1314, 1315, 1316, 1317, 1318, 1322, 1323, 1324, 1319, 1320, 1321, 1325, 1326, 1327, 1329, 1328, 1374, 1531, 1532, 1533, 1378, 1536, 1535, 1537, 1538, 1383, 1540, 1541, 1542, 1543, 1544, 1389, 1546, 1547, 1548, 1549, 1394, 1552, 1551, 1553, 1554, 1555, 1400, 1557, 1558, 1559, 1560, 1561, 1406, 1563, 1564, 1565, 1566, 1411, 1569, 1568, 1570, 1571, 1572, 1417, 1574, 1575, 1576, 1577, 1578, 1579, 1424, 1581, 1582, 1583, 1584, 1585, 1430, 1588, 1587, 1589, 1590, 1593, 1594, 1596, 1595, 1597, 1598, 1591, 1592, 1599, 1600, 1601, 1603, 1604, 1602, 1449, 1607, 1606, 1608, 1609, 1612, 1613, 1614, 1615, 1616, 1617, 1610, 1611, 1618, 1619, 1620, 1622, 1623, 1621, 1468, 1625, 1626, 1627, 1628, 1473, 1631, 1630, 1632, 1633, 1634, 1479, 1636, 1637, 1638, 1639, 1640, 1641, 1486, 1643, 1644, 1645, 1646, 1647, 1492, 1650, 1649, 1651, 1652, 1655, 1656, 1658, 1657, 1659, 1660, 1653, 1654, 1661, 1662, 1663, 1665, 1666, 1664, 1511, 1669, 1668, 1670, 1671, 1674, 1675, 1676, 1677, 1678, 1679, 1672, 1673, 1680, 1681, 1682, 1684, 1685, 1683, 1530, 1375, 1376, 1377, 1534, 1380, 1379, 1381, 1382, 1539, 1384, 1385, 1386, 1387, 1388, 1545, 1390, 1391, 1392, 1393, 1550, 1396, 1395, 1397, 1398, 1399, 1556, 1401, 1402, 1403, 1404, 1405, 1562, 1407, 1408, 1409, 1410, 1567, 1413, 1412, 1414, 1415, 1416, 1573, 1418, 1419, 1420, 1421, 1422, 1423, 1580, 1425, 1426, 1427, 1428, 1429, 1586, 1432, 1431, 1433, 1434, 1441, 1442, 1435, 1436, 1438, 1437, 1439, 1440, 1443, 1444, 1445, 1448, 1446, 1447, 1605, 1451, 1450, 1452, 1453, 1460, 1461, 1454, 1455, 1456, 1457, 1458, 1459, 1462, 1463, 1464, 1467, 1465, 1466, 1624, 1469, 1470, 1471, 1472, 1629, 1475, 1474, 1476, 1477, 1478, 1635, 1480, 1481, 1482, 1483, 1484, 1485, 1642, 1487, 1488, 1489, 1490, 1491, 1648, 1494, 1493, 1495, 1496, 1503, 1504, 1497, 1498, 1500, 1499, 1501, 1502, 1505, 1506, 1507, 1510, 1508, 1509, 1667, 1513, 1512, 1514, 1515, 1522, 1523, 1516, 1517, 1518, 1519, 1520, 1521, 1524, 1525, 1526, 1529, 1527, 1528, 1686, 1688, 1687, 1690, 1689, 1691, 1692, 1694, 1693, 1696, 1695, 1697, 1698, 1700, 1699, 1702, 1701, 1703, 1704, 1705, 1707, 1706, 1708, 1709, 1712, 1713, 1710, 1711, 1715, 1714, 1717, 1716, 1718, 1719, 1720, 1722, 1721, 1723, 1724, 1726, 1725, 1728, 1727, 1729, 1730, 1731, 1733, 1732, 1734, 1735, 1738, 1739, 1736, 1737, 1741, 1740, 1743, 1742, 1744, 1745, 1746, 1748, 1747, 1749, 1750, 1751, 1752, 1754, 1753, 1755, 1757, 1756, 1758, 1759, 1761, 1760, 1762, 1769, 1770, 1771, 1773, 1772, 1768, 1763, 1764, 1765, 1767, 1766, 1774, 1775, 1776, 1777, 1779, 1778, 1780, 1840, 1841, 1842, 1844, 1843, 1786, 1847, 1846, 1848, 1849, 1852, 1853, 1850, 1851, 1855, 1854, 1856, 1857, 1858, 1859, 1860, 1863, 1864, 1861, 1862, 1806, 1873, 1874, 1875, 1876, 1878, 1877, 1813, 1866, 1867, 1868, 1869, 1871, 1870, 1820, 1881, 1880, 1882, 1883, 1886, 1887, 1884, 1885, 1888, 1889, 1890, 1891, 1892, 1893, 1896, 1897, 1894, 1895, 1839, 1781, 1782, 1783, 1785, 1784, 1845, 1788, 1787, 1789, 1790, 1793, 1794, 1791, 1792, 1796, 1795, 1797, 1798, 1799, 1800, 1801, 1804, 1805, 1802, 1803, 1865, 1814, 1815, 1816, 1817, 1819, 1818, 1872, 1807, 1808, 1809, 1810, 1812, 1811, 1879, 1822, 1821, 1823, 1824, 1827, 1828, 1825, 1826, 1829, 1830, 1831, 1832, 1833, 1834, 1837, 1838, 1835, 1836, 1898]
def perm1 : List ℕ := permHalf1 ++ permHalf1.map (· + NN)
def ac0 : List (ℕ × ℕ) := []
def r6_0 : List ((ℕ × ℕ) × List ℕ) := []
abbrev T6 : List (ℕ × ℕ) := (r6_0.map Prod.fst ++ ac0)
def r5_0 : List ((ℕ × ℕ) × List ℕ) := [((31, 6), []), ((16399, 6), []), ((47, 5), []), ((79, 5), []), ((143, 5), []), ((271, 7), []), ((8215, 6), []), ((8327, 6), []), ((8455, 6), []), ((55, 5), []), ((87, 5), []), ((151, 7), []), ((16519, 6), []), ((16647, 6), []), ((103, 7), []), ((391, 6), []), ((4123, 6), []), ((12307, 6), []), ((4147, 5), []), ((4179, 5), []), ((4243, 7), []), ((59, 5), []), ((91, 5), []), ((283, 7), []), ((8243, 5), []), ((8467, 7), []), ((2077, 6), []), ((18445, 6), []), ((2093, 5), []), ((2125, 5), []), ((2317, 7), []), ((6169, 6), []), ((2105, 5), []), ((2137, 5), []), ((2329, 7), []), ((61, 5), []), ((93, 5), []), ((157, 7), []), ((16429, 5), []), ((16525, 7), []), ((4153, 5), []), ((4249, 7), []), ((1054, 6), []), ((17422, 6), []), ((1070, 5), []), ((1102, 5), []), ((1166, 5), []), ((1294, 7), []), ((9238, 6), []), ((9350, 6), []), ((9478, 6), []), ((1078, 5), []), ((1110, 5), []), ((1174, 7), []), ((17542, 6), []), ((17670, 6), []), ((1126, 7), []), ((1414, 6), [])]
abbrev T5 : List (ℕ × ℕ) := (r5_0.map Prod.fst ++ T6)
def r4_0 : List ((ℕ × ℕ) × List ℕ) := [((15, 8), []), ((8199, 7), []), ((23, 8), []), ((16391, 7), []), ((39, 8), []), ((71, 8), []), ((135, 8), []), ((263, 8), []), ((4115, 8), []), ((4227, 8), []), ((27, 8), []), ((267, 8), []), ((8211, 8), []), ((51, 7), []), ((83, 7), []), ((147, 7), []), ((131091, 5), []), ((275, 7), []), ((99, 8), []), ((291, 7), []), ((323, 7), []), ((2061, 8), []), ((2073, 8), []), ((2337, 7), []), ((2369, 7), []), ((29, 8), []), ((16397, 8), []), ((45, 7), []), ((77, 7), []), ((141, 7), []), ((131085, 5), []), ((269, 7), []), ((149, 8), []), ((16517, 8), []), ((101, 8), []), ((165, 7), []), ((197, 7), []), ((4121, 8), []), ((4241, 8), []), ((4257, 7), []), ((4289, 7), []), ((57, 7), []), ((89, 7), []), ((153, 7), []), ((131097, 5), []), ((281, 7), []), ((105, 6), []), ((113, 6), []), ((609, 7), []), ((66081, 7), []), ((33345, 7), []), ((1038, 8), []), ((9222, 7), []), ((1046, 8), []), ((17414, 7), []), ((1062, 8), []), ((1094, 8), []), ((1158, 8), []), ((1286, 8), []), ((1050, 7), [])]
def r4_1 : List ((ℕ × ℕ) × List ℕ) := [((1290, 8), []), ((1170, 8), []), ((1122, 8), []), ((1052, 7), []), ((1172, 8), []), ((1124, 8), []), ((1176, 7), []), ((1304, 7), []), ((102, 7), []), ((4122, 7), []), ((4242, 8), []), ((154, 7), []), ((282, 8), []), ((106, 7), []), ((114, 7), []), ((226, 6), []), ((354, 7), []), ((610, 7), []), ((2076, 7), []), ((6168, 7), []), ((2328, 8), []), ((156, 8), []), ((284, 7), []), ((108, 7), []), ((116, 7), []), ((228, 7), []), ((612, 7), []), ((4248, 8), []), ((120, 8), []), ((184, 7), []), ((312, 7), []), ((216, 7), []), ((344, 7), []), ((408, 7), []), ((616, 7), []), ((624, 7), []), ((736, 7), []), ((864, 7), [])]
abbrev T4 : List (ℕ × ℕ) := (r4_0.map Prod.fst ++ (r4_1.map Prod.fst ++ T5))
def r3_0 : List ((ℕ × ℕ) × List ℕ) := [((7, 11), [103, 391, 151, 271, 31, 39, 71, 135, 263, 47, 55, 79, 87, 143, 15, 23, 8327, 8455, 16519, 16647, 8215, 16399, 8199, 16391]), ((4099, 9), []), ((11, 9), []), ((8195, 9), []), ((19, 10), [51, 83, 55, 59, 87, 91, 4147, 4179, 8243, 23, 27, 4115, 8211, 147, 275, 151, 283, 4243, 8467, 31, 4123, 8215, 12307, 131091]), ((35, 9), []), ((67, 9), []), ((131, 8), []), ((259, 10), []), ((2053, 9), []), ((6145, 8), []), ((2057, 9), []), ((10241, 9), []), ((2065, 8), []), ((2081, 8), []), ((2113, 8), []), ((2305, 10), []), ((13, 10), [45, 77, 47, 61, 79, 93, 2093, 2125, 16429, 15, 29, 2061, 16397, 141, 269, 157, 271, 2317, 16525, 31, 2077, 16399, 18445, 131085]), ((21, 9), []), ((16389, 9), []), ((37, 9), []), ((69, 9), []), ((133, 10), []), ((261, 8), []), ((4105, 8), []), ((4113, 9), []), ((20481, 9), []), ((4129, 8), []), ((4161, 8), []), ((4225, 10), []), ((25, 10), [57, 89, 59, 61, 91, 93, 2105, 2137, 4153, 27, 29, 2073, 4121, 153, 281, 157, 283, 2329, 4249, 31, 2077, 4123, 6169, 131097]), ((16393, 8), []), ((41, 8), []), ((73, 8), []), ((265, 8), [])]
def r3_1 : List ((ℕ × ℕ) × List ℕ) := [((8209, 8), []), ((8449, 8), []), ((49, 8), []), ((81, 8), []), ((145, 8), []), ((16513, 8), []), ((97, 9), []), ((65569, 8), []), ((161, 7), []), ((289, 7), []), ((545, 7), []), ((32833, 8), []), ((33281, 8), []), ((193, 7), []), ((321, 7), []), ((577, 7), []), ((66049, 8), []), ((1030, 11), [1126, 1414, 1174, 1294, 1054, 1062, 1094, 1158, 1286, 1070, 1078, 1102, 1110, 1166, 1038, 1046, 9350, 9478, 17542, 17670, 9238, 17422, 9222, 17414]), ((1034, 9), []), ((9218, 8), []), ((1042, 9), []), ((17410, 8), []), ((1058, 9), []), ((1090, 9), []), ((1154, 9), []), ((1282, 9), []), ((1036, 9), []), ((1060, 9), []), ((1156, 9), []), ((1048, 8), []), ((17416, 8), []), ((1064, 7), []), ((1096, 7), []), ((1288, 9), []), ((9344, 8), [])]
def r3_2 : List ((ℕ × ℕ) × List ℕ) := [((1072, 7), []), ((1104, 7), []), ((1168, 9), []), ((17536, 8), []), ((1120, 9), []), ((1408, 8), []), ((14, 8), []), ((22, 8), []), ((38, 8), []), ((70, 8), []), ((134, 8), []), ((262, 8), []), ((12290, 8), []), ((4114, 9), []), ((20482, 8), []), ((4226, 9), []), ((4354, 8), []), ((26, 9), []), ((16394, 8), []), ((42, 8), []), ((74, 8), []), ((266, 10), []), ((8210, 9), []), ((8322, 8), []), ((8450, 9), []), ((50, 8), []), ((82, 8), []), ((146, 9), []), ((274, 8), []), ((16514, 8), []), ((16642, 8), []), ((98, 10), []), ((65570, 8), []), ((162, 7), []), ((290, 8), [])]
def r3_3 : List ((ℕ × ℕ) × List ℕ) := [((32834, 8), []), ((33282, 8), []), ((322, 8), []), ((66050, 8), []), ((386, 8), []), ((2060, 9), []), ((2180, 8), []), ((6272, 8), []), ((2072, 9), []), ((2088, 7), []), ((2120, 7), []), ((2312, 9), []), ((2144, 7), []), ((2336, 8), []), ((28, 9), []), ((16396, 9), []), ((44, 8), []), ((76, 8), []), ((140, 8), []), ((268, 9), []), ((8324, 8), []), ((52, 8), []), ((84, 8), []), ((148, 10), []), ((16516, 9), []), ((100, 10), []), ((65572, 8), []), ((164, 8), []), ((292, 7), []), ((196, 8), []), ((388, 8), []), ((4120, 9), []), ((20488, 9), []), ((4232, 8), []), ((4144, 7), [])]
def r3_4 : List ((ℕ × ℕ) × List ℕ) := [((4176, 7), []), ((4240, 9), []), ((20608, 9), []), ((4192, 7), []), ((4256, 8), []), ((4288, 8), []), ((56, 9), []), ((32792, 7), []), ((88, 9), []), ((65560, 7), []), ((152, 10), []), ((280, 10), []), ((536, 7), []), ((16424, 8), []), ((16456, 8), []), ((16520, 10), []), ((16648, 8), []), ((104, 9), []), ((65576, 8), []), ((168, 7), []), ((296, 8), []), ((552, 7), []), ((32840, 8), []), ((33288, 8), []), ((200, 7), []), ((328, 8), []), ((584, 7), []), ((66056, 8), []), ((8240, 8), []), ((8272, 8), []), ((8336, 8), []), ((8288, 7), []), ((8480, 8), []), ((8576, 8), []), ((112, 9), [])]
def r3_5 : List ((ℕ × ℕ) × List ℕ) := [((65584, 8), []), ((176, 8), []), ((304, 7), []), ((560, 7), []), ((32848, 8), []), ((208, 8), []), ((336, 7), []), ((592, 7), []), ((16480, 7), []), ((16544, 8), []), ((16576, 8), []), ((16768, 8), []), ((224, 8), []), ((131168, 7), []), ((352, 8), []), ((262240, 7), []), ((608, 10), []), ((524384, 6), []), ((65696, 8), []), ((65824, 8), []), ((66080, 10), []), ((32960, 8), []), ((33408, 8), []), ((66176, 8), [])]
abbrev T3 : List (ℕ × ℕ) := (r3_0.map Prod.fst ++ (r3_1.map Prod.fst ++ (r3_2.map Prod.fst ++ (r3_3.map Prod.fst ++ (r3_4.map Prod.fst ++ (r3_5.map Prod.fst ++ T4))))))
def r2_0 : List ((ℕ × ℕ) × List ℕ) := [((3, 12), [7]), ((2049, 11), [2305]), ((5, 12), [7]), ((4097, 11), [4225]), ((9, 11), [13]), ((8193, 9), []), ((17, 11), [19]), ((16385, 9), []), ((33, 11), [35, 37, 97, 41, 49, 2081, 4129, 65569, 39, 99, 101, 161, 289, 545, 45, 51, 57, 165, 291, 609, 2337, 4257, 66081, 103]), ((32769, 9), []), ((65, 11), [67, 69, 97, 73, 81, 2113, 4161, 32833, 71, 99, 101, 193, 321, 577, 77, 83, 89, 197, 323, 609, 2369, 4289, 33345, 103]), ((65537, 9), []), ((129, 10), []), ((257, 10), []), ((513, 9), []), ((1026, 12), [1030]), ((1028, 12), [1030]), ((1032, 10), []), ((1056, 10), []), ((1152, 10), [])]
def r2_1 : List ((ℕ × ℕ) × List ℕ) := [((6, 11), [7]), ((4098, 10), []), ((10, 11), [266]), ((8194, 10), []), ((18, 11), []), ((16386, 9), []), ((34, 11), []), ((32770, 9), []), ((66, 11), []), ((65538, 9), []), ((130, 10), []), ((258, 11), []), ((262146, 8), []), ((514, 9), []), ((2056, 10), []), ((2080, 9), []), ((2176, 8), []), ((2304, 11), [2305]), ((12, 11), []), ((20, 11), [148])]
def r2_2 : List ((ℕ × ℕ) × List ℕ) := [((36, 11), []), ((68, 11), []), ((132, 11), []), ((4104, 9), []), ((4128, 9), []), ((4224, 11), [4225]), ((24, 12), [25, 152, 280, 26, 28, 2072, 4120, 1048, 27, 29, 156, 282, 2073, 2328, 4121, 4248, 153, 154, 281, 284, 408, 1050, 1052, 1176, 1304, 2076, 4122, 6168, 56, 88, 57, 89, 184, 216, 312, 344, 120, 32792, 65560, 536]), ((16392, 11), []), ((40, 11), [56, 104, 41, 42, 44, 296, 16424, 65576, 120, 168, 552, 1064, 2088, 45, 57, 106]), ((32776, 9), []), ((72, 11), [88, 104, 73, 74, 76, 328, 16456, 32840, 120, 200, 584, 1096, 2120, 77, 89, 106]), ((65544, 9), []), ((136, 10), []), ((264, 11), []), ((262152, 8), []), ((520, 9), []), ((8208, 11), []), ((8224, 9), []), ((8320, 9), []), ((8448, 11), [])]
def r2_3 : List ((ℕ × ℕ) × List ℕ) := [((48, 11), [56, 112, 49, 50, 52, 176, 8240, 65584, 120, 304, 560, 1072, 4144, 51, 57, 114]), ((80, 11), [88, 112, 81, 82, 84, 208, 8272, 32848, 120, 336, 592, 1104, 4176, 83, 89, 114]), ((144, 11), []), ((16416, 9), []), ((16512, 11), []), ((96, 12), [98, 100, 608, 97, 1120, 99, 101, 1122, 1124, 2144, 4192, 102, 609, 610, 612, 103, 1126, 524384, 104, 112, 106, 108, 114, 116, 616, 624, 105, 113, 120, 8288, 16480, 224, 352, 228, 354, 736, 864, 226, 131168, 262240]), ((65568, 11), []), ((160, 10), []), ((131104, 7), []), ((288, 10), []), ((262176, 7), []), ((544, 10), []), ((524320, 7), []), ((32832, 11), []), ((32896, 9), []), ((33280, 11), []), ((192, 10), []), ((65664, 9), []), ((66048, 11), []), ((384, 9), [])]
def r2_4 : List ((ℕ × ℕ) × List ℕ) := [((640, 9), [])]
abbrev T2 : List (ℕ × ℕ) := (r2_0.map Prod.fst ++ (r2_1.map Prod.fst ++ (r2_2.map Prod.fst ++ (r2_3.map Prod.fst ++ (r2_4.map Prod.fst ++ T3)))))
def r1_0 : List ((ℕ × ℕ) × List ℕ) := [((1, 14), [135, 263, 39, 71, 133, 259, 131, 261, 35, 37, 67, 69, 129, 257, 149, 33, 65, 41, 49, 73, 81, 99, 101, 2305, 4225, 145, 265, 97, 2081, 2113, 4129, 4161, 15, 23, 7, 27, 29, 13, 19, 11, 21, 3, 5, 25, 9, 17, 8449, 16513, 2053, 4099, 2057, 4113, 2065, 4105, 2049, 4097, 8195, 16389, 6145, 8209, 16393, 8193, 16385, 10241, 20481, 32769, 65537, 32833, 65569, 513, 33281, 66049]), ((1024, 13), [1026]), ((2, 14), [98, 50, 82, 262, 258, 259, 1282, 4354, 266, 22, 38, 70, 274, 23, 39, 71, 18, 34, 66, 19, 26, 35, 67, 1042, 1058, 1090, 4114, 27, 42, 74, 290, 322, 8450, 6, 7, 1030, 14, 15, 3, 1026, 10, 4098, 11, 1034, 4099, 8210, 8194, 8195, 9218, 12290, 16642, 16394, 16386, 17410, 20482, 32834, 65570, 146, 130, 1154, 131, 4226, 134, 386, 32770, 65538, 8322, 262146, 16514, 514, 33282, 66050]), ((2048, 12), [2049]), ((8, 14), [280, 268, 282, 152, 264, 266, 156, 136, 16648, 16520, 140, 265, 267, 28, 56, 88, 40, 72, 26, 14, 24, 12, 2312, 29, 1288, 44, 76, 1290, 10, 16396, 42, 74, 16424, 16456, 15, 27, 13, 25, 16394, 16392, 11, 4232, 9, 41, 73, 2060, 16393, 2072, 4120, 296, 328, 1038, 1036, 1048, 2056, 4104, 120, 104, 1034, 1032, 20488, 2057, 4105, 17416, 262152, 32776, 65544, 32840, 65576, 520, 33288, 66056]), ((8192, 12), [8208]), ((32, 14), [608, 544, 98, 100, 104, 112, 96, 66080, 38, 99, 101, 34, 36, 40, 48, 97, 39, 35, 37, 44, 50, 33, 41, 49, 120, 42, 52, 56, 65570, 65572, 65576, 65584, 65568, 65569, 1122, 1124, 1120, 1062, 1058, 1060, 1056, 2080, 4128, 2081, 4129, 524320, 8224, 16416, 8240, 16424, 224, 352, 160, 288, 65696, 65824, 161, 289, 164, 290, 162, 292, 176, 296, 168, 304, 2336, 4256, 8480, 16544, 131104, 262176]), ((32768, 12), [32832]), ((128, 13), [132, 144, 4224, 16512, 129, 130, 136, 1152, 133, 148, 152, 4225, 16520, 8320, 146, 1154, 1156, 1168, 4226, 4240, 16516, 20608, 131, 134, 140, 145, 4232, 8322, 8324, 8336, 9344, 16513, 16514, 17536, 135, 149, 156, 1158, 1170, 1172, 4227, 4241, 4242, 4248, 16517, 160, 192, 2176, 164, 176, 196, 208, 2180, 4256, 4288, 6272, 16544, 16576, 224, 32896, 65664, 32960, 65696, 384, 386, 388, 1408, 8576, 16768, 640, 33408, 66176]), ((131072, 9), []), ((512, 12), [33280]), ((524288, 8), [])]
abbrev T1 : List (ℕ × ℕ) := (r1_0.map Prod.fst ++ ([(4, 14)] ++ ([(4096, 12)] ++ ([(16, 14)] ++ ([(16384, 12)] ++ ([(64, 14)] ++ ([(65536, 12)] ++ ([(256, 13)] ++ ([(262144, 9)] ++ T2)))))))))
def gtypes : List Gt := [(false, 0, 1), (false, 0, 2), (false, 0, 3), (false, 0, 4), (false, 0, 5), (false, 0, 6), (false, 0, 7), (false, 0, 8), (false, 0, 9), (false, 1, 2), (false, 1, 3), (false, 1, 4), (false, 1, 5), (false, 1, 6), (false, 1, 7), (false, 1, 8), (false, 1, 9), (false, 2, 3), (false, 2, 4), (false, 2, 5), (false, 2, 6), (false, 2, 7), (false, 2, 8), (false, 2, 9), (false, 3, 4), (false, 3, 5), (false, 3, 6), (false, 3, 7), (false, 3, 8), (false, 3, 9), (false, 4, 5), (false, 4, 6), (false, 4, 7), (false, 4, 8), (false, 4, 9), (false, 5, 6), (false, 5, 7), (false, 5, 8), (false, 5, 9), (false, 6, 7), (false, 6, 8), (false, 6, 9), (true, 0, 5), (true, 0, 6), (true, 1, 5), (true, 1, 6), (true, 2, 5), (true, 2, 6), (true, 3, 5), (true, 3, 6), (true, 4, 5), (true, 4, 6), (false, 7, 8), (true, 0, 1), (true, 0, 2), (true, 0, 3), (true, 0, 4), (false, 7, 9), (false, 8, 9), (true, 1, 4), (true, 2, 3), (true, 5, 7), (true, 6, 7), (true, 5, 8), (true, 6, 8), (true, 0, 9), (true, 0, 7), (true, 0, 8), (true, 3, 8), (true, 4, 7), (true, 1, 8), (true, 2, 7), (true, 3, 9), (true, 4, 9), (true, 1, 9), (true, 2, 9), (true, 3, 4), (true, 1, 7), (true, 2, 8), (true, 5, 6), (true, 1, 3), (true, 2, 4), (true, 3, 7), (true, 4, 8), (true, 5, 9), (true, 6, 9), (true, 1, 2), (true, 7, 9), (true, 8, 9), (true, 7, 8)]
def slA : List ℕ := [96, 40, 48, 72, 80, 34, 36, 66, 68, 24, 10, 12, 18, 20, 6, 32, 64, 8, 16, 2, 4, 1, 128, 256, 1024, 3, 5, 1026, 1028, 2048, 4096, 8192, 16384, 32768, 65536, 512, 33, 65, 132, 144, 258, 264, 9, 17, 32832, 65568, 8208, 16392, 2304, 4224, 8448, 16512, 2049, 4097, 33280, 66048, 131072, 262144, 524288]
def v0 : List (ℕ × Gt × ℕ) := [(0, (false, 0, 1), 1), (1, (false, 0, 2), 1), (2, (false, 0, 3), 1), (3, (false, 0, 4), 1), (4, (false, 0, 5), 1), (5, (false, 0, 6), 1), (6, (false, 0, 7), 1), (7, (false, 0, 8), 1), (8, (false, 0, 9), 1), (9, (false, 1, 2), 2), (10, (false, 1, 3), 2), (11, (false, 1, 4), 2), (12, (false, 1, 5), 2), (13, (false, 1, 6), 2), (14, (false, 1, 7), 2), (15, (false, 1, 8), 2), (16, (false, 1, 9), 2), (17, (false, 2, 3), 4), (18, (false, 2, 4), 4), (19, (false, 2, 5), 4), (20, (false, 2, 6), 4), (21, (false, 2, 7), 4), (22, (false, 2, 8), 4), (23, (false, 2, 9), 4), (24, (false, 3, 4), 8), (25, (false, 3, 5), 8), (26, (false, 3, 6), 8), (27, (false, 3, 7), 8), (28, (false, 3, 8), 8), (29, (false, 3, 9), 8)]
def v1 : List (ℕ × Gt × ℕ) := [(30, (false, 4, 5), 16), (31, (false, 4, 6), 16), (32, (false, 4, 7), 16), (33, (false, 4, 8), 16), (34, (false, 4, 9), 16), (35, (false, 5, 6), 32), (36, (false, 5, 7), 32), (37, (false, 5, 8), 32), (38, (false, 5, 9), 32), (39, (false, 6, 7), 64), (40, (false, 6, 8), 64), (41, (false, 6, 9), 64)]
def fb42 : ℕ × ℕ := (686, 80263313735781359893267650642981464808478349922342338803919948039580050518398794654721230784135104519648293938490812784294302121622044562415609425456774706203219840162849731711984882328825020583399370260480)
def qG42 : List (ℕ × ℕ) := [(65, 11), (1, 14), (3, 12), (5, 12), (9, 11), (17, 11), (2049, 11), (4097, 11), (32832, 11), (64, 14), (1024, 13), (32768, 12), (96, 12), (1026, 12), (1028, 12), (66, 11), (32, 14), (2, 14), (4, 14), (8, 14), (16, 14), (128, 13), (256, 13), (2048, 12), (4096, 12), (34, 11), (36, 11), (40, 11), (48, 11), (24, 12), (512, 12), (33280, 11), (65536, 12), (65568, 11), (8192, 12), (16384, 12), (33, 11), (68, 11), (72, 11), (80, 11), (6, 11), (10, 11), (12, 11), (18, 11), (20, 11), (66048, 11), (8208, 11), (16392, 11), (132, 11), (258, 11), (2304, 11), (4224, 11), (144, 11), (264, 11), (8448, 11), (16512, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb44 : ℕ × ℕ := (546, 15296536885576341203612394700135670051639247820780701205133306363859649289831019749853428913748538761801609942895099613074259995592468347519409741397163940656971776)
def qG44 : List (ℕ × ℕ) := [(96, 12), (36, 11), (40, 11), (32, 14), (48, 11), (33, 11), (66, 11), (10, 11), (2, 14), (3, 12), (1026, 12), (6, 11), (18, 11), (258, 11), (72, 11), (64, 14), (8, 14), (4, 14), (16, 14), (1, 14), (1024, 13), (256, 13), (2048, 12), (32768, 12), (128, 13), (65568, 11), (5, 12), (1028, 12), (24, 12), (32832, 11), (2049, 11), (65536, 12), (2304, 11), (512, 12), (8192, 12), (4096, 12), (16384, 12), (33280, 11), (34, 11), (65, 11), (68, 11), (80, 11), (9, 11), (17, 11), (12, 11), (20, 11), (264, 11), (4097, 11), (16392, 11), (8208, 11), (8448, 11), (66048, 11), (132, 11), (144, 11), (16512, 11), (4224, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb48 : ℕ × ℕ := (598, 129676320867952076886084902608243521631457208819416713180373750238284427274441247962448515432095553518591147735759217812805139348332297190841673337793518416867754683111175866031104)
def qG48 : List (ℕ × ℕ) := [(24, 12), (72, 11), (10, 11), (8, 14), (96, 12), (12, 11), (48, 11), (9, 11), (34, 11), (32, 14), (36, 11), (33, 11), (80, 11), (264, 11), (66, 11), (64, 14), (16, 14), (2, 14), (4, 14), (1, 14), (256, 13), (8192, 12), (32768, 12), (1024, 13), (128, 13), (16392, 11), (65568, 11), (3, 12), (5, 12), (32832, 11), (8208, 11), (1026, 12), (512, 12), (16384, 12), (1028, 12), (65536, 12), (8448, 11), (2048, 12), (4096, 12), (33280, 11), (40, 11), (68, 11), (18, 11), (65, 11), (17, 11), (20, 11), (6, 11), (258, 11), (2049, 11), (2304, 11), (4097, 11), (66048, 11), (144, 11), (132, 11), (16512, 11), (4224, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb52 : ℕ × ℕ := (745, 7321300402128577043725066991971930312173345937632636085128582133869684018471025053364255452065593154185611941560758237482966234013840659073223050399254565738284919695170908700197229179532178189391734920919482769145247858688)
def qG52 : List (ℕ × ℕ) := [(33, 11), (65, 11), (128, 13), (256, 13), (34, 11), (36, 11), (66, 11), (68, 11), (3, 12), (5, 12), (96, 12), (32, 14), (64, 14), (132, 11), (258, 11), (2304, 11), (1, 14), (2, 14), (4, 14), (8, 14), (16, 14), (1024, 13), (4224, 11), (144, 11), (264, 11), (8448, 11), (16512, 11), (24, 12), (2048, 12), (4096, 12), (8192, 12), (16384, 12), (1026, 12), (1028, 12), (32768, 12), (65536, 12), (512, 12), (40, 11), (48, 11), (72, 11)]
def fb53 : ℕ × ℕ := (671, 307572595358200705584727781544095968074925744845014369233375382770952438395499655112595705823456355711687977978539110630408703010285128821749248934397996304281594831107616645370641168385020386905030656)
def qG53 : List (ℕ × ℕ) := [(40, 11), (72, 11), (96, 12), (48, 11), (80, 11), (264, 11), (256, 13), (258, 11), (36, 11), (68, 11), (32, 14), (64, 14), (34, 11), (66, 11), (24, 12), (12, 11), (2, 14), (1, 14), (8, 14), (16, 14), (4, 14), (1024, 13), (5, 12), (1028, 12), (2048, 12), (3, 12), (1026, 12), (128, 13), (10, 11), (2304, 11), (18, 11), (33, 11), (65, 11), (6, 11), (9, 11), (4096, 12), (17, 11), (2049, 11), (4097, 11), (16384, 12), (8192, 12), (32768, 12), (65536, 12), (512, 12), (20, 11), (8448, 11), (16392, 11), (8208, 11), (32832, 11), (65568, 11), (132, 11), (4224, 11), (144, 11), (16512, 11), (33280, 11), (66048, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb55 : ℕ × ℕ := (726, 1384326834630706173895108410256436051598313226551207607520644431622121543088685924674849520254754770774853728400404755545420238108214127409074821956006860156625366135273308320619781862689701002184224013143015388348416)
def qG55 : List (ℕ × ℕ) := [(33, 11), (65, 11), (96, 12), (8208, 11), (1026, 12), (1028, 12), (48, 11), (80, 11), (1024, 13), (8192, 12), (34, 11), (36, 11), (66, 11), (68, 11), (32, 14), (64, 14), (1, 14), (8, 14), (16, 14), (2, 14), (4, 14), (3, 12), (5, 12), (24, 12), (256, 13), (128, 13), (40, 11), (72, 11), (17, 11), (2049, 11), (4097, 11), (10, 11), (12, 11), (2048, 12), (4096, 12), (8448, 11), (264, 11), (16384, 12), (16392, 11), (9, 11), (32768, 12), (65536, 12), (512, 12), (18, 11), (20, 11), (6, 11), (258, 11), (2304, 11), (32832, 11), (65568, 11), (132, 11), (4224, 11), (144, 11), (16512, 11), (33280, 11), (66048, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb57 : ℕ × ℕ := (676, 9802849693438412418591173115984434358040580877415260823856989953089518025447352129417153882130115539803878428068893138291762185050102702618345851323719616815191237058546260907887922694689349624068636929)
def qG57 : List (ℕ × ℕ) := [(131072, 9), (10, 11), (34, 11), (66, 11), (40, 11), (72, 11), (6, 11), (18, 11), (3, 12), (96, 12), (12, 11), (24, 12), (9, 11), (36, 11), (68, 11), (48, 11), (128, 13), (2, 14), (8, 14), (32, 14), (64, 14), (4, 14), (16, 14), (1, 14), (512, 12), (1024, 13), (256, 13), (5, 12), (132, 11), (4224, 11), (144, 11), (16512, 11), (1026, 12), (4096, 12), (16384, 12), (32768, 12), (65536, 12), (33280, 11), (66048, 11), (1028, 12), (2048, 12), (8192, 12), (80, 11), (33, 11), (65, 11), (20, 11), (17, 11), (16392, 11), (32832, 11), (65568, 11), (4097, 11), (258, 11), (264, 11), (8208, 11), (2049, 11), (2304, 11), (8448, 11), (524288, 8), (262144, 9)]
def fb59 : ℕ × ℕ := (671, 307572595358200705584727781544095968074932829316199624022601244092577090393299882334325209888456316797143200224067077023477991911148916674792344620627063544814401765649449973823727368907770447349809152)
def qG59 : List (ℕ × ℕ) := [(48, 11), (80, 11), (20, 11), (24, 12), (16, 14), (17, 11), (34, 11), (66, 11), (40, 11), (72, 11), (144, 11), (6, 11), (264, 11), (12, 11), (10, 11), (2, 14), (8, 14), (32, 14), (64, 14), (4, 14), (1, 14), (3, 12), (1026, 12), (256, 13), (128, 13), (1024, 13), (2048, 12), (16384, 12), (8208, 11), (258, 11), (5, 12), (1028, 12), (96, 12), (16392, 11), (2049, 11), (8192, 12), (2304, 11), (16512, 11), (4096, 12), (18, 11), (32768, 12), (65536, 12), (512, 12), (9, 11), (36, 11), (68, 11), (33, 11), (65, 11), (132, 11), (8448, 11), (4224, 11), (4097, 11), (32832, 11), (65568, 11), (33280, 11), (66048, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb61 : ℕ × ℕ := (513, 943554842780938078043866422432893046803520873812931561078881586585043057286258565485499751066306550405769090801198170011330250507524812573630645687033861)
def qG61 : List (ℕ × ℕ) := [(40, 11), (96, 12), (33, 11), (34, 11), (36, 11), (32, 14), (48, 11), (65568, 11), (72, 11), (65, 11), (66, 11), (512, 12), (9, 11), (68, 11), (80, 11), (64, 14), (8, 14), (128, 13), (1, 14), (2, 14), (4, 14), (16, 14), (32768, 12), (1024, 13), (256, 13), (3, 12), (24, 12), (132, 11), (144, 11), (5, 12), (4224, 11), (16512, 11), (1026, 12), (65536, 12), (32832, 11), (1028, 12), (4096, 12), (16384, 12), (33280, 11), (2048, 12), (8192, 12), (10, 11), (66048, 11), (12, 11), (17, 11), (18, 11), (6, 11), (20, 11), (16392, 11), (4097, 11), (2049, 11), (8208, 11), (264, 11), (258, 11), (2304, 11), (8448, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb65 : ℕ × ℕ := (694, 20567472917436712123055732068054721153990126638803630759507966461072375942384324595446060568895986829974632979647215697262635327341600083047446924141771896264038834732648078599043359241759861061987589276305154)
def qG65 : List (ℕ × ℕ) := [(9, 11), (17, 11), (1, 14), (33, 11), (65, 11), (3, 12), (5, 12), (2049, 11), (4097, 11), (96, 12), (40, 11), (48, 11), (72, 11), (80, 11), (24, 12), (32, 14), (64, 14), (8, 14), (16, 14), (2, 14), (4, 14), (1024, 13), (1026, 12), (1028, 12), (128, 13), (256, 13), (512, 12), (2048, 12), (4096, 12), (32768, 12), (65536, 12), (8192, 12), (16384, 12), (33280, 11), (66048, 11), (34, 11), (36, 11), (66, 11), (68, 11), (10, 11)]
def fb66 : ℕ × ℕ := (671, 307573763342998816866703753684027027356710264053966600259781365025311333451445329761424124016399628470130246579201016108746974726616990979410390519557450676400937873814663761875085744610663174244532228)
def qG66 : List (ℕ × ℕ) := [(9, 11), (33, 11), (65, 11), (17, 11), (1, 14), (4097, 11), (3, 12), (2049, 11), (5, 12), (40, 11), (72, 11), (24, 12), (8, 14), (10, 11), (12, 11), (1024, 13), (32, 14), (64, 14), (16, 14), (128, 13), (2, 14), (4, 14), (1026, 12), (1028, 12), (256, 13), (4096, 12), (96, 12), (144, 11), (2048, 12), (4224, 11), (132, 11), (16384, 12), (16512, 11), (8192, 12), (32768, 12), (65536, 12), (512, 12), (48, 11), (80, 11), (34, 11), (66, 11), (36, 11), (68, 11), (18, 11), (20, 11), (6, 11), (16392, 11), (8208, 11), (32832, 11), (65568, 11), (264, 11), (258, 11), (2304, 11), (8448, 11), (33280, 11), (66048, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb68 : ℕ × ℕ := (617, 17002899388306639275441705613688564400518048922074524019567552380990787010566874558307051794718306127334345918645561523520154554106421379071774674339888185085530612741235054264375574529)
def qG68 : List (ℕ × ℕ) := [(18, 11), (6, 11), (34, 11), (66, 11), (10, 11), (2, 14), (3, 12), (20, 11), (48, 11), (80, 11), (16, 14), (12, 11), (17, 11), (24, 12), (40, 11), (72, 11), (8, 14), (4, 14), (32, 14), (64, 14), (1, 14), (256, 13), (1024, 13), (128, 13), (8192, 12), (9, 11), (1026, 12), (5, 12), (1028, 12), (96, 12), (258, 11), (16392, 11), (16384, 12), (2048, 12), (4096, 12), (2304, 11), (32768, 12), (65536, 12), (264, 11), (8208, 11), (8448, 11), (512, 12), (36, 11), (68, 11), (33, 11), (65, 11), (2049, 11), (4097, 11), (32832, 11), (65568, 11), (144, 11), (132, 11), (16512, 11), (4224, 11), (33280, 11), (66048, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb70 : ℕ × ℕ := (458, 93398978477002765186558208068195372148547639776289702997654089013030048061323138473625003869985637852801143452344336279219622924178168064)
def qG70 : List (ℕ × ℕ) := [(12, 11), (24, 12), (40, 11), (72, 11), (8, 14), (9, 11), (6, 11), (10, 11), (18, 11), (34, 11), (66, 11), (36, 11), (48, 11), (68, 11), (80, 11), (20, 11), (2, 14), (4, 14), (16, 14), (32, 14), (64, 14), (1, 14), (256, 13), (3, 12), (1026, 12), (1024, 13), (128, 13), (2048, 12), (5, 12), (1028, 12), (96, 12), (264, 11), (8192, 12), (16384, 12), (4096, 12), (8448, 11), (32768, 12), (65536, 12), (2304, 11), (2049, 11), (258, 11), (512, 12), (17, 11), (33, 11), (65, 11), (16392, 11), (8208, 11), (4097, 11), (32832, 11), (65568, 11), (144, 11), (132, 11), (16512, 11), (4224, 11), (33280, 11), (66048, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb72 : ℕ × ℕ := (458, 93398978477002765186558208068195658835874638535228654350266001773897647631946784508765471068590561218160654592173507545803099283432937728)
def qG72 : List (ℕ × ℕ) := [(10, 11), (12, 11), (24, 12), (40, 11), (72, 11), (9, 11), (8, 14), (264, 11), (16392, 11), (48, 11), (80, 11), (258, 11), (96, 12), (36, 11), (68, 11), (20, 11), (16, 14), (32, 14), (64, 14), (4, 14), (2, 14), (1, 14), (256, 13), (1024, 13), (128, 13), (8192, 12), (512, 12), (5, 12), (3, 12), (1028, 12), (1026, 12), (16384, 12), (2048, 12), (4096, 12), (32768, 12), (65536, 12), (8208, 11), (8448, 11), (33280, 11), (66048, 11)]
def fb74 : ℕ × ℕ := (489, 12487759324219970202549691502226469417947054752529086513687593073021711581793994538149586488425274776972720354978347705764044334944932551621371171)
def qG74 : List (ℕ × ℕ) := [(10, 11), (34, 11), (66, 11), (18, 11), (6, 11), (2, 14), (258, 11), (3, 12), (1026, 12), (36, 11), (68, 11), (96, 12), (256, 13), (264, 11), (12, 11), (4, 14), (32, 14), (64, 14), (8, 14), (1, 14), (16, 14), (1024, 13), (128, 13), (2048, 12), (512, 12), (5, 12), (1028, 12), (24, 12), (16384, 12), (8192, 12), (4096, 12), (32768, 12), (65536, 12), (2049, 11), (2304, 11), (33280, 11), (66048, 11), (40, 11), (72, 11), (33, 11), (65, 11), (20, 11), (48, 11), (80, 11), (8448, 11), (9, 11), (17, 11), (16392, 11), (132, 11), (8208, 11), (4097, 11), (144, 11), (16512, 11), (32832, 11), (65568, 11), (4224, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb76 : ℕ × ℕ := (526, 128285958699140895455795722043747401640829983369877350247390273663279626285099464876034316332564978492154928617959643352872066353681620879990789684901727699472)
def qG76 : List (ℕ × ℕ) := [(34, 11), (36, 11), (66, 11), (68, 11), (2, 14), (4, 14), (32, 14), (64, 14), (24, 12), (3, 12), (5, 12), (33, 11), (65, 11), (1, 14), (1026, 12), (1028, 12), (8, 14), (16, 14), (128, 13), (256, 13), (1024, 13), (8192, 12), (16384, 12), (10, 11), (12, 11), (18, 11), (20, 11), (40, 11), (48, 11), (72, 11), (80, 11), (9, 11), (17, 11), (144, 11), (264, 11), (2048, 12), (4096, 12), (96, 12), (8448, 11), (16512, 11), (8208, 11), (16392, 11), (32768, 12), (65536, 12), (512, 12), (6, 11), (132, 11), (258, 11), (2049, 11), (4097, 11), (2304, 11), (4224, 11), (32832, 11), (65568, 11), (33280, 11), (66048, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb77 : ℕ × ℕ := (622, 1087845300568979842186564297854663232033276803318567000530964820372858096267935475984907355391575335926630366168408192427663130860182146029344775908043760155270626031290514127407836889105)
def qG77 : List (ℕ × ℕ) := [(34, 11), (66, 11), (10, 11), (6, 11), (2, 14), (1026, 12), (18, 11), (3, 12), (258, 11), (264, 11), (256, 13), (40, 11), (72, 11), (8448, 11), (12, 11), (36, 11), (8, 14), (32, 14), (64, 14), (4, 14), (16, 14), (1, 14), (128, 13), (1024, 13), (2048, 12), (96, 12), (24, 12), (5, 12), (1028, 12), (16384, 12), (4096, 12), (132, 11), (144, 11), (8192, 12), (16512, 11), (4224, 11), (2049, 11), (2304, 11), (32768, 12), (65536, 12), (512, 12), (68, 11), (9, 11), (16392, 11), (48, 11), (80, 11), (33, 11), (65, 11), (20, 11), (17, 11), (4097, 11), (8208, 11), (32832, 11), (65568, 11), (33280, 11), (66048, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb79 : ℕ × ℕ := (741, 1059091427102544597535480867142455853300884230801166642194428226052195030635147594582476888846048471272560143756236351209246197728358163409942820498003995763390680332573105547146506011663150771414837383937871011939255296)
def qG79 : List (ℕ × ℕ) := [(96, 12), (40, 11), (48, 11), (72, 11), (80, 11), (34, 11), (36, 11), (66, 11), (68, 11), (33, 11), (65, 11), (32, 14), (64, 14), (24, 12), (9, 11), (17, 11), (8, 14), (16, 14), (2, 14), (4, 14), (1, 14), (1024, 13), (32768, 12), (65536, 12), (128, 13), (256, 13), (3, 12), (5, 12), (512, 12), (1026, 12), (1028, 12), (2048, 12), (4096, 12), (33280, 11), (66048, 11), (32832, 11), (65568, 11), (8192, 12), (16384, 12), (12, 11), (18, 11), (10, 11), (20, 11), (6, 11), (2049, 11), (4097, 11), (8208, 11), (16392, 11), (132, 11), (258, 11), (144, 11), (264, 11), (2304, 11), (4224, 11), (8448, 11), (16512, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb80 : ℕ × ℕ := (494, 4683003944812933193373542276357409436860791650325888752051199494656115117642726070756624777165075856987975367020458125332792163190108016582109186)
def qG80 : List (ℕ × ℕ) := [(258, 11), (264, 11), (34, 11), (66, 11), (1026, 12), (2, 14), (3, 12), (18, 11), (6, 11), (40, 11), (72, 11), (24, 12), (8, 14), (9, 11), (12, 11), (16392, 11), (4, 14), (32, 14), (64, 14), (16, 14), (1, 14), (256, 13), (2048, 12), (8192, 12), (1024, 13), (128, 13), (2304, 11), (8448, 11), (2049, 11), (8208, 11), (5, 12), (1028, 12), (10, 11), (16384, 12), (96, 12), (4096, 12), (32768, 12), (65536, 12), (512, 12), (36, 11), (68, 11), (20, 11), (48, 11), (80, 11), (33, 11), (65, 11), (17, 11), (4097, 11), (132, 11), (144, 11), (16512, 11), (4224, 11), (32832, 11), (65568, 11), (33280, 11), (66048, 11), (262144, 9), (131072, 9), (524288, 8)]
def fb82 : ℕ × ℕ := (489, 12487759324219970202549691502226469417947198096192585893157193080136770408888333169023446211205533490313229826389648919916390993991650441750930723)
def qG82 : List (ℕ × ℕ) := [(40, 11), (72, 11), (9, 11), (10, 11), (12, 11), (8, 14), (16392, 11), (24, 12), (264, 11), (16384, 12), (258, 11), (256, 13), (48, 11), (80, 11), (20, 11), (18, 11), (16, 14), (32, 14), (64, 14), (4, 14), (2, 14), (1, 14), (128, 13), (1024, 13), (8192, 12), (5, 12), (3, 12), (96, 12), (132, 11), (1028, 12), (1026, 12), (4096, 12), (144, 11), (16512, 11), (4224, 11), (2048, 12), (8208, 11), (8448, 11), (32768, 12), (65536, 12), (512, 12), (17, 11), (36, 11), (68, 11), (34, 11), (66, 11), (2304, 11), (33, 11), (65, 11), (6, 11), (4097, 11), (2049, 11), (32832, 11), (65568, 11), (33280, 11), (66048, 11), (131072, 9), (262144, 9), (524288, 8)]
def fb84 : ℕ × ℕ := (407, 41361413787027052443948334740980223074006015359311513508399982042500844693241098635208206685210470688908303420056380916742)
def qG84 : List (ℕ × ℕ) := [(32, 14), (33, 11), (34, 11), (36, 11), (40, 11), (48, 11), (96, 12), (65568, 11), (64, 14), (65, 11), (65536, 12), (66, 11), (68, 11), (72, 11), (80, 11), (1, 14), (2, 14), (4, 14), (8, 14), (16, 14), (512, 12), (1024, 13), (32768, 12), (128, 13), (256, 13), (3, 12), (5, 12), (24, 12), (66048, 11), (2048, 12), (4096, 12), (1026, 12), (1028, 12), (8192, 12), (16384, 12), (33280, 11), (32832, 11), (6, 11), (9, 11), (17, 11)]
def fb86 : ℕ × ℕ := (574, 366078102353428762303190919108208893723586202933176603706330804350954045090885756354337448495397521857094812770745141880623404661061686881562267112569060801610609021947904)
def qG86 : List (ℕ × ℕ) := [(132, 11), (258, 11), (1026, 12), (1028, 12), (12, 11), (18, 11), (2, 14), (4, 14), (10, 11), (20, 11), (34, 11), (36, 11), (66, 11), (68, 11), (3, 12), (5, 12), (1, 14), (8, 14), (16, 14), (32, 14), (64, 14), (2048, 12), (4096, 12), (1024, 13), (128, 13), (256, 13), (2049, 11), (4097, 11), (2304, 11), (4224, 11), (24, 12), (96, 12), (8192, 12), (16384, 12), (6, 11), (32768, 12), (65536, 12), (512, 12), (144, 11), (264, 11)]
def fb87 : ℕ × ℕ := (466, 59604416018477441717215353295010917548591326389466848768180805133760060600120020224820086102208804572933123748452170768316675816724897988738)
def qG87 : List (ℕ × ℕ) := [(128, 13), (144, 11), (132, 11), (96, 12), (48, 11), (80, 11), (512, 12), (33, 11), (65, 11), (36, 11), (40, 11), (68, 11), (72, 11), (4224, 11), (34, 11), (66, 11), (32, 14), (64, 14), (16, 14), (1, 14), (8, 14), (4, 14), (2, 14), (256, 13), (1024, 13), (16512, 11), (24, 12), (5, 12), (3, 12), (33280, 11), (66048, 11), (1028, 12), (1026, 12), (4096, 12), (32768, 12), (65536, 12), (16384, 12), (2048, 12), (8192, 12), (17, 11)]
def fb89 : ℕ × ℕ := (539, 449918844577980637727640965331866997934375681687467175308426209425089502581967698018758860684950535551810540864944869565865941971164011535679784286516746283687938)
def qG89 : List (ℕ × ℕ) := [(524288, 8), (96, 12), (40, 11), (48, 11), (72, 11), (80, 11), (33, 11), (65, 11), (34, 11), (36, 11), (66, 11), (68, 11), (32, 14), (64, 14), (24, 12), (9, 11), (8, 14), (16, 14), (1, 14), (2, 14), (4, 14), (128, 13), (256, 13), (1024, 13), (3, 12), (5, 12), (144, 11), (264, 11), (132, 11), (258, 11), (1026, 12), (1028, 12), (2048, 12), (4096, 12), (2304, 11), (4224, 11), (8448, 11), (16512, 11), (8192, 12), (16384, 12), (32768, 12), (65536, 12), (512, 12), (17, 11), (10, 11), (12, 11), (18, 11), (20, 11), (6, 11), (2049, 11), (4097, 11), (32832, 11), (65568, 11), (8208, 11), (16392, 11), (33280, 11), (66048, 11), (131072, 9), (262144, 9)]
abbrev MsT := List (ℕ × List (ℕ × ℕ))
def cvT (N : ℕ) (Ms : MsT) (tt : List (List ℕ)) : Bool := Ms.all (fun x => mFull x.2) && (List.range N).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)) || Ms.any (fun x => Nat.beq t x.1))
def tyC (gs : List Gt) (Q : List (ℕ × ℕ)) (K i : ℕ) (e : Gt) (fb : ℕ × ℕ) (Ms : MsT) (tt : List (List ℕ)) : Bool :=
  (Nat.blt e.2.1 10 && Nat.blt e.2.2 10) && (Nat.ble K 20 && Q.all (fun x => Nat.ble K (x.2 + 15))) && pOk 0 Q && fbOk [e] (gs.take i) fb && cvT (K + 1) Ms tt
noncomputable def triv1 (gs : List Gt) (raw : List (ℕ × ℕ)) (K : ℕ) (x : ℕ × Gt × ℕ) : Bool :=
  tyC gs (tabE x.2.1 [] (pick raw [x.2.2])) K x.1 x.2.1 (1, 0) [] [List.range (K + 1)] && !chkT topC [x.2.1] (tabE x.2.1 [] (pick raw [x.2.2])) (1, 0) 0 K (List.range (K + 1)) FF 1
def subT (T Q : List (ℕ × ℕ)) : Bool := Q.all (fun y => T.any (fun x => Nat.beq x.1 y.1 && Nat.beq x.2 y.2))
def laC (gs : List Gt) (Q : List (ℕ × ℕ)) (K : ℕ) (fb : ℕ × ℕ) (Ms : MsT) (tt : List (List ℕ)) : Bool :=
  (Nat.ble K 20 && Q.all (fun x => Nat.ble K (x.2 + 15))) && pOk 0 Q && fbOk [] gs fb && cvT (K + 1) Ms tt
end hz17
section hz18
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {R : ℕ → ℕ}
variable (m : ℕ)
def gv (w : List ℕ) (g : Gate) : ℕ := match g.op, g.inputs with
  | .and, [] => m
  | .and, [i] => w.getD i 0
  | .and, i :: j :: _ => w.getD i 0 &&& w.getD j 0
  | .or, [] => 0
  | .or, [i] => w.getD i 0
  | .or, i :: j :: _ => w.getD i 0 ||| w.getD j 0
  | .not, [] => m
  | .not, i :: _ => w.getD i 0 ^^^ m
  | _, _ => 0
def ex (gs : List Gate) (w : List ℕ) : List ℕ := gs.foldl (fun w g => w ++ [gv m w g]) w
end hz18
section hz19
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {R : ℕ → ℕ}
def f (x : Fin 10 → Bool) : Bool := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 8) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)
def EF : ℕ := ((((((((((((rawP.getD 0 0 &&& rawP.getD 1 0) ||| (rawP.getD 0 0 &&& rawP.getD 2 0)) ||| (rawP.getD 1 0 &&& rawP.getD 8 0)) ||| (rawP.getD 2 0 &&& rawP.getD 7 0)) ||| (rawP.getD 3 0 &&& rawP.getD 4 0)) ||| (rawP.getD 3 0 &&& rawP.getD 8 0)) ||| (rawP.getD 4 0 &&& rawP.getD 7 0)) ||| (rawP.getD 5 0 &&& rawP.getD 6 0)) ||| (rawP.getD 5 0 &&& rawP.getD 9 0)) ||| (rawP.getD 6 0 &&& rawP.getD 9 0)) ||| (rawP.getD 7 0 &&& rawP.getD 9 0)) ||| (rawP.getD 8 0 &&& rawP.getD 9 0))
end hz19
section hz20
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segX_ok : segsX.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segY_ok : segsY.all segOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HX_eq : HX = bitsOf segsX := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HY_eq : HY = bitsOf segsY := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt1 : AA < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segXR_ok : segsX.all segOkR = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma segYR_ok : segsY.all segOkR = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma lanes_ok : (List.range 84).all laneOk = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma HXY_lt : HX < 2 ^ NN ∧ HY < 2 ^ NN ∧ 100 < NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma GMD_eq : GMD = 2 ^ (NN - 1) - 1 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma PLN_eq : PLN = 2 ^ (NN * 12) := by decide +kernel
lemma geo13 : geo 13 7 = 302268352895954163081217 := by decide +kernel
lemma geo12 : geo 12 7 = 4723519685917965029377 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_TG : AA &&& TG = AA := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma TG_lt : TG < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma AA_lt : AA < 2 ^ NN := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma raw_good : rawP.all (fun w => segsX.all (segGood w 0) && segsY.all (segGood w NN)) = true := by decide +kernel
lemma ffull : mFull [(FF, 1)] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hr_0 : (List.range 10).all (fun v => Nat.beq (rho2 perm0 (rawP.getD v 0)) (rawP.getD (aut0 v) 0)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sym0_0 : symOk perm0 0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hr_1 : (List.range 10).all (fun v => Nat.beq (rho2 perm1 (rawP.getD v 0)) (rawP.getD (aut1 v) 0)) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sym0_1 : symOk perm1 0 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk0 : r6_0.all (okU topC ac0) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk1 : r5_0.all (okU topC T6) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk2 : r4_0.all (okU topC T5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk3 : r4_1.all (okU topC T5) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk4 : r3_0.all (okU topC T4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk5 : r3_1.all (okU topC T4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk6 : r3_2.all (okU topC T4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk7 : r3_3.all (okU topC T4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk8 : r3_4.all (okU topC T4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk9 : r3_5.all (okU topC T4) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk10 : r2_0.all (okU topC T3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk11 : r2_1.all (okU topC T3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk12 : r2_2.all (okU topC T3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk13 : r2_3.all (okU topC T3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk14 : r2_4.all (okU topC T3) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk15 : r1_0.all (okU topC T2) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_4 : symOk perm1 4 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_4096 : symOk perm1 4096 2048 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_16 : symOk perm1 16 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_16384 : symOk perm1 16384 8192 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_64 : symOk perm0 64 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_65536 : symOk perm0 65536 32768 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_256 : symOk perm1 256 128 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem symz_262144 : symOk perm1 262144 131072 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk16 : v0.all (triv1 gtypes T1 15) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk17 : v1.all (triv1 gtypes T1 15) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk18 : subT T1 qG42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk19 : tyC gtypes (tabE (true, 0, 5) [] qG42) 15 42 (true, 0, 5) fb42 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk20 : chkT topC [(true, 0, 5)] (tabE (true, 0, 5) [] qG42) fb42 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk21 : subT T1 qG44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk22 : tyC gtypes (tabE (true, 1, 5) [] qG44) 15 44 (true, 1, 5) fb44 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk23 : chkT topC [(true, 1, 5)] (tabE (true, 1, 5) [] qG44) fb44 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk24 : chkT topC [(true, 1, 5)] (tabE (true, 1, 5) [] qG44) fb44 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk25 : subT T1 qG48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk26 : tyC gtypes (tabE (true, 3, 5) [] qG48) 15 48 (true, 3, 5) fb48 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk27 : chkT topC [(true, 3, 5)] (tabE (true, 3, 5) [] qG48) fb48 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk28 : chkT topC [(true, 3, 5)] (tabE (true, 3, 5) [] qG48) fb48 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk29 : subT T1 qG52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk30 : tyC gtypes (tabE (false, 7, 8) [] qG52) 15 52 (false, 7, 8) fb52 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk31 : chkT topC [(false, 7, 8)] (tabE (false, 7, 8) [] qG52) fb52 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk32 : subT T1 qG53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk33 : tyC gtypes (tabE (true, 0, 1) [] qG53) 15 53 (true, 0, 1) fb53 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk34 : chkT topC [(true, 0, 1)] (tabE (true, 0, 1) [] qG53) fb53 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk35 : subT T1 qG55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk36 : tyC gtypes (tabE (true, 0, 3) [] qG55) 15 55 (true, 0, 3) fb55 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk37 : chkT topC [(true, 0, 3)] (tabE (true, 0, 3) [] qG55) fb55 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk38 : subT T1 qG57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk39 : tyC gtypes (tabE (false, 7, 9) [] qG57) 15 57 (false, 7, 9) fb57 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk40 : chkT topC [(false, 7, 9)] (tabE (false, 7, 9) [] qG57) fb57 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk41 : chkT topC [(false, 7, 9)] (tabE (false, 7, 9) [] qG57) fb57 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk42 : subT T1 qG59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk43 : tyC gtypes (tabE (true, 1, 4) [] qG59) 15 59 (true, 1, 4) fb59 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk44 : chkT topC [(true, 1, 4)] (tabE (true, 1, 4) [] qG59) fb59 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk45 : chkT topC [(true, 1, 4)] (tabE (true, 1, 4) [] qG59) fb59 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk46 : subT T1 qG61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk47 : tyC gtypes (tabE (true, 5, 7) [] qG61) 15 61 (true, 5, 7) fb61 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk48 : chkT topC [(true, 5, 7)] (tabE (true, 5, 7) [] qG61) fb61 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk49 : chkT topC [(true, 5, 7)] (tabE (true, 5, 7) [] qG61) fb61 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk50 : subT T1 qG65 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk51 : tyC gtypes (tabE (true, 0, 9) [] qG65) 15 65 (true, 0, 9) fb65 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk52 : chkT topC [(true, 0, 9)] (tabE (true, 0, 9) [] qG65) fb65 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk53 : subT T1 qG66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk54 : tyC gtypes (tabE (true, 0, 7) [] qG66) 15 66 (true, 0, 7) fb66 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk55 : chkT topC [(true, 0, 7)] (tabE (true, 0, 7) [] qG66) fb66 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk56 : chkT topC [(true, 0, 7)] (tabE (true, 0, 7) [] qG66) fb66 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk57 : subT T1 qG68 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk58 : tyC gtypes (tabE (true, 3, 8) [] qG68) 15 68 (true, 3, 8) fb68 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk59 : chkT topC [(true, 3, 8)] (tabE (true, 3, 8) [] qG68) fb68 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk60 : chkT topC [(true, 3, 8)] (tabE (true, 3, 8) [] qG68) fb68 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk61 : subT T1 qG70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk62 : tyC gtypes (tabE (true, 1, 8) [] qG70) 15 70 (true, 1, 8) fb70 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk63 : chkT topC [(true, 1, 8)] (tabE (true, 1, 8) [] qG70) fb70 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk64 : chkT topC [(true, 1, 8)] (tabE (true, 1, 8) [] qG70) fb70 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk65 : subT T1 qG72 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk66 : tyC gtypes (tabE (true, 3, 9) [] qG72) 15 72 (true, 3, 9) fb72 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk67 : chkT topC [(true, 3, 9)] (tabE (true, 3, 9) [] qG72) fb72 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk68 : chkT topC [(true, 3, 9)] (tabE (true, 3, 9) [] qG72) fb72 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk69 : subT T1 qG74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk70 : tyC gtypes (tabE (true, 1, 9) [] qG74) 15 74 (true, 1, 9) fb74 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk71 : chkT topC [(true, 1, 9)] (tabE (true, 1, 9) [] qG74) fb74 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk72 : chkT topC [(true, 1, 9)] (tabE (true, 1, 9) [] qG74) fb74 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk73 : subT T1 qG76 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk74 : tyC gtypes (tabE (true, 3, 4) [] qG76) 15 76 (true, 3, 4) fb76 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk75 : chkT topC [(true, 3, 4)] (tabE (true, 3, 4) [] qG76) fb76 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk76 : subT T1 qG77 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk77 : tyC gtypes (tabE (true, 1, 7) [] qG77) 15 77 (true, 1, 7) fb77 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk78 : chkT topC [(true, 1, 7)] (tabE (true, 1, 7) [] qG77) fb77 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk79 : chkT topC [(true, 1, 7)] (tabE (true, 1, 7) [] qG77) fb77 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk80 : subT T1 qG79 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk81 : tyC gtypes (tabE (true, 5, 6) [] qG79) 15 79 (true, 5, 6) fb79 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk82 : chkT topC [(true, 5, 6)] (tabE (true, 5, 6) [] qG79) fb79 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk83 : subT T1 qG80 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk84 : tyC gtypes (tabE (true, 1, 3) [] qG80) 15 80 (true, 1, 3) fb80 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk85 : chkT topC [(true, 1, 3)] (tabE (true, 1, 3) [] qG80) fb80 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk86 : chkT topC [(true, 1, 3)] (tabE (true, 1, 3) [] qG80) fb80 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk87 : subT T1 qG82 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk88 : tyC gtypes (tabE (true, 3, 7) [] qG82) 15 82 (true, 3, 7) fb82 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk89 : chkT topC [(true, 3, 7)] (tabE (true, 3, 7) [] qG82) fb82 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk90 : chkT topC [(true, 3, 7)] (tabE (true, 3, 7) [] qG82) fb82 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk91 : subT T1 qG84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk92 : tyC gtypes (tabE (true, 5, 9) [] qG84) 15 84 (true, 5, 9) fb84 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk93 : chkT topC [(true, 5, 9)] (tabE (true, 5, 9) [] qG84) fb84 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk94 : chkT topC [(true, 5, 9)] (tabE (true, 5, 9) [] qG84) fb84 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk95 : subT T1 qG86 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk96 : tyC gtypes (tabE (true, 1, 2) [] qG86) 15 86 (true, 1, 2) fb86 [] [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk97 : chkT topC [(true, 1, 2)] (tabE (true, 1, 2) [] qG86) fb86 0 15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk98 : subT T1 qG87 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk99 : tyC gtypes (tabE (true, 7, 9) [] qG87) 15 87 (true, 7, 9) fb87 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk100 : chkT topC [(true, 7, 9)] (tabE (true, 7, 9) [] qG87) fb87 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk101 : chkT topC [(true, 7, 9)] (tabE (true, 7, 9) [] qG87) fb87 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk102 : subT T1 qG89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk103 : tyC gtypes (tabE (true, 7, 8) [] qG89) 15 89 (true, 7, 8) fb89 [] [[0], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]] = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk104 : chkT topC [(true, 7, 8)] (tabE (true, 7, 8) [] qG89) fb89 0 15 [0] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem zk105 : chkT topC [(true, 7, 8)] (tabE (true, 7, 8) [] qG89) fb89 0 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] FF 1 = false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qA : (((Nat.ble 16 20 && (pick T1 slA).all (fun x => Nat.ble 16 (x.2 + 15))) && pOk 0 (pick T1 slA)) && fbOk [] gtypes (1, 1) && (List.range 17).all (fun t => ([[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]] : List (List ℕ)).any (fun ts => ts.any (Nat.beq t)))) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem qB0 : okLs (pick T1 slA) 16 (1, 1) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] = true := by decide +kernel
end hz20
section hz21
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {R : ℕ → ℕ}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma EF_ok : EF &&& mz 0 = tz 0 := by decide +kernel
end hz21
variable {R : ℕ → ℕ}
lemma op_comm (d : Bool) (a b : ℕ) : op d a b = op d b a := by
  cases d <;> simp [op, Nat.and_comm, Nat.or_comm]
lemma op_bit (d : Bool) (a b i : ℕ) : (op d a b).testBit i =
    bif d then a.testBit i || b.testBit i else a.testBit i && b.testBit i := by
  cases d <;> simp [op]
lemma op_self (d : Bool) (a : ℕ) : op d a a = a := by cases d <;> simp [op]
lemma Al.symm {d : Bool} {a b : ℕ} (h : Al R d a b) : Al R d b a := by unfold Al at *; rwa [Nat.and_comm]
lemma al0 (d : Bool) (a b : ℕ) : Al Z0 d a b := by simp [Al, Z0]
lemma Sol.mono {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Sol R m T q' S' := by
  induction h with
  | done h => intro q' S' _ hs; exact .done (hs h)
  | un h _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .un (hs h) (ih (by omega) (Set.insert_subset_insert hs))
  | bi h1 h2 ha _ ih =>
    intro q' S' hq hs
    obtain ⟨r, rfl⟩ : ∃ r, q' = r + 1 := ⟨q' - 1, by omega⟩
    exact .bi (hs h1) (hs h2) ha (ih (by omega) (Set.insert_subset_insert hs))
lemma Sol.rel {R' : ℕ → ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Sol R' m T q S := by
  induction h with
  | done h => exact .done h
  | un h _ ih => exact .un h ih
  | bi h1 h2 ha _ ih => exact .bi h1 h2 (hR _ _ _ ha) ih
lemma Sol.to0 {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) : Sol Z0 m T q S := h.rel fun d a b _ => al0 d a b
lemma Live.sol {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : Sol Z0 m T k (S : Set ℕ) := by
  induction h with
  | stop => exact .done (by simp)
  | @un k t a U _ ih =>
    refine .un (a := a) (by simp) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; grind
  | @bi k t d a b U _ _ _ ih =>
    refine .bi (d := d) (a := a) (b := b) (by simp) (by simp) (al0 _ _ _) (ih.mono le_rfl ?_)
    intro x hx; simp at hx ⊢; grind
lemma Sol.live {m T q : ℕ} {S : Set ℕ} (h : Sol R m T q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Live R m T k t S0 := by
  induction h with
  | @done q S h => exact ⟨0, by omega, 0, {T}, by simpa using h, .stop⟩
  | @un q S a ha _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_, .un (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
  | @bi q S d a b ha hb hal _ ih =>
    obtain ⟨k, hk, t, S1, hs, hl⟩ := ih
    by_cases hg : op d a b ∈ S1
    · by_cases hab : a = b
      · subst hab; rw [op_self] at hs
        exact ⟨k, by omega, t, S1, fun x hx => (hs hx).elim (fun e => e ▸ ha) id, hl⟩
      refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (op d a b))), ?_, .bi hab hal (by rwa [Finset.insert_erase hg])⟩
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | ⟨h1, h2⟩
      · exact ha
      · exact hb
      · exact (hs h1).resolve_left h2
    · exact ⟨k, by omega, t, S1, fun x hx => (hs hx).resolve_left (fun e => hg (e ▸ hx)), hl⟩
lemma C_mono {m : ℕ} {S S' : Set ℕ} (h : S ⊆ S') : C m S ⊆ C m S' := Set.union_subset_union_left _ h
lemma sub_C (m : ℕ) (S : Set ℕ) : S ⊆ C m S := Set.subset_union_left
lemma Un.live {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) (t + 1) S := by obtain ⟨U, rfl, rfl⟩ := h; exact .un hl
lemma Bi.live {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S') :
    Live R m T (k + 1) t S := by obtain ⟨hab, U, rfl, rfl, hal⟩ := h; exact .bi hab hal hl
lemma Bi.symm {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') : Bi R d b a S S' := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  exact ⟨hab.symm, U, Finset.insert_comm _ _ _, by rw [op_comm], hal.symm⟩
lemma Un.sub {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') : a ∈ S ∧ S' ⊆ insert (a ^^^ m) S := by
  obtain ⟨U, rfl, rfl⟩ := h
  exact ⟨by simp, Finset.insert_subset_insert _ (Finset.subset_insert _ _)⟩
lemma Bi.sub {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') :
    a ∈ S ∧ b ∈ S ∧ S' ⊆ insert (op d a b) S := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  refine ⟨by simp, by simp, Finset.insert_subset_insert _ ?_⟩
  intro x hx; simp [hx]
lemma Un.sol {m T a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (a := a) (sub_C _ _ (by simpa using ha)) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Bi.sol {m T a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 m T q (C m S')) :
    Sol Z0 m T (q + 1) (C m S) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (a := a) (b := b) (sub_C _ _ (by simpa using ha)) (sub_C _ _ (by simpa using hb)) (al0 _ _ _) (hs.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx
  · have := hsub hx; simp at this
    rcases this with rfl | h'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr hx)
lemma Un.min {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Bi.min {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : Min R m T k t S' :=
  ⟨hl, fun q hq hs => hm (q + 1) (by omega) (h.sol hs)⟩
lemma Un.fresh {m T a k t : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : a ^^^ m ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Bi.fresh {m T a b k t : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hl : Live R m T k t S')
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m S)) : op d a b ∉ C m S := by
  intro hg
  apply hm k (by omega)
  refine hl.sol.mono le_rfl fun x hx => ?_
  have := h.sub.2.2 hx; simp at this
  rcases this with rfl | h'
  · exact hg
  · exact Or.inl h'
lemma Min.size {m T : ℕ} : ∀ {k t : ℕ} {S : Finset ℕ}, Min R m T k t S → S.card + t ≤ k + 1 ∧ t ≤ k := by
  intro k t S ⟨hl, hm⟩
  induction hl with
  | stop => simp
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have ih := ih (hu.min hl hm).2
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have ih := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    rw [Finset.card_insert_of_notMem hf] at ih; omega
lemma phi_un {m a n c : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (h1 : c ≠ n) (h2 : c ^^^ m ≠ n) :
    Un m c (phi a n X) (phi a n X') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨insert a (U.erase n), ?_, ?_⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_bi {a n b c : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (h1 : b ≠ n) (h2 : c ≠ n)
    (h3 : op d b c ≠ n) : Bi R d b c (phi a n X) (phi a n X') := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := h
  refine ⟨hab, insert a (U.erase n), ?_, ?_, hal⟩ <;> ext x <;> simp [phi] <;> grind
lemma phi_back {m a : ℕ} {X : Finset ℕ} (h : a ^^^ m ∈ X) : Un m a (phi a (a ^^^ m) X) X :=
  ⟨X.erase (a ^^^ m), rfl, by rw [Finset.insert_erase h]⟩
lemma phi_start {m a : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hn : a ^^^ m ∉ S) : phi a (a ^^^ m) S' = S := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn
  simp [phi, hn.2]
lemma un_keep {m c n : ℕ} {X X' : Finset ℕ} (h : Un m c X X') (hn : n ∈ X) (h1 : c ≠ n) : n ∈ X' := by
  obtain ⟨U, rfl, rfl⟩ := h
  simp at hn ⊢; exact Or.inr (hn.resolve_left (Ne.symm h1))
lemma bi_keep {b c n : ℕ} {d : Bool} {X X' : Finset ℕ} (h : Bi R d b c X X') (hn : n ∈ X) (h1 : b ≠ n)
    (h2 : c ≠ n) : n ∈ X' := by
  obtain ⟨_, U, rfl, rfl, _⟩ := h
  simp at hn ⊢; rcases hn with h | h | h
  · exact absurd h.symm h1
  · exact absurd h.symm h2
  · exact Or.inr h
lemma first_move {m T : ℕ} : ∀ (k t : ℕ) (S : Finset ℕ), Min R m T k t S → 2 ≤ S.card →
    (∃ k0 d a b S1, k = k0 + 1 ∧ Bi R d a b S S1 ∧ Live R m T k0 t S1) ∨
    (∃ k0 t0 a d c S1 S2, k = k0 + 2 ∧ t = t0 + 1 ∧ Un m a S S1 ∧ Bi R d (a ^^^ m) c S1 S2 ∧ Live R m T k0 t0 S2) ∨
    (∃ k0 t0 a a' d S1 S2 S3, k = k0 + 3 ∧ t = t0 + 2 ∧ Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧
      Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ Live R m T k0 t0 S3) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro t S hS hc
  obtain ⟨hl, hm⟩ := hS
  cases hl with
  | stop => simp at hc
  | @bi k t d a b U hab hal hl => exact Or.inl ⟨k, d, a, b, _, rfl, ⟨hab, U, rfl, rfl, hal⟩, hl⟩
  | @un k t a U hl =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf := hu.fresh hl hm
    have hn : a ^^^ m ∉ insert a U := fun h => hf (sub_C _ _ (by simpa using h))
    have hmin := hu.min hl hm
    have hxx : ∀ c : ℕ, c ^^^ m ^^^ m = c := fun c => by simp
    have hc' : 2 ≤ (insert (a ^^^ m) U).card := by
      have h1 := Finset.card_insert_le a U
      rw [Finset.card_insert_of_notMem (fun h => hn (by simp [h]))]; omega
    generalize hS1 : insert (a ^^^ m) U = S1 at *
    have hnS1 : a ^^^ m ∈ S1 := by rw [← hS1]; simp
    have hst := phi_start hu hn
    have dbl : ∀ {c k2 t2 S2}, Un m c S1 S2 → Live R m T k2 t2 S2 → k = k2 + 1 → c ≠ a ^^^ m ∧ c ^^^ m ≠ a ^^^ m := by
      intro c k2 t2 S2 h2 hl2 hk
      constructor
      · rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        apply hm (k2 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (hl2.sol.mono le_rfl fun x hx => ?_)
        have h3 := hsub hx
        have h4 : x ∈ insert a (insert (a ^^^ m) U) := by rw [hS1]; exact h3
        simp at h4
        rcases h4 with rfl | rfl | h4
        · exact Or.inr (sub_C _ _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr (sub_C _ _ (by simp [h4]))
      · intro e
        exact h2.fresh hl2 (by rw [← hk]; exact hmin.2) (sub_C _ _ (by rw [e]; simpa using hnS1))
    rcases ih k (by omega) t S1 hmin hc' with
      ⟨k0, d, x, y, S2, rfl, hb, hl2⟩ | ⟨k0, t0, c, d, y, S2, S3, rfl, rfl, h1, hb, hl2⟩ |
      ⟨k0, t0, c, c', d, S2, S3, S4, rfl, rfl, h1, hne, h2, hb, hl2⟩
    · by_cases hx : x = a ^^^ m
      · subst hx; exact Or.inr (Or.inl ⟨k0, t, a, d, y, S1, S2, rfl, rfl, hu, hb, hl2⟩)
      by_cases hy : y = a ^^^ m
      · subst hy; exact Or.inr (Or.inl ⟨k0, t, a, d, x, S1, S2, rfl, rfl, hu, hb.symm, hl2⟩)
      have hg : op d x y ≠ a ^^^ m := fun e => hb.fresh hl2 hmin.2 (sub_C _ _ (by rw [e]; simpa using hnS1))
      refine Or.inl ⟨k0 + 1, d, x, y, phi a (a ^^^ m) S2, rfl, ?_, ?_⟩
      · rw [← hst]; exact phi_bi hb hx hy hg
      · exact (phi_back (bi_keep hb hnS1 hx hy)).live hl2
    · have hb1 := hb.live hl2
      obtain ⟨n1, n2⟩ := dbl h1 hb1 rfl
      have hm2 := h1.min hb1 hmin.2
      by_cases hy : y = a ^^^ m
      · subst hy
        exact Or.inr (Or.inr ⟨k0, t0, a, c, d, S1, S2, S3, rfl, rfl, hu, n1, h1, hb.symm, hl2⟩)
      have hk2 := un_keep h1 hnS1 n1
      have hg : op d (c ^^^ m) y ≠ a ^^^ m := fun e => hb.fresh hl2 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      refine Or.inr (Or.inl ⟨k0 + 1, t0 + 1, c, d, y, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, rfl, rfl, ?_, phi_bi hb n2 hy hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk2 n2 hy)).live hl2
    · have hb1 := hb.live hl2
      have hb2 := h2.live hb1
      obtain ⟨n1, n2⟩ := dbl h1 hb2 rfl
      have hm2 := h1.min hb2 hmin.2
      have hk2 := un_keep h1 hnS1 n1
      have hm3 := h2.min hb1 hm2.2
      have n3 : c' ≠ a ^^^ m := by
        rintro rfl
        have hsub := h2.sub.2
        rw [hxx] at hsub
        obtain ⟨hcS, hsub1⟩ := h1.sub
        have hcS' : c ∈ insert a U := by
          have : c ∈ insert (a ^^^ m) U := by rw [hS1]; exact hcS
          simp at this ⊢; exact Or.inr (this.resolve_left n1)
        apply hm (k0 + 1 + 1 + 1) (by omega)
        refine .un (a := a) (sub_C _ _ (by simp)) (.un (a := c) (Or.inr (sub_C _ _ (by simpa using hcS'))) (hb1.sol.mono le_rfl fun x hx => ?_))
        have h3 : x = a ∨ x = c ^^^ m ∨ x ∈ S1 := by
          have := hsub hx; simp at this
          rcases this with h | h
          · exact Or.inl h
          · have := hsub1 h; simp at this; exact Or.inr this
        rcases h3 with rfl | rfl | h3
        · exact Or.inr (Or.inr (sub_C _ _ (by simp)))
        · exact Or.inl rfl
        · rw [← hS1] at h3; simp at h3
          rcases h3 with rfl | h3
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (sub_C _ _ (by simp [h3])))
      have n4 : c' ^^^ m ≠ a ^^^ m := fun e => h2.fresh hb1 hm2.2 (sub_C _ _ (by rw [e]; simpa using hk2))
      have hk3 := un_keep h2 hk2 n3
      have hg : op d (c ^^^ m) (c' ^^^ m) ≠ a ^^^ m := fun e => hb.fresh hl2 hm3.2 (sub_C _ _ (by rw [e]; simpa using hk3))
      refine Or.inr (Or.inr ⟨k0 + 1, t0 + 1, c, c', d, phi a (a ^^^ m) S2, phi a (a ^^^ m) S3, phi a (a ^^^ m) S4, rfl, rfl, ?_, hne,
        phi_un h2 n3 n4, phi_bi hb n2 n4 hg, ?_⟩)
      · rw [← hst]; exact phi_un h1 n1 n2
      · exact (phi_back (bi_keep hb hk3 n2 n4)).live hl2
lemma and_op (d : Bool) (a b n : ℕ) : op d a b &&& n = op d (a &&& n) (b &&& n) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp [op_bit] <;> grind
lemma and_neg {m n : ℕ} (hn : n &&& m = n) (a : ℕ) : (a ^^^ m) &&& n = (a &&& n) ^^^ n := by
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) hn
  simp at this ⊢
  grind
lemma Im_mem {n x : ℕ} {S : Finset ℕ} (h : x ∈ S) : x &&& n ∈ C n (Im n S) := Or.inl ⟨x, by simpa using h, rfl⟩
lemma Cst_mem {n x : ℕ} {S : Set ℕ} (h : Cst n x) : x &&& n ∈ C n S := by
  rcases h with h | h <;> simp [C, h]
lemma Cst_neg {m n a : ℕ} (hn : n &&& m = n) : Cst n (a ^^^ m) ↔ Cst n a := by
  unfold Cst; rw [and_neg hn]
  constructor
  · rintro (h | h)
    · right; have := congrArg (· ^^^ n) h; simpa using this
    · left; have := congrArg (· ^^^ n) h; simpa using this
  · rintro (h | h) <;> simp [h]
lemma op_cst {n a b : ℕ} (d : Bool) (ha : Cst n a) :
    op d a b &&& n = 0 ∨ op d a b &&& n = n ∨ op d a b &&& n = b &&& n := by
  rw [and_op]
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [op]
  · right; right; simp [op]
  · right; right; apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · right; left; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_cst2 {n a b : ℕ} (d : Bool) (ha : Cst n a) (hb : Cst n b) : Cst n (op d a b) := by
  rcases op_cst (b := b) d ha with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · unfold Cst at hb ⊢; rw [h]; exact hb
lemma op_cst_mem {n a b : ℕ} {S : Finset ℕ} (d : Bool) (h : Cst n a ∨ Cst n b) (ha : a ∈ S) (hb : b ∈ S) :
    op d a b &&& n ∈ C n (Im n S) := by
  rcases h with h | h
  · rcases op_cst (b := b) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem hb
  · rw [op_comm]
    rcases op_cst (b := a) d h with e | e | e <;> rw [e]
    · simp [C]
    · simp [C]
    · exact Im_mem ha
lemma C_Im_sub {n g : ℕ} {S S' : Finset ℕ} {Q : Set ℕ} (h : S' ⊆ insert g S) (hg : g &&& n ∈ Q)
    (hQ : C n (Im n S) ⊆ Q) : C n (Im n S') ⊆ Q := by
  rintro x (⟨y, hy, rfl⟩ | hx)
  · have := h hy; simp at this
    rcases this with rfl | h'
    · exact hg
    · exact hQ (Im_mem h')
  · exact hQ (Or.inr hx)
section proj
variable {m T n : ℕ} (hn : n &&& m = n)
include hn
lemma Un.im {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hsub⟩ := h.sub
  refine .un (Im_mem ha) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_neg hn]; exact Or.inl rfl
omit hn in
lemma Bi.im {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) (q + 1) (C n (Im n S)) := by
  obtain ⟨ha, hb, hsub⟩ := h.sub
  refine .bi (d := d) (Im_mem ha) (Im_mem hb) (al0 _ _ _) (hs.mono le_rfl (C_Im_sub hsub ?_ (Set.subset_insert _ _)))
  rw [and_op]; exact Or.inl rfl
lemma Un.kill {a q : ℕ} {S S' : Finset ℕ} (h : Un m a S S') (hc : Cst n a) (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) :
    Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2 (Cst_mem ((Cst_neg hn).2 hc)) subset_rfl)
omit hn in
lemma Bi.kill {a b q : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hc : Cst n a ∨ Cst n b)
    (hs : Sol Z0 n (T &&& n) q (C n (Im n S'))) : Sol Z0 n (T &&& n) q (C n (Im n S)) :=
  hs.mono le_rfl (C_Im_sub h.sub.2.2 (op_cst_mem d hc h.sub.1 h.sub.2.1) subset_rfl)
lemma Min.const (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n) {k t : ℕ} {S : Finset ℕ} (h : Min R m T k t S) :
    ∃ q, q + (S.filter (Cst n)).card ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S)) := by
  obtain ⟨hl, hm⟩ := h
  induction hl with
  | stop =>
    refine ⟨0, ?_, .done (Im_mem (by simp))⟩
    rw [Finset.filter_eq_empty_iff.2]; · simp
    intro x hx; simp at hx; subst hx
    rintro (h | h); exacts [hT0 h, hT1 h]
  | @un k t a U hl ih =>
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have h1 : (U.filter (Cst n)).card ≤ ((insert (a ^^^ m) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    by_cases hc : Cst n a
    · refine ⟨q, ?_, hu.kill hn hc hs⟩
      rw [Finset.filter_insert, ite_eq_left hc]
      have := Finset.card_insert_le a (U.filter (Cst n)); omega
    · refine ⟨q + 1, ?_, hu.im hn hs⟩
      rw [Finset.filter_insert, ite_eq_right hc]; omega
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    obtain ⟨q, hq, hs⟩ := ih (hu.min hl hm).2
    have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have h1 : (U.filter (Cst n)).card ≤ ((insert (op d a b) U).filter (Cst n)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    have ca := Finset.card_insert_le a (U.filter (Cst n))
    have cb := Finset.card_insert_le b (U.filter (Cst n))
    by_cases hca : Cst n a
    · refine ⟨q, ?_, hu.kill (Or.inl hca) hs⟩
      rw [Finset.filter_insert, ite_eq_left hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · rw [ite_eq_left hcb]
        rw [Finset.filter_insert, ite_eq_left (op_cst2 d hca hcb), Finset.card_insert_of_notMem (by simp [hf])] at hq
        have := Finset.card_insert_le a (insert b (U.filter (Cst n))); omega
      · rw [ite_eq_right hcb]; omega
    · rw [Finset.filter_insert, ite_eq_right hca, Finset.filter_insert]
      by_cases hcb : Cst n b
      · refine ⟨q, ?_, hu.kill (Or.inr hcb) hs⟩
        rw [ite_eq_left hcb]; omega
      · refine ⟨q + 1, ?_, hu.im hs⟩
        rw [ite_eq_right hcb]; omega
end proj
lemma Min.proper {m T k t : ℕ} (hT : T &&& m = T) (hT0 : T ≠ 0) (hT1 : T ≠ m) {S : Finset ℕ} (hS : ∀ x ∈ S, x &&& m = x)
    (h : Min R m T k t S) : 0 ∉ S ∧ m ∉ S := by
  obtain ⟨q, hq, hs⟩ := h.const (n := m) (by simp) (by rwa [hT]) (by rwa [hT])
  have hi : Im m S = (S : Set ℕ) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; have := hS y hy; simp only; rw [this]; exact hy
    · intro hx; exact ⟨x, hx, hS x hx⟩
  rw [hi, hT] at hs
  have key : ∀ x ∈ S, ¬ Cst m x := by
    intro x hx hc
    have : 0 < (S.filter (Cst m)).card := Finset.card_pos.2 ⟨x, by simp [hx, hc]⟩
    exact h.2 q (by omega) hs
  exact ⟨fun h0 => key 0 h0 (Or.inl (by simp)), fun h1 => key m h1 (Or.inr (by simp))⟩
section cov
variable {N m T i : ℕ} (m1 : m.testBit i = true) (m2 : m.testBit (N + i) = true)
  (t1 : T.testBit i = true) (t2 : T.testBit (N + i) = false)
include t1 t2 m1 m2
lemma Live.cov {k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : ∃ w ∈ S, sepb N (pos' t) w i = true := by
  induction h with
  | stop => exact ⟨T, by simp, by simp [sepb, pos', t1, t2]⟩
  | @un k t a U _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    have weak : sepb N true w i = true := by
      revert hs; cases pos' t <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      revert weak; simp [sepb, pos', m1, m2]
    · exact ⟨w, by simp [hw], by simpa [pos'] using weak⟩
  | @bi k t d a b U _ _ _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    simp at hw
    rcases hw with rfl | hw
    · by_cases ha : sepb N (pos' t) a i = true
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        revert hs ha
        unfold sepb; simp only [op_bit]
        cases pos' t <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact ⟨w, by simp [hw], hs⟩
end cov
lemma sepb_weak {N w i : ℕ} (e : Bool) (h : sepb N e w i = true) : sepb N true w i = true := by
  revert h; cases e <;> simp [sepb] <;> cases w.testBit i <;> cases w.testBit (N + i) <;> simp
section rect
variable {N m T : ℕ}
lemma bi_uq {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (hi : Lg N m T i)
    (hc : c ∈ insert a (insert b U)) (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl
      rcases hcc with rfl | rfl; exacts [ha hx, hb hx]
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma un_uq {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (ha : a ∉ U)
    (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
  by_cases hcc : c = a
  · rw [ite_eq_left hcc]; subst hcc
    refine ⟨by rw [hn]; exact h.1, fun x hx hne => ?_⟩
    simp at hx
    exact h.2 x (by simp [hx.resolve_left hne]) (fun e => ha (e ▸ hx.resolve_left hne))
  · rw [ite_eq_right hcc]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hcc)
    · exact h.2 x (by simp [hx]) hne
lemma phi_mem {x y g c : ℕ} {U : Finset ℕ} (hc : c ∈ insert x (insert y U)) :
    (if c = x ∨ c = y then g else c) ∈ insert g U := by
  split_ifs with h
  · simp
  · simp only [Finset.mem_insert] at hc ⊢; grind
lemma phi_ne {x y g a b : ℕ} {U : Finset ℕ} (hg : g ∉ U) (ha : a ∈ insert x (insert y U)) (hb : b ∈ insert x (insert y U))
    (hab : a ≠ b) (h : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y))) :
    (if a = x ∨ a = y then g else a) ≠ (if b = x ∨ b = y then g else b) := by
  simp only [Finset.mem_insert] at ha hb
  split_ifs with p q q
  · exact absurd ⟨p, q⟩ h
  · rintro rfl; grind
  · rintro rfl; grind
  · exact hab
lemma bi_tight {a b k t : ℕ} {d : Bool} {U : Finset ℕ} (hab : a ≠ b) (hal : Al R d a b) (hl : Live R m T k t (insert (op d a b) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a (insert b U) : Finset ℕ) : Set ℕ)))
    (hc : (insert a (insert b U)).card + t = k + 2) :
    a ∉ U ∧ b ∉ U ∧ op d a b ∉ U ∧ (insert (op d a b) U).card + t = k + 1 ∧ Min R m T k t (insert (op d a b) U) := by
  have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
  have hf : op d a b ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a (insert b U)
  have h2 := Finset.card_insert_le b U
  have ha : a ∉ insert b U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  have hb : b ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc h1; omega
  exact ⟨fun h => ha (by simp [h]), hb, hf, by omega, hmin⟩
lemma un_tight {a k t : ℕ} {U : Finset ℕ} (hl : Live R m T k t (insert (a ^^^ m) U))
    (hm : ∀ q < k + 1, ¬ Sol Z0 m T q (C m ((insert a U : Finset ℕ) : Set ℕ)))
    (hc : (insert a U).card + (t + 1) = k + 2) :
    a ∉ U ∧ a ^^^ m ∉ U ∧ (insert (a ^^^ m) U).card + t = k + 1 ∧ Min R m T k t (insert (a ^^^ m) U) := by
  have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
  have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
  have hmin := hu.min hl hm
  have hs := hmin.size.1
  rw [Finset.card_insert_of_notMem hf] at hs ⊢
  have h1 := Finset.card_insert_le a U
  have ha : a ∉ U := fun h => by rw [Finset.insert_eq_of_mem h] at hc; omega
  exact ⟨ha, hf, by omega, hmin⟩
lemma rect0 {k : ℕ} {S : Finset ℕ} (hl : Live R m T k 0 S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N false S a i1 → Uq N false S b i2 → Uq N false S a j1 → Uq N false S b j2 → False := by
  generalize ht : 0 = t at hl
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | un => omega
  | @bi k t d x y U hxy hal hl ih =>
    subst ht
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by simpa using hc)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N false (insert x (insert y U)) c i →
        Uq N false (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inr (by simp [pos'])) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4
      have e1 := r1 b hb; have e2 := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have s1 := v1.1; have s3 := v3.1; have s2 := u2.1; have s4 := u4.1
      revert e1 e2 n1 n3 s1 s3 s2 s4
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 (by simpa using hc') rfl ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
lemma polar {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i j : ℕ} (h1 : Lg N m T i) (h2 : Lg N m T j) :
    ∀ {a : ℕ}, a ∈ S → Uq N true S a i → Uq N true S a j → a.testBit i = a.testBit j := by
  induction hl with
  | stop => intro a ha _ _; simp at ha; subst ha; rw [h1.2.2.1, h2.2.2.1]
  | @un k t x U hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    have := ih hmin.2 hc' (a := if a = x then x ^^^ m else a) (by split_ifs with h <;> simp at ha ⊢; grind)
      (un_uq h1 hx ha u1) (un_uq h2 hx ha u2)
    split_ifs at this with h
    · subst h; simpa [h1.1, h2.1] using this
    · exact this
  | @bi k t d x y U hxy hal hl ih =>
    intro a ha u1 u2
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have v1 := bi_uq (Or.inl rfl) hl hx hy h1 ha u1
    have v2 := bi_uq (Or.inl rfl) hl hx hy h2 ha u2
    have := ih hmin.2 hc' (phi_mem ha) v1 v2
    split_ifs at this v1 v2 with h
    · obtain ⟨b, hb, hab, hop⟩ : ∃ b ∈ insert x (insert y U), b ≠ a ∧ op d x y = op d a b := by
        rcases h with rfl | rfl
        · exact ⟨y, by simp, Ne.symm hxy, rfl⟩
        · exact ⟨x, by simp, hxy, op_comm _ _ _⟩
      rw [hop] at this v1 v2
      have n1 := u1.2 b hb hab; have n2 := u2.2 b hb hab
      have s1 := v1.1; have s2 := v2.1; have p1 := u1.1; have p2 := u2.1
      revert this n1 n2 s1 s2 p1 p2
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · exact this
lemma rect1 {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (hc : S.card + t = k + 1) {i1 i2 j1 j2 : ℕ} (h1 : Lg N m T i1) (h2 : Lg N m T i2) (h3 : Lg N m T j1) (h4 : Lg N m T j2) :
    ∀ {a b : ℕ}, a ∈ S → b ∈ S → a ≠ b →
    (∀ w ∈ S, w.testBit i1 = w.testBit i2) → (∀ w ∈ S, w.testBit (N + j1) = w.testBit (N + j2)) →
    Uq N true S a i1 → Uq N true S b i2 → Uq N true S a j1 → Uq N true S b j2 → False := by
  induction hl with
  | stop => intro a b ha hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t x U hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hg, hc', hmin⟩ := un_tight hl hm (by omega)
    refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (un_uq h1 hx ha u1) (un_uq h2 hx hb u2) (un_uq h3 hx ha u3) (un_uq h4 hx hb u4)
    · split_ifs with h <;> simp at ha ⊢; grind
    · split_ifs with h <;> simp at hb ⊢; grind
    · split_ifs with p q q
      · exact absurd (p.trans q.symm) hab
      · intro e; simp at hb; rw [← e] at hb; rcases hb with h | h
        · exact q (by rw [← e, h])
        · exact hg h
      · intro e; simp at ha; rw [e] at ha; rcases ha with h | h
        · exact p (by rw [e, h])
        · exact hg h
      · exact hab
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r1 x (by simp), h1.1, h2.1]
      · exact r1 w (by simp [hw])
    · intro w hw; simp at hw
      rcases hw with rfl | hw
      · simp [r2 x (by simp), h3.2.1, h4.2.1]
      · exact r2 w (by simp [hw])
  | @bi k t d x y U hxy hal hl ih =>
    intro a b ha hb hab r1 r2 u1 u2 u3 u4
    obtain ⟨hx, hy, hg, hc', hmin⟩ := bi_tight hxy hal hl hm (by omega)
    have tr : ∀ {c i}, Lg N m T i → c ∈ insert x (insert y U) → Uq N true (insert x (insert y U)) c i →
        Uq N true (insert (op d x y) U) (if c = x ∨ c = y then op d x y else c) i :=
      fun hi hc h => bi_uq (Or.inl rfl) hl hx hy hi hc h
    by_cases hab' : (a = x ∨ a = y) ∧ (b = x ∨ b = y)
    · have v1 := tr h1 ha u1; have v2 := tr h2 hb u2; have v3 := tr h3 ha u3; have v4 := tr h4 hb u4
      rw [ite_eq_left hab'.1] at v1 v3; rw [ite_eq_left hab'.2] at v2 v4
      have hpol := polar hl hmin.2 hc' h1 h3 (by simp) v1 v3
      have hop : op d x y = op d a b := by
        rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
        · exact absurd rfl hab
        · rfl
        · exact op_comm _ _ _
        · exact absurd rfl hab
      rw [hop] at v1 v2 v3 v4 hpol
      have e1 := r1 a ha; have e2 := r2 a ha; have e1b := r1 b hb; have e2b := r2 b hb
      have n1 := u1.2 b hb (Ne.symm hab); have n3 := u3.2 b hb (Ne.symm hab)
      have n2 := u2.2 a ha hab; have n4 := u4.2 a ha hab
      have s1 := v1.1; have s3 := v3.1; have s2 := v2.1; have s4 := v4.1
      have p1 := u1.1; have p2 := u2.1; have p3 := u3.1; have p4 := u4.1
      revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 p1 p2 p3 p4 hpol
      unfold sepb; simp only [op_bit]
      cases d <;> simp <;> grind
    · refine ih hmin.2 hc' ?_ ?_ ?_ ?_ ?_ (tr h1 ha u1) (tr h2 hb u2) (tr h3 ha u3) (tr h4 hb u4)
      · exact phi_mem ha
      · exact phi_mem hb
      · exact phi_ne hg ha hb hab hab'
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r1 x (by simp), r1 y (by simp)]
        · exact r1 w (by simp [hw])
      · intro w hw; simp at hw
        rcases hw with rfl | hw
        · simp only [op_bit, r2 x (by simp), r2 y (by simp)]
        · exact r2 w (by simp [hw])
end rect
section chrom
variable {N m T : ℕ}
lemma Ht.symm {e : Bool} {S : Finset ℕ} {a b : ℕ} (h : Ht N m T e S a b) : Ht N m T e S b a := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  exact ⟨i2, i1, j2, j1, l2, l1, l4, l3, fun w hw => (r1 w hw).symm, fun w hw => (r2 w hw).symm, u2, u1, u4, u3, p2, p1⟩
lemma bi_uq2 {a b k t c i : ℕ} {d e : Bool} {U : Finset ℕ} (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hi : Lg N m T i) (hc : c ∈ insert a (insert b U)) (h1 : c = a → a ∉ U) (h2 : c = b → b ∉ U)
    (h : Uq N e (insert a (insert b U)) c i) :
    Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i := by
  obtain ⟨w, hw, hs⟩ := hl.cov hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  have hs : sepb N e w i = true := by
    rcases he with rfl | rfl
    · exact sepb_weak _ hs
    · exact hs
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc]
    have hcU : c ∉ U := by
      rcases hcc with rfl | rfl; exacts [h1 rfl, h2 rfl]
    have hU : ∀ x ∈ U, sepb N e x i = false := by
      intro x hx
      refine h.2 x (by simp [hx]) ?_
      rintro rfl; exact hcU hx
    simp at hw
    rcases hw with rfl | hw
    · refine ⟨hs, fun x hx hne => ?_⟩
      simp at hx; exact hU x (hx.resolve_left hne)
    · rw [hU w hw] at hs; simp at hs
  · rw [ite_eq_right hcc]
    push Not at hcc
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · have h1 := h.2 a (by simp) (Ne.symm hcc.1)
      have h2 := h.2 b (by simp) (Ne.symm hcc.2)
      revert h1 h2; unfold sepb; simp only [op_bit]
      cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
          cases b.testBit (N + i) <;> simp
    · exact h.2 x (by simp [hx]) hne
lemma pol_op {a b i : ℕ} {d e : Bool} (ha : sepb N e a i = true) (hb : sepb N e b i = false) (ho : sepb N e (op d a b) i = true) :
    (op d a b).testBit i = a.testBit i := by
  revert ha hb ho; unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> cases a.testBit i <;> cases a.testBit (N + i) <;> cases b.testBit i <;>
    cases b.testBit (N + i) <;> simp
lemma pol_phi {a b c i : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (h : Uq N e (insert a (insert b U)) c i)
    (hu : Uq N e (insert (op d a b) U) (if c = a ∨ c = b then op d a b else c) i) :
    (if c = a ∨ c = b then op d a b else c).testBit i = c.testBit i := by
  by_cases hcc : c = a ∨ c = b
  · rw [ite_eq_left hcc] at hu ⊢
    rcases hcc with rfl | rfl
    · exact pol_op h.1 (h.2 b (by simp) (Ne.symm hab)) hu.1
    · rw [op_comm] at hu ⊢
      exact pol_op h.1 (h.2 a (by simp) hab) hu.1
  · rw [ite_eq_right hcc]
lemma ht_bi {a b k t c1 c2 : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (hc1 : c1 ∈ insert a (insert b U)) (hc2 : c2 ∈ insert a (insert b U))
    (h1 : c1 = a → a ∉ U) (h1' : c1 = b → b ∉ U) (h2 : c2 = a → a ∉ U) (h2' : c2 = b → b ∉ U)
    (h : Ht N m T e (insert a (insert b U)) c1 c2) :
    Ht N m T e (insert (op d a b) U) (if c1 = a ∨ c1 = b then op d a b else c1) (if c2 = a ∨ c2 = b then op d a b else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := bi_uq2 he hl l1 hc1 h1 h1' u1
  have v2 := bi_uq2 he hl l2 hc2 h2 h2' u2
  have v3 := bi_uq2 he hl l3 hc1 h1 h1' u3
  have v4 := bi_uq2 he hl l4 hc2 h2 h2' u4
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, v1, v2, v3, v4, ?_, ?_⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r1 a (by simp), r1 b (by simp)]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp only [op_bit, r2 a (by simp), r2 b (by simp)]
    · exact r2 w (by simp [hw])
  · rw [pol_phi hab u1 v1, pol_phi hab u3 v3, p1]
  · rw [pol_phi hab u2 v2, pol_phi hab u4 v4, p2]
lemma ht_merge {a b k t : ℕ} {d e : Bool} {U : Finset ℕ} (hab : a ≠ b) (he : e = true ∨ e = pos' t) (hl : Live R m T k t (insert (op d a b) U))
    (ha : a ∉ U) (hb : b ∉ U) (h : Ht N m T e (insert a (insert b U)) a b) : False := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have v1 := (bi_uq2 he hl l1 (by simp) (fun _ => ha) (fun _ => hb) u1).1
  have v2 := (bi_uq2 he hl l2 (by simp) (fun _ => ha) (fun _ => hb) u2).1
  have v3 := (bi_uq2 he hl l3 (by simp) (fun _ => ha) (fun _ => hb) u3).1
  have v4 := (bi_uq2 he hl l4 (by simp) (fun _ => ha) (fun _ => hb) u4).1
  simp only [true_or, or_true, if_true] at v1 v2 v3 v4
  have e1 := r1 a (by simp); have e2 := r2 a (by simp); have e1b := r1 b (by simp); have e2b := r2 b (by simp)
  have n1 := u1.2 b (by simp) (Ne.symm hab); have n3 := u3.2 b (by simp) (Ne.symm hab)
  have n2 := u2.2 a (by simp) hab; have n4 := u4.2 a (by simp) hab
  have s1 := u1.1; have s2 := u2.1; have s3 := u3.1; have s4 := u4.1
  revert e1 e2 e1b e2b n1 n2 n3 n4 s1 s2 s3 s4 v1 v2 v3 v4 p1 p2
  unfold sepb; simp only [op_bit]
  cases e <;> cases d <;> simp <;> grind
lemma un_uq2 {a c i : ℕ} {U : Finset ℕ} (hi : Lg N m T i) (h1 : c = a → a ∉ U) (hc : c ∈ insert a U) (h : Uq N true (insert a U) c i) :
    Uq N true (insert (a ^^^ m) U) (if c = a then a ^^^ m else c) i := by
  by_cases hca : c = a
  · exact un_uq hi (h1 hca) hc h
  · rw [ite_eq_right hca]
    have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
    refine ⟨h.1, fun x hx hne => ?_⟩
    simp at hx
    rcases hx with rfl | hx
    · rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
    · exact h.2 x (by simp [hx]) hne
lemma ht_un {a c1 c2 : ℕ} {U : Finset ℕ} (hc1 : c1 ∈ insert a U) (hc2 : c2 ∈ insert a U) (h1 : c1 = a → a ∉ U) (h2 : c2 = a → a ∉ U)
    (h : Ht N m T true (insert a U) c1 c2) :
    Ht N m T true (insert (a ^^^ m) U) (if c1 = a then a ^^^ m else c1) (if c2 = a then a ^^^ m else c2) := by
  obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := h
  have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
      (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
    intro c i j m1 m2 p
    split_ifs with h
    · subst h; simp [m1, m2, p]
    · exact p
  refine ⟨i1, i2, j1, j2, l1, l2, l3, l4, ?_, ?_, un_uq2 l1 h1 hc1 u1, un_uq2 l2 h2 hc2 u2, un_uq2 l3 h1 hc1 u3, un_uq2 l4 h2 hc2 u4,
    pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r1 a (by simp), l1.1, l2.1]
    · exact r1 w (by simp [hw])
  · intro w hw; simp at hw
    rcases hw with rfl | hw
    · simp [r2 a (by simp), l3.2.1, l4.2.1]
    · exact r2 w (by simp [hw])
lemma chrom {e : Bool} {k t : ℕ} {S : Finset ℕ} (hl : Live R m T k t S) (hm : ∀ q < k, ¬ Sol Z0 m T q (C m (S : Set ℕ)))
    (he : e = true ∨ t = 0) :
    ∃ (x : ℕ) (f : ℕ → ℕ), S.card + t + x = k + 1 ∧ (∀ a ∈ S, f a ≤ x) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Ht N m T e S a b → f a ≠ f b := by
  induction hl with
  | stop =>
    refine ⟨0, fun _ => 0, by simp, by simp, ?_⟩
    intro a ha b hb hab; simp at ha hb; exact absurd (ha.trans hb.symm) hab
  | @un k t a U hl ih =>
    have he1 : e = true := he.resolve_right (by omega)
    subst he1
    have hu : Un m a (insert a U) (insert (a ^^^ m) U) := ⟨U, rfl, rfl⟩
    have hf : a ^^^ m ∉ U := fun h => hu.fresh hl hm (sub_C _ _ (by simp [h]))
    have hmin := hu.min hl hm
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 (Or.inl rfl)
    rw [Finset.card_insert_of_notMem hf] at hx
    have sm : ∀ {i1 i2 : ℕ}, m.testBit i1 = true → m.testBit i2 = true → (∀ w ∈ insert a U, w.testBit i1 = w.testBit i2) →
        ∀ w ∈ insert (a ^^^ m) U, w.testBit i1 = w.testBit i2 := by
      intro i1 i2 m1 m2 r w hw
      simp at hw
      rcases hw with rfl | hw
      · simp [r a (by simp), m1, m2]
      · exact r w (by simp [hw])
    by_cases ha : a ∈ U
    · have eS : insert a U = U := Finset.insert_eq_of_mem ha
      refine ⟨x + 1, fun c => if c = a then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
      · intro c hcS
        rw [eS] at hcS
        by_cases hca : c = a
        · simp [hca]
        · simp only [hca, if_false]
          have := hfx c (by simp [hcS]); omega
      · intro c1 h1 c2 h2 h12 hh
        rw [eS] at h1 h2
        by_cases q1 : c1 = a
        · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
          have := hfx c2 (by simp [h2])
          simp only [q1, q2, if_true, if_false]; omega
        · by_cases q2 : c2 = a
          · have := hfx c1 (by simp [h1])
            simp only [q1, q2, if_true, if_false]; omega
          · simp only [q1, q2, if_false]
            refine hc c1 (by simp [h1]) c2 (by simp [h2]) h12 ?_
            obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
            have tr : ∀ {c i : ℕ}, c ≠ a → Lg N m T i → Uq N true (insert a U) c i → Uq N true (insert (a ^^^ m) U) c i := by
              intro c i hca hi h
              refine ⟨h.1, fun y hy hne => ?_⟩
              simp at hy
              rcases hy with rfl | hy
              · have hn : sepb N true (a ^^^ m) i = sepb N true a i := by simp [sepb, hi.1, hi.2.1]
                rw [hn]; exact h.2 a (by simp) (Ne.symm hca)
              · exact h.2 y (by simp [hy]) hne
            exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, tr q1 l1 u1, tr q2 l2 u2, tr q1 l3 u3, tr q2 l4 u4, p1, p2⟩
    · rw [Finset.card_insert_of_notMem ha]
      have mem : ∀ {c : ℕ}, c ∈ insert a U → (if c = a then a ^^^ m else c) ∈ insert (a ^^^ m) U := by
        intro c hcS; split_ifs with h <;> simp at hcS ⊢; grind
      refine ⟨x, fun c => f (if c = a then a ^^^ m else c), by omega, fun c hcS => hfx _ (mem hcS), ?_⟩
      intro c1 h1 c2 h2 h12 hh
      refine hc _ (mem h1) _ (mem h2) ?_ ?_
      · split_ifs with p q q
        · exact absurd (p.trans q.symm) h12
        · intro e; simp at h2; rw [← e] at h2; rcases h2 with h | h
          · exact q (by rw [← e, h])
          · exact hf h
        · intro e; simp at h1; rw [e] at h1; rcases h1 with h | h
          · exact p (by rw [e, h])
          · exact hf h
        · exact h12
      · obtain ⟨i1, i2, j1, j2, l1, l2, l3, l4, r1, r2, u1, u2, u3, u4, p1, p2⟩ := hh
        have pp : ∀ {c i j : ℕ}, m.testBit i = true → m.testBit j = true → c.testBit i = c.testBit j →
            (if c = a then a ^^^ m else c).testBit i = (if c = a then a ^^^ m else c).testBit j := by
          intro c i j m1 m2 p
          split_ifs with h
          · subst h; simp [m1, m2, p]
          · exact p
        exact ⟨i1, i2, j1, j2, l1, l2, l3, l4, sm l1.1 l2.1 r1, sm l3.2.1 l4.2.1 r2, un_uq l1 ha h1 u1, un_uq l2 ha h2 u2, un_uq l3 ha h1 u3, un_uq l4 ha h2 u4,
          pp l1.1 l3.1 p1, pp l2.1 l4.1 p2⟩
  | @bi k t d a b U hab hal hl ih =>
    have hu : Bi R d a b (insert a (insert b U)) (insert (op d a b) U) := ⟨hab, U, rfl, rfl, hal⟩
    have hfS : op d a b ∉ insert a (insert b U) := fun h => hu.fresh hl hm (sub_C _ _ (by simpa using h))
    have hf : op d a b ∉ U := fun h => hfS (by simp [h])
    have hmin := hu.min hl hm
    have he2 : e = true ∨ e = pos' t := by
      rcases he with h | h
      · exact Or.inl h
      · subst h; cases e <;> simp [pos']
    obtain ⟨x, f, hx, hfx, hc⟩ := ih hmin.2 he
    rw [Finset.card_insert_of_notMem hf] at hx
    have mem : ∀ {c : ℕ}, c ∈ insert a (insert b U) → (if c = a ∨ c = b then op d a b else c) ∈ insert (op d a b) U := fun h => phi_mem h
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hb, Finset.insert_eq_of_mem ha]
        refine ⟨x + 2, fun c => if c = a then x + 2 else if c = b then x + 1 else f c, by rw [eS]; omega, ?_, ?_⟩
        · intro c hcS
          rw [eS] at hcS
          have := hfx c (by simp [hcS])
          dsimp only; split_ifs <;> omega
        · intro c1 h1 c2 h2 h12 hh
          have k1 := h1; have k2 := h2
          rw [eS] at h1 h2
          have f1 := hfx c1 (by simp [h1]); have f2 := hfx c2 (by simp [h2])
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false]; split_ifs <;> omega
            · by_cases q3 : c1 = b
              · have q4 : c2 ≠ b := fun e => h12 (q3.trans e.symm)
                simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
              · by_cases q4 : c2 = b
                · simp only [q1, q2, q3, q4, if_true, if_false]; rw [if_neg (Ne.symm hab)]; omega
                · simp only [q1, q2, q3, q4, if_false]
                  have := ht_bi hab he2 hl k1 k2 (fun e => absurd e q1) (fun e => absurd e q3) (fun e => absurd e q2) (fun e => absurd e q4) hh
                  simp only [q1, q2, q3, q4, or_self, if_false] at this
                  exact hc c1 (by simp [h1]) c2 (by simp [h2]) h12 this
      · have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [ha])
        refine ⟨x + 1, fun c => if c = a then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem hb]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = a
          · simp [hca]
          · simp only [hca, if_false, false_or] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = a
          · have q2 : c2 ≠ a := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, false_or] at f2 ⊢; omega
          · by_cases q2 : c2 = a
            · simp only [q1, q2, if_true, if_false, false_or] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun e => absurd e q1) (fun _ => hb) (fun e => absurd e q2) (fun _ => hb) hh
              simp only [q1, q2, if_false, false_or] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = b ∨ c1 ∈ U := by simp at h1; grind
              have h2' : c2 = b ∨ c2 ∈ U := by simp at h2; grind
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
    · by_cases hb : b ∈ U
      · have eS : insert a (insert b U) = insert a U := by rw [Finset.insert_eq_of_mem hb]
        refine ⟨x + 1, fun c => if c = b then x + 1 else f (if c = a ∨ c = b then op d a b else c), ?_, ?_, ?_⟩
        · rw [eS, Finset.card_insert_of_notMem ha]; omega
        · intro c hcS
          have := hfx _ (mem hcS)
          dsimp only; by_cases hca : c = b
          · simp [hca]
          · simp only [hca, if_false, or_false] at this ⊢; omega
        · intro c1 h1 c2 h2 h12 hh
          have f1 := hfx _ (mem h1); have f2 := hfx _ (mem h2)
          by_cases q1 : c1 = b
          · have q2 : c2 ≠ b := fun e => h12 (q1.trans e.symm)
            simp only [q1, q2, if_true, if_false, or_false] at f2 ⊢; omega
          · by_cases q2 : c2 = b
            · simp only [q1, q2, if_true, if_false, or_false] at f1 ⊢; omega
            · have := ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun e => absurd e q1) (fun _ => ha) (fun e => absurd e q2) hh
              simp only [q1, q2, if_false, or_false] at this f1 f2 ⊢
              refine hc _ (by simpa [q1] using mem h1) _ (by simpa [q2] using mem h2) ?_ this
              have h1' : c1 = a ∨ c1 ∈ U := by simp at h1; grind
              have h2' : c2 = a ∨ c2 ∈ U := by simp at h2; grind
              split_ifs with p q q
              · exact absurd (p.trans q.symm) h12
              · intro e; exact hf (e ▸ h2'.resolve_left q)
              · intro e; exact hf (e ▸ h1'.resolve_left p)
              · exact h12
      · refine ⟨x, fun c => f (if c = a ∨ c = b then op d a b else c), ?_, fun c hcS => hfx _ (mem hcS), ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hab, ha]), Finset.card_insert_of_notMem hb]; omega
        · intro c1 h1 c2 h2 h12 hh
          by_cases hab' : (c1 = a ∨ c1 = b) ∧ (c2 = a ∨ c2 = b)
          · exfalso
            have : Ht N m T e (insert a (insert b U)) a b := by
              rcases hab' with ⟨rfl | rfl, rfl | rfl⟩
              · exact absurd rfl h12
              · exact hh
              · exact hh.symm
              · exact absurd rfl h12
            exact ht_merge hab he2 hl ha hb this
          · exact hc _ (mem h1) _ (mem h2) (phi_ne hf h1 h2 h12 hab')
              (ht_bi hab he2 hl h1 h2 (fun _ => ha) (fun _ => hb) (fun _ => ha) (fun _ => hb) hh)
end chrom
lemma Acc.start {n T K b L : ℕ} {W : Set ℕ} {S : Finset ℕ} (h : ∀ q < L, ¬ Sol Z0 n (T &&& n) q (C n W)) (hS : Im n S ⊆ W)
    (hb : K ≤ b + L) : Acc n T K b (fun _ => 0) S := by
  intro U hU q hq hs
  simp only [Finset.sum_const_zero] at hq
  refine h q (by omega) (hs.mono le_rfl (C_mono (subset_trans ?_ hS)))
  exact Set.image_mono (by exact_mod_cast hU)
lemma Acc.const {m n T k k' t b : ℕ} {D : ℕ → ℕ} {S : Finset ℕ} (hn : n &&& m = n) (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n)
    (h : Acc n T k b D S) (hm : Min R m T k' t S) (hk : k' ≤ k) : (S.filter (Cst n)).card ≤ b := by
  obtain ⟨q, hq, hs⟩ := hm.const hn hT0 hT1
  by_contra hc
  exact h S subset_rfl q (by simp only [sdiff_self, Finset.bot_eq_empty, Finset.sum_empty]; omega) hs
lemma Acc.step {n T k b δ c' : ℕ} {D D' : ℕ → ℕ} {S S' : Finset ℕ} (h : Acc n T (k + 1) b D S)
    (H : ∀ U' ⊆ S', ∀ q, Sol Z0 n (T &&& n) q (C n (Im n U')) → ∃ U ⊆ S, ∃ r, Sol Z0 n (T &&& n) r (C n (Im n U)) ∧
      r + δ + ∑ w ∈ S' \ U', D' w ≤ q + 1 + ∑ w ∈ S \ U, D w)
    (he : ∃ q, q + c' ≤ k ∧ Sol Z0 n (T &&& n) q (C n (Im n S'))) : δ + c' ≤ b ∧ Acc n T k (b - δ) D' S' := by
  have hd : δ + c' ≤ b := by
    obtain ⟨q, hq, hs⟩ := he
    obtain ⟨U, hU, r, hr, hle⟩ := H S' subset_rfl q hs
    by_contra hc
    refine h U hU r ?_ hr
    simp only [sdiff_self, Finset.bot_eq_empty, Finset.sum_empty] at hle
    omega
  refine ⟨hd, fun U' hU' q hq hs => ?_⟩
  obtain ⟨U, hU, r, hr, hle⟩ := H U' hU' q hs
  exact h U hU r (by omega) hr
section sums
variable {g a c : ℕ} {U0 U' : Finset ℕ} {D D' : ℕ → ℕ}
lemma sum_child (hg : g ∉ U0) : ∑ w ∈ insert g U0 \ U', D' w = (if g ∈ U' then 0 else D' g) + ∑ w ∈ U0 \ U'.erase g, D' w := by
  have e : U0 \ U'.erase g = U0 \ U' := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, not_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (fun e => hg (e ▸ h1)) h⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩
  rw [e]
  by_cases h : g ∈ U'
  · rw [ite_eq_left h, Finset.insert_sdiff_of_mem _ h, zero_add]
  · rw [ite_eq_right h, Finset.insert_sdiff_of_notMem _ h, Finset.sum_insert (by simp [hg])]
lemma sum_parent {V : Finset ℕ} (hV : V ⊆ U0) (hac : a ≠ c) :
    ∑ w ∈ insert a (insert c U0) \ V, D w = ∑ w ∈ U0 \ V, D w + (if a ∈ U0 then 0 else D a) + (if c ∈ U0 then 0 else D c) := by
  have e : insert a (insert c U0) \ V = (insert a (insert c U0)) \ V := rfl
  by_cases ha : a ∈ U0 <;> by_cases hc : c ∈ U0
  · rw [Finset.insert_eq_of_mem (by simp [ha]), Finset.insert_eq_of_mem hc]; simp [ha, hc]
  · rw [Finset.insert_eq_of_mem (by simp [ha]), Finset.insert_sdiff_of_notMem _ (fun h => hc (hV h)), Finset.sum_insert (by simp [hc])]
    simp [ha, hc]; omega
  · rw [Finset.insert_eq_of_mem hc, Finset.insert_sdiff_of_notMem _ (fun h => ha (hV h)), Finset.sum_insert (by simp [ha])]
    simp [ha, hc]; omega
  · rw [Finset.insert_sdiff_of_notMem _ (fun h => ha (hV h)), Finset.insert_sdiff_of_notMem _ (fun h => hc (hV h)),
      Finset.sum_insert (by simp [ha, hac]), Finset.sum_insert (by simp [hc])]
    simp [ha, hc]; omega
lemma sum_mono {A B : Finset ℕ} (hAB : ∀ w ∈ A, w ∉ B → D' w = 0) (hD : ∀ w ∈ A, w ∈ B → D' w ≤ D w) : ∑ w ∈ A, D' w ≤ ∑ w ∈ B, D w := by
  calc ∑ w ∈ A, D' w = ∑ w ∈ A.filter (· ∈ B), D' w := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w hw => ?_
        split_ifs with h
        · rfl
        · exact hAB w hw h
    _ ≤ ∑ w ∈ A.filter (· ∈ B), D w := Finset.sum_le_sum fun w hw => by simp at hw; exact hD w hw.1 hw.2
    _ ≤ ∑ w ∈ B, D w := Finset.sum_le_sum_of_subset fun w hw => by simp at hw; exact hw.2
end sums
lemma kpa_le (κ : Kd) (x : ℕ) : κ.kpa x ≤ x := by cases κ <;> simp [Kd.kpa]
lemma kpc_le (κ : Kd) (x : ℕ) : κ.kpc x ≤ x := by cases κ <;> simp [Kd.kpc]
theorem Acc.bi {m n T k k' t b : ℕ} {d : Bool} {a c : ℕ} {D D' : ℕ → ℕ} {S S' : Finset ℕ} (hn : n &&& m = n) (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n)
    (h : Acc n T (k + 1) b D S) (hb : Bi R d a c S S') (hm : Min R m T (k' + 1) t S) (hl : Live R m T k' t S') (hk : k' ≤ k)
    (κ : Kd) (hκ : κ.ok n d a c) (hD : DStep κ D D' (op d a c) a c S') :
    κ.del (if a ∈ S' then 0 else D a) (if c ∈ S' then 0 else D c) + (S'.filter (Cst n)).card ≤ b ∧
      Acc n T k (b - κ.del (if a ∈ S' then 0 else D a) (if c ∈ S' then 0 else D c)) D' S' := by
  have hfr : op d a c ∉ S := fun h' => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h'))
  have hmin := hb.min hl hm.2
  obtain ⟨hac, U0, hS, hS', hal⟩ := hb
  set g := op d a c with hgdef
  have hgU : g ∉ U0 := fun h' => hfr (by rw [hS]; simp [h'])
  have hga : a ≠ g := fun e => hfr (by rw [hS, ← e]; simp)
  have hgc : c ≠ g := fun e => hfr (by rw [hS, ← e]; simp)
  have iffa : a ∈ S' ↔ a ∈ U0 := by rw [hS']; simp [hga]
  have iffc : c ∈ S' ↔ c ∈ U0 := by rw [hS']; simp [hgc]
  have hDa : a ∈ U0 → D' a ≤ κ.kpa (D a) := fun h' => hD.ha (iffa.2 h')
  have hDc : c ∈ U0 → D' c ≤ κ.kpc (D c) := fun h' => hD.hc (iffc.2 h')
  have hDg := hD.hg
  simp only [iffa, iffc] at hDg ⊢
  have hDo : ∀ w ∈ U0, w ≠ a → w ≠ c → D' w ≤ D w := fun w hw h1 h2 => hD.ho w (by rw [hS']; simp [hw]) (fun e => hgU (e ▸ hw)) h1 h2
  have hDle : ∀ w ∈ U0, D' w ≤ D w := by
    intro w hw
    by_cases h1 : w = a
    · subst h1; exact (hDa hw).trans (kpa_le _ _)
    by_cases h2 : w = c
    · subst h2; exact (hDc hw).trans (kpc_le _ _)
    exact hDo w hw h1 h2
  refine Acc.step h ?_ ?_
  · intro U' hU' q hs
    have hV : U'.erase g ⊆ U0 := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := hU' hx.2; rw [hS', Finset.mem_insert] at this
      exact this.resolve_left hx.1
    have hVS : U'.erase g ⊆ S := hV.trans (by rw [hS]; intro x hx; simp [hx])
    have hUi : U' ⊆ insert g (U'.erase g) := fun x hx => by by_cases e : x = g <;> simp [e, hx]
    rw [hS', sum_child (D' := D') hgU]
    by_cases hgU' : g ∈ U'
    · rw [ite_eq_left hgU', zero_add]
      cases κ with
      | N =>
        refine ⟨insert a (insert c (U'.erase g)), ?_, q + 1, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert] at hx
          rcases hx with rfl | rfl | hx
          · rw [hS]; simp
          · rw [hS]; simp
          · exact hVS hx
        · refine .bi (d := d) (Im_mem (x := a) (by simp)) (Im_mem (x := c) (by simp)) (al0 _ _ _)
            (hs.mono le_rfl (C_Im_sub (S := insert a (insert c (U'.erase g))) (hUi.trans (Finset.insert_subset_insert _ ?_)) ?_ (Set.subset_insert _ _)))
          · intro x hx; simp only [Finset.mem_insert]; exact Or.inr (Or.inr hx)
          · rw [hgdef, and_op]; exact Or.inl rfl
        · have : ∑ w ∈ U0 \ U'.erase g, D' w ≤ ∑ w ∈ S \ insert a (insert c (U'.erase g)), D w := by
            refine sum_mono (fun w hw hw2 => ?_) (fun w hw _ => hDle w (Finset.mem_sdiff.1 hw).1)
            rw [Finset.mem_sdiff] at hw
            have : w = a ∨ w = c := by
              by_contra hno; push Not at hno
              exact hw2 (Finset.mem_sdiff.2 ⟨by rw [hS]; simp [hw.1], by simp only [Finset.mem_insert]; grind⟩)
            rcases this with rfl | rfl
            · have := hDa hw.1; simpa [Kd.kpa] using this
            · have := hDc hw.1; simpa [Kd.kpc] using this
          simp only [Kd.del]; omega
      | K0 =>
        refine ⟨U'.erase g, hVS, q, hs.mono le_rfl (C_Im_sub hUi (Cst_mem hκ) subset_rfl), ?_⟩
        have h1 : ∑ w ∈ U0 \ U'.erase g, D' w ≤ ∑ w ∈ U0 \ U'.erase g, D w := Finset.sum_le_sum fun w hw => hDle w (Finset.mem_sdiff.1 hw).1
        rw [hS, sum_parent hV hac]; simp only [Kd.del]; omega
      | KA =>
        refine ⟨insert a (U'.erase g), ?_, q, hs.mono le_rfl (C_Im_sub (S := insert a (U'.erase g)) (hUi.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))) ?_ subset_rfl), ?_⟩
        · intro x hx; simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · rw [hS]; simp
          · exact hVS hx
        · have e : g &&& n = a &&& n := hκ
          rw [e]; exact Im_mem (by simp)
        · have : ∑ w ∈ U0 \ U'.erase g, D' w + (if c ∈ U0 then 0 else D c) ≤ ∑ w ∈ S \ insert a (U'.erase g), D w := by
            have key : ∀ B : Finset ℕ, (∀ w ∈ U0 \ U'.erase g, w ≠ a → w ∈ B) → ∑ w ∈ U0 \ U'.erase g, D' w ≤ ∑ w ∈ B, D w := by
              intro B hB
              refine sum_mono (fun w hw hw2 => ?_) (fun w hw _ => hDle w (Finset.mem_sdiff.1 hw).1)
              have : w = a := by by_contra hno; exact hw2 (hB w hw hno)
              subst this
              have := hDa (Finset.mem_sdiff.1 hw).1; simpa [Kd.kpa] using this
            by_cases hc : c ∈ U0
            · rw [ite_eq_left hc, add_zero]
              refine key _ fun w hw hne => ?_
              rw [Finset.mem_sdiff] at hw ⊢
              exact ⟨by rw [hS]; simp [hw.1], by simp only [Finset.mem_insert]; grind⟩
            · rw [ite_eq_right hc]
              have hcB : c ∈ S \ insert a (U'.erase g) := by
                rw [Finset.mem_sdiff]
                refine ⟨by rw [hS]; simp, ?_⟩
                simp only [Finset.mem_insert]
                rintro (h1 | h1)
                · exact hac h1.symm
                · exact hc (hV h1)
              rw [← Finset.sum_erase_add _ _ hcB]
              refine Nat.add_le_add_right (key _ fun w hw hne => ?_) _
              rw [Finset.mem_sdiff] at hw
              rw [Finset.mem_erase, Finset.mem_sdiff]
              exact ⟨fun e => hc (e ▸ hw.1), by rw [hS]; simp [hw.1], by simp only [Finset.mem_insert]; grind⟩
          simp only [Kd.del]; omega
      | KC =>
        refine ⟨insert c (U'.erase g), ?_, q, hs.mono le_rfl (C_Im_sub (S := insert c (U'.erase g)) (hUi.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))) ?_ subset_rfl), ?_⟩
        · intro x hx; simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · rw [hS]; simp
          · exact hVS hx
        · have e : g &&& n = c &&& n := hκ
          rw [e]; exact Im_mem (by simp)
        · have : ∑ w ∈ U0 \ U'.erase g, D' w + (if a ∈ U0 then 0 else D a) ≤ ∑ w ∈ S \ insert c (U'.erase g), D w := by
            have key : ∀ B : Finset ℕ, (∀ w ∈ U0 \ U'.erase g, w ≠ c → w ∈ B) → ∑ w ∈ U0 \ U'.erase g, D' w ≤ ∑ w ∈ B, D w := by
              intro B hB
              refine sum_mono (fun w hw hw2 => ?_) (fun w hw _ => hDle w (Finset.mem_sdiff.1 hw).1)
              have : w = c := by by_contra hno; exact hw2 (hB w hw hno)
              subst this
              have := hDc (Finset.mem_sdiff.1 hw).1; simpa [Kd.kpc] using this
            by_cases ha : a ∈ U0
            · rw [ite_eq_left ha, add_zero]
              refine key _ fun w hw hne => ?_
              rw [Finset.mem_sdiff] at hw ⊢
              exact ⟨by rw [hS]; simp [hw.1], by simp only [Finset.mem_insert]; grind⟩
            · rw [ite_eq_right ha]
              have haB : a ∈ S \ insert c (U'.erase g) := by
                rw [Finset.mem_sdiff]
                refine ⟨by rw [hS]; simp, ?_⟩
                simp only [Finset.mem_insert]
                rintro (h1 | h1)
                · exact hac h1
                · exact ha (hV h1)
              rw [← Finset.sum_erase_add _ _ haB]
              refine Nat.add_le_add_right (key _ fun w hw hne => ?_) _
              rw [Finset.mem_sdiff] at hw
              rw [Finset.mem_erase, Finset.mem_sdiff]
              exact ⟨fun e => ha (e ▸ hw.1), by rw [hS]; simp [hw.1], by simp only [Finset.mem_insert]; grind⟩
          simp only [Kd.del]; omega
    · rw [ite_eq_right hgU']
      have e : U'.erase g = U' := Finset.erase_eq_of_notMem hgU'
      rw [e] at hV hVS ⊢
      refine ⟨U', hVS, q, hs, ?_⟩
      have h1 : ∑ w ∈ U0 \ U', D' w ≤ ∑ w ∈ U0 \ U', D w := Finset.sum_le_sum fun w hw => hDle w (Finset.mem_sdiff.1 hw).1
      rw [hS, sum_parent hV hac]
      cases κ <;> simp only [Kd.del, Kd.out] at hDg ⊢ <;> omega
  · obtain ⟨q, hq, hs⟩ := hmin.const hn hT0 hT1
    exact ⟨q, by omega, hs⟩
theorem Acc.un {m n T k k' t b : ℕ} {a : ℕ} {D D' : ℕ → ℕ} {S S' : Finset ℕ} (hn : n &&& m = n) (hT0 : T &&& n ≠ 0) (hT1 : T &&& n ≠ n)
    (h : Acc n T (k + 1) b D S) (hb : Un m a S S') (hm : Min R m T (k' + 1) (t + 1) S) (hl : Live R m T k' t S') (hk : k' ≤ k) (κ : Bool)
    (hκ : κ = true → Cst n a) (hg : D' (a ^^^ m) ≤ (if κ then 0 else 1) + (if a ∈ S' then 0 else D a))
    (hka : a ∈ S' → D' a ≤ if κ then D a else 0) (ho : ∀ w ∈ S', w ≠ a ^^^ m → w ≠ a → D' w ≤ D w) :
    (if κ then 1 else 0) + (S'.filter (Cst n)).card ≤ b ∧ Acc n T k (b - if κ then 1 else 0) D' S' := by
  have hfr : a ^^^ m ∉ S := fun h' => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h'))
  have hmin := hb.min hl hm.2
  obtain ⟨U0, hS, hS'⟩ := hb
  set g := a ^^^ m with hgdef
  have hgU : g ∉ U0 := fun h' => hfr (by rw [hS]; simp [h'])
  have hga : a ≠ g := fun e => hfr (by rw [hS, ← e]; simp)
  have iffa : a ∈ S' ↔ a ∈ U0 := by rw [hS']; simp [hga]
  simp only [iffa] at hg hka
  have hDle : ∀ w ∈ U0, D' w ≤ D w := by
    intro w hw
    by_cases h1 : w = a
    · subst h1
      have := hka hw
      split_ifs at this <;> omega
    exact ho w (by rw [hS']; simp [hw]) (fun e => hgU (e ▸ hw)) h1
  have par : ∀ V ⊆ U0, ∑ w ∈ S \ V, D w = ∑ w ∈ U0 \ V, D w + (if a ∈ U0 then 0 else D a) := by
    intro V hV
    by_cases ha : a ∈ U0
    · rw [hS, Finset.insert_eq_of_mem ha]; simp [ha]
    · rw [hS, Finset.insert_sdiff_of_notMem _ (fun h => ha (hV h)), Finset.sum_insert (by simp [ha])]; simp [ha]; omega
  refine Acc.step h ?_ ?_
  · intro U' hU' q hs
    have hV : U'.erase g ⊆ U0 := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := hU' hx.2; rw [hS', Finset.mem_insert] at this
      exact this.resolve_left hx.1
    have hVS : U'.erase g ⊆ S := hV.trans (by rw [hS]; exact Finset.subset_insert _ _)
    have hUi : U' ⊆ insert g (U'.erase g) := fun x hx => by by_cases e : x = g <;> simp [e, hx]
    rw [hS', sum_child (D' := D') hgU]
    by_cases hgU' : g ∈ U'
    · rw [ite_eq_left hgU', zero_add]
      by_cases hk1 : κ = true
      · have hc := hκ hk1
        refine ⟨U'.erase g, hVS, q, hs.mono le_rfl (C_Im_sub hUi (Cst_mem (by rw [hgdef]; exact (Cst_neg hn).2 hc)) subset_rfl), ?_⟩
        have h1 : ∑ w ∈ U0 \ U'.erase g, D' w ≤ ∑ w ∈ U0 \ U'.erase g, D w := Finset.sum_le_sum fun w hw => hDle w (Finset.mem_sdiff.1 hw).1
        rw [par _ hV]; simp only [hk1, ite_true]; omega
      · refine ⟨insert a (U'.erase g), ?_, q + 1, ?_, ?_⟩
        · intro x hx; simp only [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · rw [hS]; simp
          · exact hVS hx
        · refine .un (Im_mem (x := a) (by simp)) (hs.mono le_rfl (C_Im_sub (S := insert a (U'.erase g))
            (hUi.trans (Finset.insert_subset_insert _ (Finset.subset_insert _ _))) ?_ (Set.subset_insert _ _)))
          rw [hgdef, and_neg hn]; exact Or.inl rfl
        · have : ∑ w ∈ U0 \ U'.erase g, D' w ≤ ∑ w ∈ S \ insert a (U'.erase g), D w := by
            refine sum_mono (fun w hw hw2 => ?_) (fun w hw _ => hDle w (Finset.mem_sdiff.1 hw).1)
            rw [Finset.mem_sdiff] at hw
            have : w = a := by
              by_contra hno
              exact hw2 (Finset.mem_sdiff.2 ⟨by rw [hS]; simp [hw.1], by simp only [Finset.mem_insert]; grind⟩)
            subst this
            have := hka hw.1; simpa [hk1] using this
          rw [ite_eq_right hk1]; omega
    · rw [ite_eq_right hgU']
      have e : U'.erase g = U' := Finset.erase_eq_of_notMem hgU'
      rw [e] at hV hVS ⊢
      refine ⟨U', hVS, q, hs, ?_⟩
      have h1 : ∑ w ∈ U0 \ U', D' w ≤ ∑ w ∈ U0 \ U', D w := Finset.sum_le_sum fun w hw => hDle w (Finset.mem_sdiff.1 hw).1
      rw [par _ hV]
      split_ifs at hg ⊢ <;> omega
  · obtain ⟨q, hq, hs⟩ := hmin.const hn hT0 hT1
    exact ⟨q, by omega, hs⟩
lemma Kd.out_le (κ : Kd) (la lc : ℕ) : κ.out la lc ≤ 1 + la + lc := by cases κ <;> simp [Kd.out] <;> omega
lemma DStep.le {κ : Kd} {D D' : ℕ → ℕ} {g a c : ℕ} {S' : Finset ℕ} (h : DStep κ D D' g a c S') : ∀ w ∈ S', w ≠ g → D' w ≤ D w := by
  intro w hw hg
  by_cases h1 : w = a
  · subst h1; exact (h.ha hw).trans (kpa_le _ _)
  by_cases h2 : w = c
  · subst h2; exact (h.hc hw).trans (kpc_le _ _)
  exact h.ho w hw hg h1 h2
lemma DStep.sum_le {κ : Kd} {d : Bool} {a c : ℕ} {D D' : ℕ → ℕ} {S S' : Finset ℕ} (hb : Bi R d a c S S') (hfr : op d a c ∉ S)
    (h : DStep κ D D' (op d a c) a c S') : ∑ w ∈ S', D' w ≤ 1 + ∑ w ∈ S, D w := by
  obtain ⟨hac, U0, hS, hS', hal⟩ := hb
  set g := op d a c with hgdef
  have hgU : g ∉ U0 := fun h' => hfr (by rw [hS]; simp [h'])
  have hga : a ≠ g := fun e => hfr (by rw [hS, ← e]; simp)
  have hgc : c ≠ g := fun e => hfr (by rw [hS, ← e]; simp)
  have iffa : a ∈ S' ↔ a ∈ U0 := by rw [hS']; simp [hga]
  have iffc : c ∈ S' ↔ c ∈ U0 := by rw [hS']; simp [hgc]
  have h1 := h.hg.trans (Kd.out_le _ _ _)
  simp only [iffa, iffc] at h1
  have h2 : ∑ w ∈ U0, D' w ≤ ∑ w ∈ U0, D w := Finset.sum_le_sum fun w hw => h.le w (by rw [hS']; simp [hw]) (fun e => hgU (e ▸ hw))
  have h3 := sum_parent (D := D) (U0 := U0) (V := ∅) (by simp) hac
  simp only [Finset.sdiff_empty] at h3
  rw [hS', Finset.sum_insert hgU, hS, h3]
  omega
lemma un_sum_le {m a e : ℕ} {D D' : ℕ → ℕ} {S S' : Finset ℕ} (hb : Un m a S S') (hfr : a ^^^ m ∉ S) (he : e ≤ 1)
    (hg : D' (a ^^^ m) ≤ e + (if a ∈ S' then 0 else D a)) (ho : ∀ w ∈ S', w ≠ a ^^^ m → D' w ≤ D w) : ∑ w ∈ S', D' w ≤ 1 + ∑ w ∈ S, D w := by
  obtain ⟨U0, hS, hS'⟩ := hb
  set g := a ^^^ m with hgdef
  have hgU : g ∉ U0 := fun h' => hfr (by rw [hS]; simp [h'])
  have hga : a ≠ g := fun e => hfr (by rw [hS, ← e]; simp)
  have iffa : a ∈ S' ↔ a ∈ U0 := by rw [hS']; simp [hga]
  simp only [iffa] at hg
  have h2 : ∑ w ∈ U0, D' w ≤ ∑ w ∈ U0, D w := Finset.sum_le_sum fun w hw => ho w (by rw [hS']; simp [hw]) (fun e => hgU (e ▸ hw))
  have h3 : ∑ w ∈ S, D w = ∑ w ∈ U0, D w + (if a ∈ U0 then 0 else D a) := by
    by_cases ha : a ∈ U0
    · rw [hS, Finset.insert_eq_of_mem ha]; simp [ha]
    · rw [hS, Finset.sum_insert ha]; simp [ha]; omega
  rw [hS', Finset.sum_insert hgU, h3]
  omega
noncomputable section core
end core
lemma bR (c e t : Bool) : (Bool.rec (motive := fun _ => Bool) e t c : Bool) = bif c then t else e := by cases c <;> rfl
lemma st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
lemma nl (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma no (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nx (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
lemma nsr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma sp_bit (d : Bool) (l s i : ℕ) : (sp d l s).testBit i = (l.testBit i && sepb NN d s i) := by
  cases d <;> simp [sp, sepb, nl, nx, nsr, Nat.testBit_shiftRight] <;>
    cases l.testBit i <;> cases s.testBit i <;> cases s.testBit (NN + i) <;> rfl
lemma cov_bit (d : Bool) (l i : ℕ) (v : List W) : (cov d l v).testBit i = true ↔ ∃ w ∈ v, (sp d l w.s).testBit i = true := by
  induction v with
  | nil => simp [cov]
  | cons w v ih =>
    change (Nat.lor (sp d l w.s) (cov d l v)).testBit i = true ↔ _
    simp [no, ih]
lemma twice_bit (d : Bool) (l i : ℕ) (v : List W) (h : (twice d l v).testBit i = false) :
    v.Pairwise (fun w w' => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) := by
  induction v with
  | nil => simp
  | cons w v ih =>
    change (Nat.lor (Nat.land (sp d l w.s) (cov d l v)) (twice d l v)).testBit i = false at h
    simp only [no, nl, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at h
    refine List.pairwise_cons.2 ⟨fun w' hw' ⟨h1, h2⟩ => ?_, ih h.2⟩
    have := (cov_bit d l i v).2 ⟨w', hw', h2⟩
    simp [h1, this] at h
lemma Rep.mem {v : List W} {S : Finset ℕ} (h : Rep v S) {x : ℕ} : x ∈ S ↔ ∃ w ∈ v, w.s = x := by
  rw [← h.2]; simp
lemma Rep.inj {v : List W} {S : Finset ℕ} (h : Rep v S) {w w' : W} (hw : w ∈ v) (hw' : w' ∈ v) (e : w.s = w'.s) : w = w' :=
  List.inj_on_of_nodup_map h.1 hw hw' e
lemma Rep.card {v : List W} {S : Finset ℕ} (h : Rep v S) : S.card = v.length := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_map]
lemma uq_of {d : Bool} {l i : ℕ} {v : List W} {S : Finset ℕ} (h : Rep v S) {w : W} (hw : w ∈ v)
    (hu : (Nat.land (sp d l w.s) (wst d l v)).testBit i = true) : l.testBit i = true ∧ Uq NN d S w.s i := by
  simp only [nl, wst, nx, Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, sp_bit] at hu
  obtain ⟨⟨hl, hs⟩, ht⟩ := hu
  have ht : (twice d l v).testBit i = false := by simpa [hl] using ht
  refine ⟨hl, hs, fun c hc hne => ?_⟩
  obtain ⟨w', hw', rfl⟩ := h.mem.1 hc
  have hp := twice_bit d l i v ht
  haveI : Std.Symm (fun w w' : W => ¬ ((sp d l w.s).testBit i = true ∧ (sp d l w'.s).testBit i = true)) :=
    ⟨fun a b h h' => h h'.symm⟩
  have := hp.forall hw hw' (fun e => hne (by rw [e]))
  simp only [sp_bit, hl, hs, Bool.true_and, true_and] at this
  simpa using this
lemma bitsOf_bit {L : List (ℕ × ℕ)} {h : ℕ} (hh : (bitsOf L).testBit h = true) : ∃ s ∈ L, s.2 = h := by
  induction L with
  | nil => simp [bitsOf] at hh
  | cons s L ih =>
    change (2 ^ s.2 ||| bitsOf L).testBit h = true at hh
    rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true] at hh
    rcases hh with hh | hh
    · exact ⟨s, by simp, by simpa using hh⟩
    · obtain ⟨s', hs', e⟩ := ih hh; exact ⟨s', by simp [hs'], e⟩
lemma carry {u A p h : ℕ} (hp : p < h) (hA : A % 2 ^ h + 2 ^ (p + 1) = 2 ^ h + A % 2 ^ p) (hAh : A.testBit h = false)
    (huh : u.testBit h = false) (hup : u.testBit p = false) (hs : (u + A).testBit h = true) :
    ∃ i, p < i ∧ i < h ∧ u.testBit i = true := by
  by_contra hno
  push Not at hno
  have e1 : u % 2 ^ h = u % 2 ^ p := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_mod_two_pow]
    by_cases h1 : i < p
    · simp [h1, show i < h by omega]
    · by_cases h2 : i < h
      · rcases Nat.lt_or_ge p i with h3 | h3
        · simp [h1, hno i h3 h2]
        · obtain rfl : i = p := by omega
          simp [hup]
      · simp [h1, h2]
  have l1 := Nat.mod_lt u (Nat.two_pow_pos p)
  have l2 := Nat.mod_lt A (Nat.two_pow_pos p)
  have hlt : u % 2 ^ h + A % 2 ^ h < 2 ^ h := by rw [e1]; have := Nat.pow_succ 2 p; omega
  have e2 : (u + A).testBit h = (u / 2 ^ h + A / 2 ^ h).testBit 0 := by
    have : u + A = 2 ^ h * (u / 2 ^ h + A / 2 ^ h) + (u % 2 ^ h + A % 2 ^ h) := by
      have a1 := Nat.div_add_mod u (2 ^ h); have a2 := Nat.div_add_mod A (2 ^ h)
      rw [Nat.mul_add]; omega
    rw [this, Nat.testBit_two_pow_mul_add _ hlt]; simp
  have b1 : (u / 2 ^ h).testBit 0 = false := by rw [← huh, Nat.testBit_div_two_pow]; simp
  have b2 : (A / 2 ^ h).testBit 0 = false := by rw [← hAh, Nat.testBit_div_two_pow]; simp
  rw [e2] at hs
  simp [Nat.testBit_zero] at hs b1 b2
  omega
lemma flag_seg {L : List (ℕ × ℕ)} (hL : L.all segOk = true) {u : ℕ} (hu : ∀ i, u.testBit i = true → AA.testBit i = true)
    {s : ℕ × ℕ} (hs : s ∈ L) (hb : (u + AA).testBit s.2 = true) : ∃ i, s.1 < i ∧ i < s.2 ∧ u.testBit i = true := by
  have h := List.all_eq_true.1 hL s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  refine carry h.1.1.1 h.1.1.2 h.2 ?_ ?_ hb
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.2] at this; simp at this
  · by_contra hc; have := hu _ (by simpa using hc); rw [h.1.2] at this; simp at this
lemma hit_spec {f e : ℕ} (h : hit f e = true) :
    (∃ s ∈ segsX, f.testBit s.2 = true ∧ e.testBit s.2 = true) ∧ (∃ s ∈ segsY, f.testBit s.2 = true ∧ e.testBit s.2 = true) := by
  have aux : ∀ H, Nat.beq (Nat.land (Nat.land f e) H) 0 = false → ∃ i, f.testBit i = true ∧ e.testBit i = true ∧ H.testBit i = true := by
    intro H hH
    have hne : (f &&& e &&& H) ≠ 0 := fun h0 => by rw [nl, nl, h0] at hH; simp at hH
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hne
    simp at hi; exact ⟨i, hi.1.1, hi.1.2, hi.2⟩
  simp only [hit, bR] at h
  cases h1 : Nat.beq (Nat.land (Nat.land f e) HX) 0 with
  | true => rw [h1] at h; simp only [cond_true, Bool.false_eq_true] at h
  | false =>
    cases h2 : Nat.beq (Nat.land (Nat.land f e) HY) 0 with
    | true => rw [h1, h2] at h; simp only [cond_true, cond_false, Bool.false_eq_true] at h
    | false =>
      obtain ⟨i, a1, a2, a3⟩ := aux _ h1
      obtain ⟨j, b1, b2, b3⟩ := aux _ h2
      rw [HX_eq] at a3; rw [HY_eq] at b3
      obtain ⟨s, hs, rfl⟩ := bitsOf_bit a3
      obtain ⟨s', hs', rfl⟩ := bitsOf_bit b3
      exact ⟨⟨s, hs, a1, a2⟩, ⟨s', hs', b1, b2⟩⟩
lemma hits_false {f : ℕ} {m : List ℕ} (h : ∀ e ∈ m, hit f e = false) : hits f m = false := by
  induction m with
  | nil => rfl
  | cons e m ih =>
    change (Bool.rec (motive := fun _ => Bool) (hits f m) true (hit f e) : Bool) = false
    rw [bR, h e (by simp), ih (fun x hx => h x (by simp [hx]))]; rfl
lemma rect_false {d : Bool} {l o : ℕ} {v : List W} : ∀ {m : List ℕ}, v.Pairwise (fun a b => hit (flag d l o b) (flag d l o a) = false) →
    (∀ w ∈ v, ∀ e ∈ m, hit (flag d l o w) e = false) → rect d l o v m = false := by
  induction v with
  | nil => intros; rfl
  | cons w v ih =>
    intro m hp hm
    change (Bool.rec (motive := fun _ => Bool) (rect d l o v (flag d l o w :: m)) true (hits (flag d l o w) m) : Bool) = false
    rw [List.pairwise_cons] at hp
    rw [bR, hits_false (hm w (by simp)), ih hp.2]; · rfl
    intro w' hw' e he
    simp at he
    rcases he with rfl | he
    · exact hp.1 w' hw'
    · exact hm w' (by simp [hw']) e he
lemma Live.pos {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) : 0 < S.card := by
  cases h with
  | stop => simp
  | un => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
  | bi => exact Finset.card_pos.2 (Finset.insert_nonempty _ _)
lemma pk_succ (n : ℕ) (f : ℕ → ℕ) : pk (n + 1) f = 2 ^ (5 * n) * f n + pk n f := by
  rw [pk, Finset.sum_range_succ, ← pk]; ring
lemma pk_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 32) : pk n f < 2 ^ (5 * n) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [pk_succ, show 5 * (n + 1) = 5 * n + 5 by ring, pow_add]
    have : 2 ^ (5 * n) * f n ≤ 2 ^ (5 * n) * 31 := Nat.mul_le_mul_left _ (by omega)
    omega
lemma pk_add (n : ℕ) (f g : ℕ → ℕ) : pk n f + pk n g = pk n (fun j => f j + g j) := by
  simp [pk, ← Finset.sum_add_distrib, add_mul]
lemma pk_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : pk n f = pk n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma pk_sub {n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, g j ≤ f j) : pk n f - pk n g = pk n (fun j => f j - g j) := by
  have : pk n (fun j => f j - g j) + pk n g = pk n f := by
    rw [pk_add]; exact pk_congr fun j hj => Nat.sub_add_cancel (h j hj)
  omega
lemma pk_guard {n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, 16 ≤ f j ∧ f j < 32) :
    pk n f &&& pk n (fun _ => 16) = pk n (fun _ => 16) := by
  induction n with
  | zero => simp [pk]
  | succ n ih =>
    have ih := ih (fun j hj => h j (by omega))
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => (h j (by omega)).2
    have h2 : pk n (fun _ => 16) < 2 ^ (5 * n) := pk_lt fun _ _ => by omega
    have h3 : f n &&& 16 = 16 := by
      obtain ⟨a, b⟩ := h n (by omega)
      generalize f n = x at *
      interval_cases x <;> rfl
    rw [pk_succ, pk_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2]
    split_ifs with hi
    · rw [← Nat.testBit_and, ih]
    · rw [← Nat.testBit_and, h3]
lemma pk_of {n : ℕ} : ∀ {x : ℕ}, isPk n x → x = pk n (fun j => (x.testBit (5 * j)).toNat) := by
  induction n with
  | zero =>
    intro x h
    simp only [pk, Finset.range_zero, Finset.sum_empty]
    apply Nat.eq_of_testBit_eq; intro i
    by_contra hc
    have := h i (by simpa using hc); omega
  | succ n ih =>
    intro x h
    have hm : isPk n (x % 2 ^ (5 * n)) := by
      intro i hi
      simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
      exact ⟨(h i hi.2).1, by omega⟩
    have e := ih hm
    have hd : x / 2 ^ (5 * n) = (x.testBit (5 * n)).toNat := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_div_two_pow]
      cases i with
      | zero => cases hb : x.testBit (5 * n) <;> simp [hb]
      | succ i =>
        have e1 : x.testBit (i + 1 + 5 * n) = false := by
          by_contra hc
          have := h _ (by simpa using hc); omega
        rw [e1]
        cases x.testBit (5 * n) <;> simp [Nat.testBit_succ]
    rw [pk_succ, ← hd]
    have e2 : pk n (fun j => (x.testBit (5 * j)).toNat) = x % 2 ^ (5 * n) := by
      conv_rhs => rw [e]
      refine pk_congr fun j hj => ?_
      rw [Nat.testBit_mod_two_pow]; simp [show 5 * j < 5 * n by omega]
    rw [e2]; exact (Nat.div_add_mod x _).symm
lemma isPk_and {n x y : ℕ} (hx : isPk n x) : isPk n (x &&& y) := fun i hi => hx i (by simp at hi; exact hi.1)
lemma isPk_or {n x y : ℕ} (hx : isPk n x) (hy : isPk n y) : isPk n (x ||| y) := fun i hi => by
  simp at hi; exact hi.elim (hx i) (hy i)
lemma fl_le (w : W) (j : ℕ) : fl w j ≤ 1 := by unfold fl; cases w.c.testBit (5 * j) <;> simp
lemma cnt_cons (w : W) (v : List W) (j : ℕ) : cnt (w :: v) j = fl w j + cnt v j := by simp [cnt]
lemma cnt_perm {v v' : List W} (h : v.Perm v') (j : ℕ) : cnt v j = cnt v' j := (h.map _).sum_eq
lemma WOk.pc {P : List ℕ} {w : W} (h : WOk P w) : isPk P.length w.c := by rw [h.ec]; exact isPk_or h.pa h.pb
lemma WOk.cst {P : List ℕ} {w : W} (h : WOk P w) {j : ℕ} (hj : j < P.length) (hf : w.c.testBit (5 * j) = true) :
    Cst (P.getD j 0) w.s := by
  rw [h.ec, Nat.testBit_or, Bool.or_eq_true] at hf
  exact hf.elim (fun h1 => Or.inl (h.ca j hj h1)) (fun h1 => Or.inr (h.cb j hj h1))
lemma lane_succ (w n : ℕ) (f : ℕ → ℕ) : lane w (n + 1) f = 2 ^ (w * n) * f n + lane w n f := by
  rw [lane, Finset.sum_range_succ, ← lane]; ring
lemma lane_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ j < n, f j = g j) : lane w n f = lane w n g :=
  Finset.sum_congr rfl fun j hj => by rw [h j (by simpa using hj)]
lemma lane_lt {w n : ℕ} {f : ℕ → ℕ} (h : ∀ j < n, f j < 2 ^ w) : lane w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    rw [lane_succ, show w * (n + 1) = w * n + w by ring, pow_add]
    have : 2 ^ (w * n) * f n ≤ 2 ^ (w * n) * (2 ^ w - 1) := Nat.mul_le_mul_left _ (by omega)
    have e : 2 ^ (w * n) * 2 ^ w = 2 ^ (w * n) * (2 ^ w - 1) + 2 ^ (w * n) := by
      have : 0 < 2 ^ w := Nat.two_pow_pos w
      conv_lhs => rw [show 2 ^ w = (2 ^ w - 1) + 1 by omega]
      ring
    omega
lemma lane_add (w n : ℕ) (f g : ℕ → ℕ) : lane w n f + lane w n g = lane w n (fun j => f j + g j) := by
  simp [lane, ← Finset.sum_add_distrib, add_mul]
lemma lane_mul (w n q : ℕ) (f : ℕ → ℕ) : q * lane w n f = lane w n (fun j => q * f j) := by
  rw [lane, lane, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
lemma lane_and {w n : ℕ} {f g : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ w) (hg : ∀ j < n, g j < 2 ^ w) :
    lane w n f &&& lane w n g = lane w n (fun j => f j &&& g j) := by
  induction n with
  | zero => simp [lane]
  | succ n ih =>
    have i1 := ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega))
    have h1 : lane w n f < 2 ^ (w * n) := lane_lt fun j hj => hf j (by omega)
    have h2 : lane w n g < 2 ^ (w * n) := lane_lt fun j hj => hg j (by omega)
    have h3 : lane w n (fun j => f j &&& g j) < 2 ^ (w * n) := lane_lt fun j hj => lt_of_le_of_lt Nat.and_le_left (hf j (by omega))
    rw [lane_succ, lane_succ, lane_succ]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2, Nat.testBit_two_pow_mul_add _ h3]
    split_ifs with hi
    · rw [← Nat.testBit_and, i1]
    · rw [Nat.testBit_and]
lemma lane_mod {w n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) (hw : 5 * n + 6 ≤ w) : lane w n f % (2 ^ w - 32) = pk n f := by
  have h64 : 64 ≤ 2 ^ w := by
    calc 64 = 2 ^ 6 := rfl
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
  have base : 2 ^ w ≡ 32 [MOD 2 ^ w - 32] := by
    have : 2 ^ w = (2 ^ w - 32) + 32 := by omega
    conv_lhs => rw [this]
    exact Nat.add_modEq_left
  have key : ∀ n, lane w n f ≡ pk n f [MOD 2 ^ w - 32] := by
    intro n
    induction n with
    | zero => simp [lane, pk]; rfl
    | succ n ih =>
      rw [lane_succ, pk_succ]
      refine Nat.ModEq.add (Nat.ModEq.mul_right _ ?_) ih
      rw [pow_mul, pow_mul]
      exact base.pow n
  have hlt : pk n f < 2 ^ w - 32 := by
    have h1 : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => lt_of_le_of_lt (hf j hj) (by norm_num)
    have h2 : 2 ^ (5 * n) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have := key n
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at this
  exact this
lemma lane_testBit {w : ℕ} {f : ℕ → ℕ} {i j : ℕ} (hi : i < w) : ∀ {n : ℕ}, (∀ j < n, f j < 2 ^ w) →
    (lane w n f).testBit (w * j + i) = (decide (j < n) && (f j).testBit i) := by
  intro n
  induction n with
  | zero => intro _; simp [lane]
  | succ n ih =>
    intro h
    have h1 : lane w n f < 2 ^ (w * n) := lane_lt fun j hj => h j (by omega)
    rw [lane_succ, Nat.testBit_two_pow_mul_add _ h1]
    rcases lt_trichotomy j n with hj | rfl | hj
    · have : w * j + i < w * n := by
        have : w * (j + 1) ≤ w * n := Nat.mul_le_mul_left _ hj
        have e : w * (j + 1) = w * j + w := by ring
        omega
      rw [ite_eq_left this, ih fun j hj => h j (by omega)]
      simp [hj, show j < n + 1 by omega]
    · rw [ite_eq_right (by omega), show w * j + i - w * j = i by omega]; simp
    · have e0 : ¬ w * j + i < w * n := by
        have : w * n ≤ w * j := Nat.mul_le_mul_left _ (by omega)
        omega
      have hlt : f n < 2 ^ w := h n (by omega)
      have : w ≤ w * j + i - w * n := by
        have : w * (n + 1) ≤ w * j := Nat.mul_le_mul_left _ hj
        have e : w * (n + 1) = w * n + w := by ring
        omega
      rw [ite_eq_right e0, Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) this))]
      simp [show ¬ j < n + 1 by omega]
lemma laneL_eq (w : ℕ) (L : List ℕ) : laneL w L = lane w L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    change (laneL w L) <<< w + d = _
    rw [ih, Nat.shiftLeft_eq, List.length_cons, lane, lane, Finset.sum_range_succ', Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [List.getD_cons_succ]; rw [mul_assoc, ← pow_add]; congr 2
    · simp
lemma laneL_rep (w n x : ℕ) : laneL w (List.replicate n x) = lane w n (fun _ => x) := by
  rw [laneL_eq, List.length_replicate]
  refine lane_congr fun j hj => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; simp [hj]
lemma fb_le (x j : ℕ) : fb x j ≤ 1 := by unfold fb; cases x.testBit (5 * j) <;> simp
lemma fb_pk {n x : ℕ} (h : isPk n x) : x = pk n (fb x) := pk_of h
lemma pk_bit {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) (j : ℕ) : (pk n f).testBit (5 * j) = (decide (j < n) && decide (f j = 1)) := by
  have h := lane_testBit (w := 5) (f := f) (i := 0) (j := j) (by norm_num) (n := n) fun j hj => lt_of_le_of_lt (hf j hj) (by norm_num)
  rw [add_zero] at h
  change (lane 5 n f).testBit (5 * j) = _
  rw [h]
  by_cases hj : j < n
  · have := hf j hj
    simp only [hj, decide_true, Bool.true_and]
    generalize f j = x at *
    interval_cases x <;> rfl
  · simp [hj]
lemma pk_isPk {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) : isPk n (pk n f) := by
  intro i hi
  have hlt : pk n f < 2 ^ (5 * n) := pk_lt fun j hj => lt_of_le_of_lt (hf j hj) (by norm_num)
  have h5 := Nat.mod_lt i (show 0 < 5 by norm_num)
  have e : 5 * (i / 5) + i % 5 = i := Nat.div_add_mod i 5
  have h := lane_testBit (w := 5) (f := f) (i := i % 5) (j := i / 5) h5 (n := n) fun j hj => lt_of_le_of_lt (hf j hj) (by norm_num)
  rw [e] at h
  change (lane 5 n f).testBit i = true at hi
  rw [h, Bool.and_eq_true, decide_eq_true_eq] at hi
  refine ⟨?_, hi.1⟩
  by_contra hne
  have := hf _ hi.1
  have hx := hi.2
  generalize f (i / 5) = x at *
  interval_cases x
  · simp at hx
  · exact hne (Nat.testBit_one_eq_true_iff_self_eq_zero.1 hx)
lemma fb_of_pk {n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) {j : ℕ} (hj : j < n) : fb (pk n f) j = f j := by
  unfold fb; rw [pk_bit hf]
  have := hf j hj
  simp only [hj, decide_true, Bool.true_and]
  generalize f j = x at *
  interval_cases x <;> rfl
lemma fb_one {x j : ℕ} : fb x j = 1 ↔ x.testBit (5 * j) = true := by unfold fb; cases x.testBit (5 * j) <;> simp
lemma MU_land {n : ℕ} {f d : ℕ → ℕ} (hf : ∀ j < n, f j ≤ 1) (hd : ∀ j < n, d j < 32) :
    Nat.land (MU (pk n f)) (pk n d) = pk n (fun j => f j * d j) := by
  change (31 * lane 5 n f) &&& lane 5 n d = lane 5 n _
  rw [lane_mul, lane_and]
  · refine lane_congr fun j hj => ?_
    have h1 := hf j hj; have h2 := hd j hj
    generalize f j = x at *
    generalize d j = y at *
    interval_cases x
    · simp
    · rw [mul_one, one_mul]
      interval_cases y <;> rfl
  · intro j hj; have := hf j hj; omega
  · intro j hj; exact hd j hj
lemma shr4 (n : ℕ) : Nat.shiftRight (pk n (fun _ => 16)) 4 = pk n (fun _ => 1) := by
  change pk n (fun _ => 16) >>> 4 = _
  have : pk n (fun _ => 16) = 16 * pk n (fun _ => 1) := by
    change lane 5 n _ = 16 * lane 5 n _; rw [lane_mul]
  rw [this, Nat.shiftRight_eq_div_pow]; norm_num
lemma zflG_spec {N np q nc : ℕ} {f : ℕ → ℕ} (hf : ∀ j < 16, f j < 2 ^ (2 * N)) (hnp : np = lane (WL N) 16 f) (hw : 86 ≤ 2 * N + 1) {j : ℕ}
    (h : (zflG N np q nc).testBit (5 * j) = true) : j < 16 ∧ q &&& f j = 0 ∧ nc.testBit (5 * j) = true := by
  have hWL : WL N = 2 * N + 1 := rfl
  have hFM : FM2 N = 2 ^ (2 * N) - 1 := rfl
  have pw : 2 ^ (WL N) = 2 * 2 ^ (2 * N) := by rw [hWL, pow_succ']
  have hpos : 0 < 2 ^ (2 * N) := Nat.two_pow_pos _
  set q' := q &&& (FM2 N) with hq'
  have hq'lt : q' < 2 ^ (2 * N) := lt_of_le_of_lt Nat.and_le_right (by rw [hFM]; omega)
  have hqf : ∀ j < 16, q' &&& f j = q &&& f j := by
    intro j hj
    apply Nat.eq_of_testBit_eq; intro i
    simp only [hq', hFM, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 2 * N
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hf j hj) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  let b : ℕ → ℕ := fun j => if q &&& f j = 0 then 0 else 1
  have hb : ∀ j, b j ≤ 1 := fun j => by simp only [b]; split_ifs <;> simp
  have e1 : Nat.land (Nat.mul (Nat.land q (FM2 N)) (R16 N)) np = lane (WL N) 16 (fun j => q &&& f j) := by
    change (q' * (R16 N)) &&& np = _
    rw [R16, laneL_rep, lane_mul, hnp, lane_and]
    · refine lane_congr fun j hj => ?_
      rw [mul_one, hqf j hj]
    · intro j hj; rw [mul_one, pw]; omega
    · intro j hj; have := hf j hj; rw [pw]; omega
  have e2 : Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land q (FM2 N)) (R16 N)) np) (MM16 N)) (GG16 N) = lane (WL N) 16 (fun j => 2 ^ (2 * N) * b j) := by
    rw [e1]
    change (lane (WL N) 16 _ + (MM16 N)) &&& (GG16 N) = _
    have hlt : ∀ j < 16, q &&& f j < 2 ^ (2 * N) := fun j hj => lt_of_le_of_lt Nat.and_le_right (hf j hj)
    rw [MM16, GG16, laneL_rep, laneL_rep, lane_add, lane_and]
    · refine lane_congr fun j hj => ?_
      have h1 := hlt j hj
      change (_ + (2 ^ (2 * N) - 1)) &&& 2 ^ (2 * N) = 2 ^ (2 * N) * b j
      generalize hx : q &&& f j = x at *
      have hbx : b j = if x = 0 then 0 else 1 := by simp only [b, hx]
      rw [hbx]
      split_ifs with h0
      · subst h0
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, zero_add, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
        by_cases hi : 2 * N = i <;> simp [hi]
      · have e : x + (2 ^ (2 * N) - 1) = 2 ^ (2 * N) * 1 + (x - 1) := by omega
        rw [e]
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (show x - 1 < 2 ^ (2 * N) by omega), Nat.testBit_two_pow, mul_one, Nat.testBit_two_pow]
        by_cases hi : 2 * N = i
        · subst hi; simp
        · simp [hi]
    · intro j hj; have := hlt j hj
      change _ + (2 ^ (2 * N) - 1) < _; rw [pw]; omega
    · intro j hj
      change 2 ^ (2 * N) < _; rw [pw]; omega
  have e3 : Nat.mod (Nat.shiftRight (Nat.land (Nat.add (Nat.land (Nat.mul (Nat.land q (FM2 N)) (R16 N)) np) (MM16 N)) (GG16 N)) (Nat.mul 2 N)) (MD16 N) = pk 16 b := by
    rw [e2]
    change (lane (WL N) 16 (fun j => 2 ^ (2 * N) * b j) >>> (2 * N)) % (2 ^ (WL N) - 32) = _
    rw [← lane_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ hpos]
    exact lane_mod (fun j _ => hb j) (by rw [hWL]; omega)
  unfold zflG at h
  rw [e3] at h
  change ((U16 - pk 16 b) &&& nc).testBit (5 * j) = true at h
  have e4 : U16 - pk 16 b = pk 16 (fun j => 1 - b j) := by
    rw [U16, laneL_rep]
    change pk 16 (fun _ => 1) - pk 16 b = _
    exact pk_sub fun j _ => hb j
  rw [e4, Nat.testBit_and, pk_bit (fun j _ => by omega), Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, h.2⟩
  have := h.1.2
  by_contra hne
  simp [b, hne] at this
lemma zfl_spec {np q nc : ℕ} {f : ℕ → ℕ} (hf : ∀ j < 16, f j < 2 ^ (2 * NN)) (hnp : np = lane (WL NN) 16 f) (hw : 86 ≤ 2 * NN + 1) {j : ℕ}
    (h : (zfl np q nc).testBit (5 * j) = true) : j < 16 ∧ q &&& f j = 0 ∧ nc.testBit (5 * j) = true := zflG_spec hf hnp hw h
lemma cnt_card {P : List ℕ} {v : List W} {S : Finset ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w) {j : ℕ} (hj : j < P.length) :
    cnt v j ≤ (S.filter (Cst (P.getD j 0))).card := by
  have e : cnt v j = (v.filter (fun w => w.c.testBit (5 * j))).length := by
    clear hr hw
    induction v with
    | nil => rfl
    | cons w v ih =>
      rw [cnt_cons, ih, List.filter_cons, fl]
      cases w.c.testBit (5 * j) <;> simp; omega
  rw [e, ← List.length_map W.s, ← List.toFinset_card_of_nodup (hr.1.sublist (List.filter_sublist.map _))]
  apply Finset.card_le_card
  intro x hx
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter] at hx
  obtain ⟨w, ⟨h1, h2⟩, rfl⟩ := hx
  rw [Finset.mem_filter]
  exact ⟨hr.mem.2 ⟨w, h1, rfl⟩, (hw w h1).cst hj h2⟩
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma cnt_le {k k' t : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (hr : Rep v S) (hw : ∀ w ∈ v, WOk P w)
    (hc : ∀ j < P.length, Acc (P.getD j 0) T k (b j) (D j) S) (hm : Min R m T k' t S) (hk : k' ≤ k) : ∀ j < P.length, cnt v j ≤ b j := by
  intro j hj
  obtain ⟨p1, p2, p3⟩ := X.hP j hj
  exact (cnt_card hr hw hj).trans ((hc j hj).const p1 p2 p3 hm hk)
lemma guard_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hr : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    Nat.beq (Nat.land z g) g = true := by
  obtain ⟨b, D, hb, hc, _, _, hz⟩ := hr.bud
  have hle := cnt_le X hr.rep hr.wok hc hm hk
  rw [nl, hz, X.hg, pk_guard]; · simp
  intro j hj
  have := hb j hj; have := hle j hj; omega
lemma child_sound {f : ℕ → List W → Bool} {z t k k' : ℕ} {r : List W} {S : Finset ℕ} {kb : Bool}
    {mk : (List W → Bool) → Bool} (hmk : ∀ h, mk h = h r) (hkb : kb = false)
    (hr : StOk P T l k z r S) (hm : Min R m T k' t S) (hk : k' ≤ k) (h : child f g kb mk z = false) : f z r = false := by
  subst hkb
  simp only [child, bR, st_eq, guard_ok X hr hm hk, cond_true, cond_false, hmk] at h
  exact h
end sound
lemma StOk.start {P : List ℕ} {T l K : ℕ} {v : List W} {S : Finset ℕ} {b : ℕ → ℕ} (hrep : Rep v S) (hwok : ∀ w ∈ v, WOk P w) (hgood : ∀ w ∈ v, Good l w.s)
    (hK : K ≤ 20) (hb : ∀ j < P.length, b j ≤ 15) (hd : ∀ w ∈ v, w.d = 0) (hA : ∀ j < P.length, Acc (P.getD j 0) T K (b j) (fun _ => 0) S) :
    StOk P T l K (pk P.length (fun j => 16 + b j - cnt v j)) v S := by
  refine ⟨hrep, hwok, hgood, b, fun _ _ => 0, hb, hA, fun w hw => ?_, fun j _ => by simpa using hK, rfl⟩
  rw [hd w hw]; simp [pk]
lemma rm_eq (x y : ℕ) (v : List W) : ∀ h, rm x y v h = h (v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y))) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (rm x y v (fun r => h (w :: r)))
      (rm x y v h) (Nat.beq w.s y)) (rm x y v h) (Nat.beq w.s x) : Bool) = _
    rw [bR, bR, ih, ih, List.filter_cons]
    cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> simp
lemma ins_spec (o : W) (v : List W) (hv : ∀ w ∈ v, w.s ≠ o.s) : ∃ r : List W, r.Perm (o :: v) ∧ ∀ h, ins o v h = h r := by
  induction v with
  | nil => exact ⟨[o], List.Perm.refl _, fun h => rfl⟩
  | cons w v ih =>
    obtain ⟨r, hp, hr⟩ := ih fun w' hw' => hv w' (by simp [hw'])
    have e : ∀ h, ins o (w :: v) h = bif Nat.ble w.s o.s then (bif Nat.beq o.s w.s then false else h (o :: w :: v)) else ins o v (fun r => h (w :: r)) := by
      intro h
      change (Bool.rec (motive := fun _ => Bool) (ins o v (fun r => h (w :: r)))
        (Bool.rec (motive := fun _ => Bool) (h (o :: w :: v)) false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = _
      rw [bR, bR]
    cases hb : Nat.ble w.s o.s with
    | true =>
      refine ⟨o :: w :: v, List.Perm.refl _, fun h => ?_⟩
      have : Nat.beq o.s w.s = false := Bool.eq_false_iff.2 fun h => hv w (by simp) (Nat.eq_of_beq_eq_true h).symm
      rw [e, hb, this]; rfl
    | false =>
      refine ⟨w :: r, (List.Perm.cons w hp).trans (List.Perm.swap _ _ _), fun h => ?_⟩
      rw [e, hb, hr]; rfl
lemma filter_perm {v : List W} (hv : (v.map W.s).Nodup) {a : W} (ha : a ∈ v) :
    (a :: v.filter (fun w => !Nat.beq w.s a.s)).Perm v := by
  induction v with
  | nil => simp at ha
  | cons w v ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hv
    have hne : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have : v.filter (fun w => !Nat.beq w.s a.s) = v := by
        rw [List.filter_eq_self]
        intro w' hw'
        rw [hne _ _ (hv.1 w' hw')]; rfl
      rw [List.filter_cons, this]; simp
    · rw [List.filter_cons, hne w.s a.s (fun e => hv.1 a ha e.symm)]
      simp only [Bool.not_false, if_true]
      exact (List.Perm.swap _ _ _).trans ((ih hv.2 ha).cons w)
lemma filter2 {v : List W} {x y : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s y)) =
    (v.filter (fun w => !Nat.beq w.s x)).filter (fun w => !Nat.beq w.s y) := by
  rw [List.filter_filter]; congr 1; funext w; cases Nat.beq w.s x <;> cases Nat.beq w.s y <;> rfl
lemma filter1 {v : List W} {x : ℕ} : v.filter (fun w => !(Nat.beq w.s x || Nat.beq w.s x)) = v.filter (fun w => !Nat.beq w.s x) := by
  congr 1; funext w; cases Nat.beq w.s x <;> rfl
lemma Shape.cnt {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) (j : ℕ) :
    cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl o j + cnt v j := by
  cases h with
  | ff h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tf h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | ft h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
  | tt h => have := cnt_perm h j; simp only [cnt_cons] at this; simp; omega
lemma Shape.mem {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {w : W} (hw : w ∈ r) : w = o ∨ w ∈ v := by
  have : w ∈ o :: v := by
    cases h with
    | ff h => exact h.subset (by simp [hw])
    | tf h => exact h.subset (by simp [hw])
    | ft h => exact h.subset (by simp [hw])
    | tt h => exact h.subset (by simp [hw])
  simpa using this
lemma Shape.len {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) :
    r.length + (bif ka then 0 else 1) + (bif kc then 0 else 1) = v.length + 1 := by
  cases h with
  | ff h => have := h.length_eq; simp at this ⊢; omega
  | tf h => have := h.length_eq; simp at this ⊢; omega
  | ft h => have := h.length_eq; simp at this ⊢; omega
  | tt h => have := h.length_eq; simp at this ⊢; omega
lemma Shape.rep {o a c : W} {v r : List W} {ka kc : Bool} (h : Shape o a c v ka kc r) {S S' : Finset ℕ} (hr : Rep v S)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ho : o.s ∉ S)
    (hS : ∀ x, x ∈ S' ↔ x = o.s ∨ (x ∈ S ∧ (x = a.s → ka = true) ∧ (x = c.s → kc = true))) : Rep r S' := by
  have hov : ((o :: v).map W.s).Nodup := by
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ho ?_, hr.1⟩
    rw [← hr.2]; simpa using hm
  have hvS : ∀ x, x ∈ v.map W.s ↔ x ∈ S := fun x => by rw [← hr.2]; simp
  have hm : ∀ x, x ∈ (o :: v).map W.s ↔ x = o.s ∨ x ∈ S := fun x => by simp only [List.map_cons, List.mem_cons, hvS]
  have haS := (hvS a.s).1 (List.mem_map_of_mem ha)
  have hcS := (hvS c.s).1 (List.mem_map_of_mem hc)
  have hao : a.s ≠ o.s := fun e => ho (e ▸ haS)
  have hco : c.s ≠ o.s := fun e => ho (e ▸ hcS)
  cases h with
  | ff h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hn
    refine ⟨hn.2.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n1 : x ≠ a.s := fun e => hn.1.2 (e ▸ h1)
      have n2 : x ≠ c.s := fun e => hn.2.1 (e ▸ h1)
      rcases hx.1 (Or.inr (Or.inr h1)) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n1, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · rcases hx.2 (Or.inl e) with e' | e' | e'
        · exact absurd (e'.symm.trans e) hao
        · exact absurd (e'.symm.trans e) hco
        · exact e'
      · rcases hx.2 (Or.inr e) with e' | e' | e'
        · exact absurd (f1 e') (by simp)
        · exact absurd (f2 e') (by simp)
        · exact e'
  | tf h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ c.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun _ => rfl, fun e => absurd e n2⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hco (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f2 e'
  | ft h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    simp only [List.map_cons, List.nodup_cons] at hn
    refine ⟨hn.2, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx; simp only [List.map_cons, List.mem_cons] at hx
    rw [List.mem_toFinset, hS]
    constructor
    · intro h1
      have n2 : x ≠ a.s := fun e => hn.1 (e ▸ h1)
      rcases hx.1 (Or.inr h1) with e | e
      · exact Or.inl e
      · exact Or.inr ⟨e, fun e => absurd e n2, fun _ => rfl⟩
    · rintro (e | ⟨e, f1, f2⟩)
      · exact (hx.2 (Or.inl e)).resolve_left fun e' => hao (e'.symm.trans e)
      · exact (hx.2 (Or.inr e)).resolve_left fun e' => by simpa using f1 e'
  | tt h =>
    have hn := (h.map W.s).nodup_iff.2 hov
    refine ⟨hn, Finset.ext fun x => ?_⟩
    have hx := (h.map W.s).mem_iff (a := x)
    rw [hm] at hx
    rw [List.mem_toFinset, hS, hx]; simp
lemma shape_all {o a c : W} {v r : List W} (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) :
    Shape o a c v false false (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s c.s))) ∧
    Shape o a c v true false (r.filter (fun w => !(Nat.beq w.s c.s || Nat.beq w.s c.s))) ∧
    Shape o a c v false true (r.filter (fun w => !(Nat.beq w.s a.s || Nat.beq w.s a.s))) ∧ Shape o a c v true true r := by
  have hnd : (r.map W.s).Nodup := by
    refine (hp.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun w hw => ho w hw, hv⟩
  have har : a ∈ r := hp.symm.subset (by simp [ha])
  have hcr : c ∈ r := hp.symm.subset (by simp [hc])
  refine ⟨.ff ?_, .tf ?_, .ft ?_, .tt hp⟩
  · rw [filter2]
    have h1 := filter_perm hnd har
    have h2 : c ∈ r.filter (fun w => !Nat.beq w.s a.s) := by
      rw [List.mem_filter]; refine ⟨hcr, ?_⟩
      rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
    exact ((filter_perm (hnd.sublist (List.filter_sublist.map _)) h2).cons a).trans (h1.trans hp)
  · rw [filter1]; exact (filter_perm hnd hcr).trans hp
  · rw [filter1]; exact (filter_perm hnd har).trans hp
lemma cnt_two {v : List W} {a c : W} (ha : a ∈ v) (hc : c ∈ v) (hv : (v.map W.s).Nodup) (hac : a.s ≠ c.s) (j : ℕ) :
    fl a j + fl c j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  have h2 : c ∈ v.filter (fun w => !Nat.beq w.s a.s) := by
    rw [List.mem_filter]; refine ⟨hc, ?_⟩
    rw [Bool.eq_false_iff.2 fun h => hac (Nat.eq_of_beq_eq_true h).symm]; rfl
  have h3 := cnt_perm (filter_perm (hv.sublist (List.filter_sublist.map _)) h2) j
  simp only [cnt_cons] at h1 h3; omega
lemma cnt_one {v : List W} {a : W} (ha : a ∈ v) (hv : (v.map W.s).Nodup) (j : ℕ) : fl a j ≤ cnt v j := by
  have h1 := cnt_perm (filter_perm hv ha) j
  simp only [cnt_cons] at h1; omega
lemma opW_s (d : Bool) (a c : W) : (opW d a c).s = op d a.s c.s := by cases d <;> rfl
lemma opW_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) : WOk P (opW d a c) := by
  cases d
  · refine ⟨isPk_or ha.pa hc.pa, isPk_and ha.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a ||| c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.ca j hj h]; simp [op]
      · rw [hc.ca j hj h]; simp [op]
    · have h : (a.b &&& c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.cb j hj h.1, hc.cb j hj h.2, op_self]
  · refine ⟨isPk_and ha.pa, isPk_or ha.pb hc.pb, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
    · have h : (a.a &&& c.a).testBit (5 * j) = true := h
      rw [Nat.testBit_and, Bool.and_eq_true] at h
      rw [opW_s, and_op, ha.ca j hj h.1, hc.ca j hj h.2, op_self]
    · have h : (a.b ||| c.b).testBit (5 * j) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h
      rw [opW_s, and_op]
      rcases h with h | h
      · rw [ha.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
      · rw [hc.cb j hj h]; apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma op_good {l x y : ℕ} (d : Bool) (hx : Good l x) (hy : Good l y) : Good l (op d x y) := by
  refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
  · rw [op_bit, op_bit, hx.1 i j h h1 h2, hy.1 i j h h1 h2]
  · rw [op_bit, op_bit, hx.2 i j h h1 h2, hy.2 i j h h1 h2]
lemma fl_and {P : List ℕ} {a c : W} (ha : WOk P a) : a.c &&& c.c = pk P.length (fun j => fl a j * fl c j) := by
  rw [pk_of (isPk_and (y := c.c) ha.pc)]
  refine pk_congr fun j _ => ?_
  rw [Nat.testBit_and]; unfold fl; cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> rfl
lemma fl_pk {P : List ℕ} {a : W} (ha : WOk P a) : a.c = pk P.length (fl a) := pk_of ha.pc
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma drop_ok {k' t : ℕ} {v : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {i : ℕ} (hr : Rep v S)
    (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S')
    (ha : a ∈ v) (hk : a.s ∉ S')
    (hu : (Nat.land (sp (pos' t) l a.s) (wst (pos' t) l v)).testBit i = true) :
    bif d' then c.s.testBit (NN + i) = false else c.s.testBit i = true := by
  obtain ⟨hli, u1, u2⟩ := uq_of hr ha hu
  obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
  obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
  have hac : c.s ≠ a.s := hb.1.symm
  have hsub := hb.sub.2.2 hw
  rw [Finset.mem_insert] at hsub
  have hg : sepb NN (pos' t) (op d' a.s c.s) i = true := by
    rcases hsub with rfl | h
    · exact hs
    · have := u2 w h (fun e => hk (e ▸ hw))
      rw [this] at hs; simp at hs
  have hcn := u2 c.s hb.sub.2.1 hac
  revert hg hcn u1
  unfold sepb; simp only [op_bit]
  cases pos' t <;> cases d' <;> cases a.s.testBit i <;> cases a.s.testBit (NN + i) <;> cases c.s.testBit i <;>
    cases c.s.testBit (NN + i) <;> simp
end sound
lemma upd_s (sa da sc dc : ℕ) (w : W) : (upd sa da sc dc w).s = w.s := by
  unfold upd; cases Nat.beq w.s sa <;> cases Nat.beq w.s sc <;> rfl
lemma upd_c (sa da sc dc : ℕ) (w : W) : (upd sa da sc dc w).c = w.c := by
  unfold upd; cases Nat.beq w.s sa <;> cases Nat.beq w.s sc <;> rfl
lemma upd_r (sa da sc dc : ℕ) (w : W) : (upd sa da sc dc w).r = w.r := by
  unfold upd; cases Nat.beq w.s sa <;> cases Nat.beq w.s sc <;> rfl
lemma fl_upd (sa da sc dc : ℕ) (w : W) (j : ℕ) : fl (upd sa da sc dc w) j = fl w j := by unfold fl; rw [upd_c]
lemma WOk.upd {P : List ℕ} {w : W} (h : WOk P w) (sa da sc dc : ℕ) : WOk P (upd sa da sc dc w) := by
  unfold L_meta_136266.upd
  cases Nat.beq w.s sa <;> cases Nat.beq w.s sc
  · exact h
  · exact ⟨h.pa, h.pb, h.ec, h.ca, h.cb⟩
  · exact ⟨h.pa, h.pb, h.ec, h.ca, h.cb⟩
  · exact ⟨h.pa, h.pb, h.ec, h.ca, h.cb⟩
lemma map_upd_s (sa da sc dc : ℕ) (v : List W) : (v.map (upd sa da sc dc)).map W.s = v.map W.s := by
  rw [List.map_map]; exact List.map_congr_left fun w _ => upd_s _ _ _ _ w
lemma cnt_upd (sa da sc dc : ℕ) (v : List W) (j : ℕ) : cnt (v.map (upd sa da sc dc)) j = cnt v j := by
  unfold cnt; rw [List.map_map]; congr 1; exact List.map_congr_left fun w _ => fl_upd _ _ _ _ w j
lemma Rep.upd {v : List W} {S : Finset ℕ} (h : Rep v S) (sa da sc dc : ℕ) : Rep (v.map (L_meta_136266.upd sa da sc dc)) S := by
  unfold Rep; rw [map_upd_s]; exact h
lemma rmk_eq (sa : ℕ) (ka : Bool) (da sc : ℕ) (kc : Bool) (dc : ℕ) (v : List W) : ∀ h, rmk sa ka da sc kc dc v h = h ((v.filter (kp sa ka sc kc)).map (upd sa da sc dc)) := by
  induction v with
  | nil => intro h; rfl
  | cons w v ih =>
    intro h
    obtain ⟨ws, wa, wb, wc, wr, wd'⟩ := w
    change (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (rmk sa ka da sc kc dc v (fun r => h (⟨ws, wa, wb, wc, wr, wd'⟩ :: r))) (Bool.rec (motive := fun _ => Bool) (rmk sa ka da sc kc dc v h)
        (st dc fun d => rmk sa ka da sc kc dc v (fun r => h (⟨ws, wa, wb, wc, wr, d⟩ :: r))) kc) (Nat.beq ws sc))
      (Bool.rec (motive := fun _ => Bool) (rmk sa ka da sc kc dc v h) (st da fun d => rmk sa ka da sc kc dc v (fun r => h (⟨ws, wa, wb, wc, wr, d⟩ :: r))) ka) (Nat.beq ws sa) : Bool) = _
    simp only [bR, st_eq, ih]
    rw [List.filter_cons]
    unfold kp
    cases h1 : Nat.beq ws sa <;> cases h2 : Nat.beq ws sc <;> cases ka <;> cases kc <;> simp [upd, h1, h2, wd]
lemma beq_f {x y : ℕ} (h : x ≠ y) : Nat.beq x y = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
lemma beq_t (x : ℕ) : Nat.beq x x = true := Nat.beq_refl x
lemma shape_upd {o a c : W} {v r0 : List W} (da dc : ℕ) (ho : ∀ w ∈ v, w.s ≠ o.s) (hp : r0.Perm (o :: v)) (hv : (v.map W.s).Nodup)
    (ha : a ∈ v) (hc : c ∈ v) (hac : a.s ≠ c.s) (ka kc : Bool) :
    Shape o (upd a.s da c.s dc a) (upd a.s da c.s dc c) (v.map (upd a.s da c.s dc)) ka kc ((r0.filter (kp a.s ka c.s kc)).map (upd a.s da c.s dc)) := by
  set u := upd a.s da c.s dc with hu
  have us : ∀ w, (u w).s = w.s := fun w => upd_s _ _ _ _ w
  have uo : u o = o := by
    rw [hu]; unfold upd; rw [beq_f (ho a ha).symm, beq_f (ho c hc).symm]; rfl
  have hp' : (r0.map u).Perm (o :: v.map u) := by
    have := hp.map u; rw [List.map_cons, uo] at this; exact this
  have hv' : ((v.map u).map W.s).Nodup := by rw [hu, map_upd_s]; exact hv
  have ho' : ∀ w ∈ v.map u, w.s ≠ o.s := by
    intro w hw
    obtain ⟨w0, h0, rfl⟩ := List.mem_map.1 hw
    rw [us]; exact ho w0 h0
  obtain ⟨s1, s2, s3, s4⟩ := shape_all ho' hp' hv' (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) (by rw [us, us]; exact hac)
  simp only [us, List.filter_map] at s1 s2 s3
  have filt : ∀ q : W → Bool, (∀ w, kp a.s ka c.s kc w = q (u w)) → r0.filter (kp a.s ka c.s kc) = r0.filter (q ∘ u) := by
    intro q hq; congr 1; funext w; exact hq w
  cases ka <;> cases kc
  · rw [filt _ fun w => ?_]
    · exact s1
    · simp only [us, kp]; cases Nat.beq w.s a.s <;> cases Nat.beq w.s c.s <;> rfl
  · rw [filt _ fun w => ?_]
    · exact s3
    · simp only [us, kp]; cases Nat.beq w.s a.s <;> cases Nat.beq w.s c.s <;> rfl
  · rw [filt _ fun w => ?_]
    · exact s2
    · simp only [us, kp]
      by_cases h1 : w.s = a.s
      · rw [h1, beq_t, beq_f hac]; rfl
      · rw [beq_f h1]; cases Nat.beq w.s c.s <;> rfl
  · have : r0.filter (kp a.s true c.s true) = r0 := by
      rw [List.filter_eq_self]; intro w _
      unfold kp; cases Nat.beq w.s a.s <;> cases Nat.beq w.s c.s <;> rfl
    rw [this]; exact s4
lemma num1 {b cv cr fa fc fo ea ec da dc : ℕ} {ka kc : Bool} (hfa : fa ≤ 1) (hfc : fc ≤ 1) (hfo : fo ≤ 1) (h2 : fa = 1 → fc = 1 → fo = 1) (h3 : fo = 1 → fa = 1 ∨ fc = 1)
    (he : ea + ec + max fa (max fc fo) ≤ 1) (hb : b ≤ 15) (hcv : cv ≤ b) (hcnt : cr + (bif ka then 0 else fa) + (bif kc then 0 else fc) = fo + cv)
    (hd : (kdOf fo (ea + (fc - fc * fo)) (ec + (fa - fa * fo))).del (if ka then 0 else da) (if kc then 0 else dc) + cr ≤ b) :
    (fo ≤ 16 + b - cv + fa * fc ∧ 16 ≤ 16 + b - cv + fa * fc - fo ∧ 16 + b - cv + fa * fc - fo < 32 ∧ ea + ec ≤ 16 + b - cv + fa * fc - fo ∧
      16 ≤ 16 + b - cv + fa * fc - fo - (ea + ec) ∧ 16 + b - cv + fa * fc - fo - (ea + ec) < 32) ∧
    (bif ka then fa else (fo + (ec + (fa - fa * fo))) * da) ≤ 16 + b - cv + fa * fc - fo - (ea + ec) ∧
    (bif kc then fc else (fo + (ea + (fc - fc * fo))) * dc) ≤ 16 + b - cv + fa * fc - fo - (ea + ec) - (bif ka then fa else (fo + (ec + (fa - fa * fo))) * da) ∧
    16 + b - cv + fa * fc - fo - (ea + ec) - (bif ka then fa else (fo + (ec + (fa - fa * fo))) * da) - (bif kc then fc else (fo + (ea + (fc - fc * fo))) * dc) =
      16 + (b - (kdOf fo (ea + (fc - fc * fo)) (ec + (fa - fa * fo))).del (if ka then 0 else da) (if kc then 0 else dc)) - cr := by
  have hea : ea ≤ 1 := by omega
  have hec : ec ≤ 1 := by omega
  interval_cases fa <;> interval_cases fc <;> interval_cases fo <;> simp at h2 h3 he <;> interval_cases ea <;> interval_cases ec <;> simp at he <;>
    cases ka <;> cases kc <;> simp [kdOf, Kd.del] at hd hcnt ⊢ <;> omega
lemma num2 {fa fc fo ea ec da dc : ℕ} {ka kc : Bool} (hfa : fa ≤ 1) (hfc : fc ≤ 1) (hfo : fo ≤ 1) (h2 : fa = 1 → fc = 1 → fo = 1)
    (he : ea + ec + max fa (max fc fo) ≤ 1) :
    (ea + (fc - fc * fo) ≤ 1 ∧ ec + (fa - fa * fo) ≤ 1 ∧ fo + (ea + (fc - fc * fo)) + (ec + (fa - fa * fo)) ≤ 1) ∧
    (1 - fo - (ea + (fc - fc * fo)) - (ec + (fa - fa * fo))) + (bif ka then 0 else ((1 - fo - (ea + (fc - fc * fo)) - (ec + (fa - fa * fo))) + (ea + (fc - fc * fo))) * da) +
      (bif kc then 0 else ((1 - fo - (ea + (fc - fc * fo)) - (ec + (fa - fa * fo))) + (ec + (fa - fa * fo))) * dc) =
      (kdOf fo (ea + (fc - fc * fo)) (ec + (fa - fa * fo))).out (if ka then 0 else da) (if kc then 0 else dc) ∧
    (fo + (ec + (fa - fa * fo))) * da = (kdOf fo (ea + (fc - fc * fo)) (ec + (fa - fa * fo))).kpa da ∧
    (fo + (ea + (fc - fc * fo))) * dc = (kdOf fo (ea + (fc - fc * fo)) (ec + (fa - fa * fo))).kpc dc := by
  have hea : ea ≤ 1 := by omega
  have hec : ec ≤ 1 := by omega
  interval_cases fa <;> interval_cases fc <;> interval_cases fo <;> simp at h2 he <;> interval_cases ea <;> interval_cases ec <;> simp at he <;>
    cases ka <;> cases kc <;> simp [kdOf, Kd.out, Kd.kpa, Kd.kpc]
lemma opW_flags {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) (j : ℕ) :
    (fl a j = 1 → fl c j = 1 → fl (opW d a c) j = 1) ∧ (fl (opW d a c) j = 1 → fl a j = 1 ∨ fl c j = 1) := by
  unfold fl
  rw [ha.ec, hc.ec]
  cases d <;> simp only [opW, cond_true, cond_false, Nat.testBit_or, Nat.testBit_and] <;>
    cases a.a.testBit (5 * j) <;> cases a.b.testBit (5 * j) <;> cases c.a.testBit (5 * j) <;> cases c.b.testBit (5 * j) <;> simp
lemma pass_ok {P : List ℕ} {a c : W} (d : Bool) (ha : WOk P a) (hc : WOk P c) {j : ℕ} (hj : j < P.length) (h1 : fl c j = 1) (h0 : fl (opW d a c) j = 0) :
    op d a.s c.s &&& P.getD j 0 = a.s &&& P.getD j 0 := by
  have e1 : c.c.testBit (5 * j) = true := by unfold fl at h1; cases h : c.c.testBit (5 * j) <;> simp_all
  have e0 : (opW d a c).c.testBit (5 * j) = false := by unfold fl at h0; cases h : (opW d a c).c.testBit (5 * j) <;> simp_all
  rw [hc.ec, Nat.testBit_or, Bool.or_eq_true] at e1
  cases d
  · simp only [opW, cond_false, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at e0
    have hb := e1.resolve_left (by simp [e0.1.2])
    rw [and_op, hc.cb j hj hb]
    apply Nat.eq_of_testBit_eq; intro i; simp [op]
  · simp only [opW, cond_true, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_false_iff] at e0
    have hb := e1.resolve_right (by simp [e0.2.2])
    rw [and_op, hc.ca j hj hb]
    apply Nat.eq_of_testBit_eq; intro i; simp [op]
lemma opW_symm (d : Bool) (a c : W) : (opW d a c).c = (opW d c a).c := by
  cases d
  · change (a.a ||| c.a) ||| (a.b &&& c.b) = (c.a ||| a.a) ||| (c.b &&& a.b); rw [Nat.or_comm a.a, Nat.and_comm a.b]
  · change (a.a &&& c.a) ||| (a.b ||| c.b) = (c.a &&& a.a) ||| (c.b ||| a.b); rw [Nat.and_comm a.a, Nat.or_comm a.b]
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma bi_st {k k' t z : ℕ} {v r : List W} {S S' : Finset ℕ} {d' : Bool} {a c : W} {ka kc : Bool} {eA eC w fA fC fN dn : ℕ}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hb : Bi R d' a.s c.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v) (hka : ka = decide (a.s ∈ S')) (hkc : kc = decide (c.s ∈ S'))
    (hEA : isPk P.length eA) (hEC : isPk P.length eC)
    (he : ∀ j < P.length, fb eA j + fb eC j + max (fl a j) (max (fl c j) (fl (opW d' a c) j)) ≤ 1)
    (hAo : ∀ j < P.length, fb eA j = 1 → op d' a.s c.s &&& P.getD j 0 = a.s &&& P.getD j 0)
    (hCo : ∀ j < P.length, fb eC j = 1 → op d' a.s c.s &&& P.getD j 0 = c.s &&& P.getD j 0)
    (hw : w = (opW d' a c).c) (hfA : fA = fAo eA w c.c) (hfC : fC = fAo eC w a.c) (hfN : fN = fNo (Nat.shiftRight g 4) w fA fC)
    (hdn : dn = fN + (bif ka then 0 else Nat.land (MU (fN + fA)) a.d) + (bif kc then 0 else Nat.land (MU (fN + fC)) c.d))
    (hsh : Shape (wd (opW d' a c) dn) (upd a.s (Nat.land (MU (w + fC)) a.d) c.s (Nat.land (MU (w + fA)) c.d) a)
      (upd a.s (Nat.land (MU (w + fC)) a.d) c.s (Nat.land (MU (w + fA)) c.d) c)
      (v.map (upd a.s (Nat.land (MU (w + fC)) a.d) c.s (Nat.land (MU (w + fA)) c.d))) ka kc r) :
    StOk P T l k (z + (a.c &&& c.c) - w - (eA + eC) - (bif ka then a.c else Nat.land (MU (w + fC)) a.d) -
      (bif kc then c.c else Nat.land (MU (w + fA)) c.d)) r S' ∧
    Nat.beq (Nat.land (z + (a.c &&& c.c) - w) g) g = true ∧ Nat.beq (Nat.land (z + (a.c &&& c.c) - w - (eA + eC)) g) g = true := by
  obtain ⟨b, D, hb15, hacc, hdv, hsum, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hacc hm (by omega)
  have hab : a.s ≠ c.s := hb.1
  have hfr := hb.fresh hl hm.2
  have hfS : (opW d' a c).s ∉ S := by rw [opW_s]; exact fun h => hfr (sub_C _ _ (by simpa using h))
  have hfS' : op d' a.s c.s ∉ S := by rw [← opW_s]; exact hfS
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have haS : a.s ∈ S := hs.rep.mem.2 ⟨a, ha, rfl⟩
  have hcS : c.s ∈ S := hs.rep.mem.2 ⟨c, hc, rfl⟩
  set u := upd a.s (Nat.land (MU (w + fC)) a.d) c.s (Nat.land (MU (w + fA)) c.d) with hu
  set N := P.length with hN
  have us : ∀ x, (u x).s = x.s := fun x => upd_s _ _ _ _ x
  have f1 : ∀ j, fl a j ≤ 1 := fl_le a
  have f2 : ∀ j, fl c j ≤ 1 := fl_le c
  have f3 : ∀ j, fl (opW d' a c) j ≤ 1 := fl_le _
  have f4 := opW_flags (P := P) d' wa wc
  let FA : ℕ → ℕ := fun j => fb eA j + (fl c j - fl c j * fl (opW d' a c) j)
  let FC : ℕ → ℕ := fun j => fb eC j + (fl a j - fl a j * fl (opW d' a c) j)
  let FN : ℕ → ℕ := fun j => 1 - fl (opW d' a c) j - FA j - FC j
  have n2 : ∀ j < N, _ := fun j hj => num2 (da := D j a.s) (dc := D j c.s) (ka := ka) (kc := kc) (f1 j) (f2 j) (f3 j) (f4 j).1 (he j hj)
  have pw : w = pk N (fl (opW d' a c)) := by rw [hw]; exact fl_pk wo
  have pa : a.c = pk N (fl a) := fl_pk wa
  have pc : c.c = pk N (fl c) := fl_pk wc
  have peA : eA = pk N (fb eA) := fb_pk hEA
  have peC : eC = pk N (fb eC) := fb_pk hEC
  have mulle : ∀ x y : ℕ, y ≤ 1 → x * y ≤ x := fun x y h => by
    calc x * y ≤ x * 1 := Nat.mul_le_mul_left _ h
      _ = x := mul_one x
  have pfA : fA = pk N FA := by
    rw [hfA]
    change eA + (c.c - (c.c &&& w)) = _
    rw [hw, fl_and wc]
    conv_lhs => rw [peA, pc]
    rw [pk_sub fun j _ => mulle _ _ (f3 j), pk_add]
  have pfC : fC = pk N FC := by
    rw [hfC]
    change eC + (a.c - (a.c &&& w)) = _
    rw [hw, fl_and wa]
    conv_lhs => rw [peC, pa]
    rw [pk_sub fun j _ => mulle _ _ (f3 j), pk_add]
  have pfN : fN = pk N FN := by
    rw [hfN, X.hg]
    change Nat.shiftRight (pk P.length fun _ => 16) 4 - w - fA - fC = _
    rw [shr4, pw, pfA, pfC, pk_sub, pk_sub, pk_sub]
    · intro j hj; obtain ⟨⟨q1, q2, q3⟩, _⟩ := n2 j hj; simp only [FA, FC]; omega
    · intro j hj; obtain ⟨⟨q1, q2, q3⟩, _⟩ := n2 j hj; simp only [FA]; omega
    · intro j hj; exact f3 j
  have hDb : ∀ j < N, D j a.s + D j c.s ≤ 19 := by
    intro j hj
    have h1 := hsum j hj
    have h2 : ∑ s ∈ ({a.s, c.s} : Finset ℕ), D j s ≤ ∑ s ∈ S, D j s :=
      Finset.sum_le_sum_of_subset fun x hx => by simp at hx; rcases hx with rfl | rfl; exacts [haS, hcS]
    rw [Finset.sum_pair hab] at h2; omega
  have land : ∀ {x : ℕ} {f : ℕ → ℕ} {y : W}, x = pk N f → (∀ j < N, f j ≤ 1) → y ∈ v → (y = a ∨ y = c) →
      Nat.land (MU x) y.d = pk N (fun j => f j * D j y.s) := by
    intro x f y hx hf hy hyac
    rw [hx, hdv y hy]
    refine MU_land hf fun j hj => ?_
    have := hDb j hj
    rcases hyac with rfl | rfl <;> omega
  have lsC : Nat.land (MU (w + fC)) a.d = pk N (fun j => (fl (opW d' a c) j + FC j) * D j a.s) :=
    land (by rw [pw, pfC, pk_add]) (fun j hj => by obtain ⟨⟨q1, q2, q3⟩, _⟩ := n2 j hj; simp only [FC]; omega) ha (Or.inl rfl)
  have lsA : Nat.land (MU (w + fA)) c.d = pk N (fun j => (fl (opW d' a c) j + FA j) * D j c.s) :=
    land (by rw [pw, pfA, pk_add]) (fun j hj => by obtain ⟨⟨q1, q2, q3⟩, _⟩ := n2 j hj; simp only [FA]; omega) hc (Or.inr rfl)
  have llA : Nat.land (MU (fN + fA)) a.d = pk N (fun j => (FN j + FA j) * D j a.s) :=
    land (by rw [pfN, pfA, pk_add]) (fun j hj => by obtain ⟨⟨q1, q2, q3⟩, _⟩ := n2 j hj; simp only [FN, FA, FC]; omega) ha (Or.inl rfl)
  have llC : Nat.land (MU (fN + fC)) c.d = pk N (fun j => (FN j + FC j) * D j c.s) :=
    land (by rw [pfN, pfC, pk_add]) (fun j hj => by obtain ⟨⟨q1, q2, q3⟩, _⟩ := n2 j hj; simp only [FN, FA, FC]; omega) hc (Or.inr rfl)
  let κ : ℕ → Kd := fun j => kdOf (fl (opW d' a c) j) (FA j) (FC j)
  let D' : ℕ → ℕ → ℕ := fun j s => if s = op d' a.s c.s then (κ j).out (if ka then 0 else D j a.s) (if kc then 0 else D j c.s)
    else if s = a.s then (κ j).kpa (D j a.s) else if s = c.s then (κ j).kpc (D j c.s) else D j s
  have hao : a.s ≠ op d' a.s c.s := fun e => hfS' (e ▸ haS)
  have hco : c.s ≠ op d' a.s c.s := fun e => hfS' (e ▸ hcS)
  have kaif : ∀ x : ℕ, (if a.s ∈ S' then 0 else x) = if ka then 0 else x := fun x => by
    by_cases h : a.s ∈ S'
    · have e : ka = true := by rw [hka]; exact decide_eq_true h
      rw [e, ite_eq_left h]; rfl
    · have e : ka = false := by rw [hka]; exact decide_eq_false h
      rw [e, ite_eq_right h]; rfl
  have kcif : ∀ x : ℕ, (if c.s ∈ S' then 0 else x) = if kc then 0 else x := fun x => by
    by_cases h : c.s ∈ S'
    · have e : kc = true := by rw [hkc]; exact decide_eq_true h
      rw [e, ite_eq_left h]; rfl
    · have e : kc = false := by rw [hkc]; exact decide_eq_false h
      rw [e, ite_eq_right h]; rfl
  have hDS : ∀ j, DStep (κ j) (D j) (D' j) (op d' a.s c.s) a.s c.s S' := by
    intro j
    refine ⟨?_, fun _ => ?_, fun _ => ?_, fun x _ h1 h2 h3 => ?_⟩
    · simp only [D', ite_true]; rw [kaif, kcif]
    · simp only [D', if_neg hao, if_true]; exact le_rfl
    · simp only [D', if_neg hco, if_neg hab.symm, if_true]; exact le_rfl
    · simp only [D', if_neg h1, if_neg h2, if_neg h3]; exact le_rfl
  have hκ : ∀ j < N, (κ j).ok (P.getD j 0) d' a.s c.s := by
    intro j hj
    have h0 := he j hj
    simp only [κ, kdOf]
    split_ifs with q1 q2 q3
    · refine (?_ : Cst (P.getD j 0) (op d' a.s c.s))
      rw [← opW_s]
      exact wo.cst hj (fb_one.1 q1)
    · refine (?_ : op d' a.s c.s &&& P.getD j 0 = a.s &&& P.getD j 0)
      have q0 : fl (opW d' a c) j = 0 := by have := f3 j; omega
      by_cases h1 : fb eA j = 1
      · exact hAo j hj h1
      · refine pass_ok d' wa wc hj ?_ q0
        have := fb_le eA j; have := f2 j
        simp only [FA, q0] at q2; omega
    · refine (?_ : op d' a.s c.s &&& P.getD j 0 = c.s &&& P.getD j 0)
      have q0 : fl (opW d' a c) j = 0 := by have := f3 j; omega
      by_cases h1 : fb eC j = 1
      · exact hCo j hj h1
      · have q0' : fl (opW d' c a) j = 0 := by rw [← q0]; unfold fl; rw [opW_symm]
        rw [op_comm]
        refine pass_ok d' wc wa hj ?_ q0'
        have := fb_le eC j; have := f1 j
        simp only [FC, q0] at q3; omega
    · trivial
  have hA : ∀ j < N, (κ j).del (if ka then 0 else D j a.s) (if kc then 0 else D j c.s) + (S'.filter (Cst (P.getD j 0))).card ≤ b j ∧
      Acc (P.getD j 0) T k (b j - (κ j).del (if ka then 0 else D j a.s) (if kc then 0 else D j c.s)) (D' j) S' := by
    intro j hj
    obtain ⟨p1, p2, p3⟩ := X.hP j hj
    have := (hacc j hj).bi p1 p2 p3 hb hm hl hk (κ j) (hκ j hj) (hDS j)
    simp only [kaif, kcif] at this
    exact this
  have hrep' : Rep (v.map u) S := hs.rep.upd _ _ _ _
  have hrep : Rep r S' := by
    refine hsh.rep hrep' (List.mem_map_of_mem ha) (List.mem_map_of_mem hc) (by rw [us, us]; exact hab) hfS fun x => ?_
    rw [us, us]
    obtain ⟨_, U, e1, e2, _⟩ := hb
    change x ∈ S' ↔ x = (opW d' a c).s ∨ _
    rw [opW_s, e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_, ?_⟩
        · rintro rfl; rw [hka, e2]; simp [h]
        · rintro rfl; rw [hkc, e2]; simp [h]
    · rintro (h | ⟨h, g1, g2⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · have := g1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · have := g2 h; rw [hkc, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hmem : ∀ x ∈ r, x = wd (opW d' a c) dn ∨ ∃ y ∈ v, x = u y := fun x hx => by
    rcases hsh.mem hx with h | h
    · exact Or.inl h
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h; exact Or.inr ⟨y, hy, rfl⟩
  have hwok : ∀ x ∈ r, WOk P x := fun x hx => by
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · exact ⟨wo.pa, wo.pb, wo.ec, wo.ca, wo.cb⟩
    · exact (hs.wok y hy).upd _ _ _ _
  have hgood : ∀ x ∈ r, Good l x.s := fun x hx => by
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · change Good l (opW d' a c).s
      rw [opW_s]; exact op_good _ (hs.good a ha) (hs.good c hc)
    · rw [us]; exact hs.good y hy
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) + (bif kc then 0 else fl c j) = fl (opW d' a c) j + cnt v j := by
    intro j
    have := hsh.cnt j
    rw [fl_upd, fl_upd, cnt_upd] at this
    exact this
  have n1 : ∀ j < N, _ := fun j hj => num1 (b := b j) (cv := cnt v j) (cr := cnt r j) (da := D j a.s) (dc := D j c.s) (ka := ka) (kc := kc)
    (f1 j) (f2 j) (f3 j) (f4 j).1 (f4 j).2 (he j hj) (hb15 j hj) (hle j hj) (hcnt j) (by
      have h1 := (hA j hj).1
      have h2 := cnt_card hrep hwok hj
      exact (Nat.add_le_add_left h2 _).trans h1)
  have e1 : z + (a.c &&& c.c) - w = pk N (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j) := by
    rw [hz, fl_and wa, pw, pk_add, pk_sub]
    intro j hj; exact (n1 j hj).1.1
  have e2 : z + (a.c &&& c.c) - w - (eA + eC) = pk N (fun j => 16 + b j - cnt v j + fl a j * fl c j - fl (opW d' a c) j - (fb eA j + fb eC j)) := by
    rw [e1]
    conv_lhs => rw [peA, peC]
    rw [pk_add, pk_sub]
    intro j hj; exact (n1 j hj).1.2.2.2.1
  refine ⟨⟨hrep, hwok, hgood, _, D', fun j hj => ?_, fun j hj => (hA j hj).2, ?_, fun j hj => ?_, ?_⟩, ?_, ?_⟩
  · have := hb15 j hj; omega
  · intro x hx
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · change dn = pk N (fun j => D' j (opW d' a c).s)
      rw [hdn, pfN]
      have eA' : (bif ka then 0 else Nat.land (MU (fN + fA)) a.d) = pk N (fun j => bif ka then 0 else (FN j + FA j) * D j a.s) := by
        cases ka
        · exact llA
        · simp [pk]
      have eC' : (bif kc then 0 else Nat.land (MU (fN + fC)) c.d) = pk N (fun j => bif kc then 0 else (FN j + FC j) * D j c.s) := by
        cases kc
        · exact llC
        · simp [pk]
      rw [← pfN, eA', eC', pfN, pk_add, pk_add]
      refine pk_congr fun j hj => ?_
      obtain ⟨_, q, _, _⟩ := n2 j hj
      simp only [D', opW_s, if_true]
      exact q
    · by_cases h1 : y.s = a.s
      · have hya := hs.rep.inj hy ha h1
        subst hya
        have : u y = wd y (Nat.land (MU (w + fC)) y.d) := by rw [hu]; unfold upd; rw [beq_t]; rfl
        rw [this]
        change Nat.land (MU (w + fC)) y.d = pk N (fun j => D' j y.s)
        rw [lsC]
        refine pk_congr fun j hj => ?_
        simp only [D', if_neg hao, if_true]
        exact (n2 j hj).2.2.1
      · by_cases h2 : y.s = c.s
        · have hyc := hs.rep.inj hy hc h2
          subst hyc
          have : u y = wd y (Nat.land (MU (w + fA)) y.d) := by rw [hu]; unfold upd; rw [beq_f h1, beq_t]; rfl
          rw [this]
          change Nat.land (MU (w + fA)) y.d = pk N (fun j => D' j y.s)
          rw [lsA]
          refine pk_congr fun j hj => ?_
          simp only [D', if_neg hco, if_neg hab.symm, if_true]
          exact (n2 j hj).2.2.2
        · have : u y = y := by rw [hu]; unfold upd; rw [beq_f h1, beq_f h2]; rfl
          rw [this, hdv y hy]
          refine pk_congr fun j hj => ?_
          have h3 : y.s ≠ op d' a.s c.s := fun e => hfS' (e ▸ hs.rep.mem.2 ⟨y, hy, rfl⟩)
          simp only [D', if_neg h3, if_neg h1, if_neg h2]
  · have h1 := hsum j hj
    have h2 := (hDS j).sum_le hb hfS'
    omega
  · rw [e2]
    have ea : (bif ka then a.c else Nat.land (MU (w + fC)) a.d) = pk N (fun j => bif ka then fl a j else (fl (opW d' a c) j + FC j) * D j a.s) := by
      cases ka
      · exact lsC
      · exact pa
    have ec : (bif kc then c.c else Nat.land (MU (w + fA)) c.d) = pk N (fun j => bif kc then fl c j else (fl (opW d' a c) j + FA j) * D j c.s) := by
      cases kc
      · exact lsA
      · exact pc
    rw [ea, ec, pk_sub, pk_sub]
    · exact pk_congr fun j hj => (n1 j hj).2.2.2
    · intro j hj; exact (n1 j hj).2.2.1
    · intro j hj; exact (n1 j hj).2.1
  · rw [e1, nl, X.hg, ← hN, pk_guard]; · simp
    intro j hj; exact ⟨(n1 j hj).1.2.1, (n1 j hj).1.2.2.1⟩
  · rw [e2, nl, X.hg, ← hN, pk_guard]; · simp
    intro j hj; exact ⟨(n1 j hj).1.2.2.2.2.1, (n1 j hj).1.2.2.2.2.2⟩
end sound
lemma upd_irrel {sa sc da dc da' dc' : ℕ} {ka kc : Bool} (h1 : ka = false ∨ da = da') (h2 : kc = false ∨ dc = dc') (v : List W) :
    (v.filter (kp sa ka sc kc)).map (upd sa da sc dc) = (v.filter (kp sa ka sc kc)).map (upd sa da' sc dc') := by
  refine List.map_congr_left fun w hw => ?_
  have hk := (List.mem_filter.1 hw).2
  unfold kp at hk; unfold upd
  cases e1 : Nat.beq w.s sa with
  | true =>
    rw [e1] at hk; simp only [Bool.cond_true] at hk ⊢
    rcases h1 with h | h
    · rw [h] at hk; simp at hk
    · rw [h]
  | false =>
    rw [e1] at hk; simp only [Bool.cond_false] at hk ⊢
    cases e2 : Nat.beq w.s sc with
    | true =>
      rw [e2] at hk; simp only [Bool.cond_true] at hk ⊢
      rcases h2 with h | h
      · rw [h] at hk; simp at hk
      · rw [h]
    | false => rfl
lemma put_eq {m : ℕ} {o : W} {v : List W} {d : ℕ} (ho : Nat.lor o.a o.b = o.c) (hr : o.r = 0) (h0 : o.s ≠ 0) (h1 : o.s ≠ m) (h : List W → Bool) :
    put m o.s o.a o.b v d h = ins (wd o d) v h := by
  simp only [put, st_eq, beq_f h0, beq_f h1, ho]
  rw [← hr]; rfl
lemma mid_false {f : ℕ → List W → Bool} {m g np e n z : ℕ} {v : List W} {a c : W} {oa oc ka kc kb : Bool} {s x y w eA eC : ℕ}
    (hw : w = Nat.lor x y) (heA : eA = zfl np (Nat.xor a.s s) (Nat.sub (Nat.shiftRight g 4) (Nat.lor (Nat.lor a.c c.c) w)))
    (heC : eC = zfl np (Nat.xor c.s s) (Nat.sub (Nat.sub (Nat.shiftRight g 4) (Nat.lor (Nat.lor a.c c.c) w)) eA))
    (h : mid f m g np e n z v a c oa oc ka kc kb s x y = false)
    (g1 : Nat.beq (Nat.land (z + (a.c &&& c.c) - w) g) g = true) (g2 : Nat.beq (Nat.land (z + (a.c &&& c.c) - w - (eA + eC)) g) g = true) :
    kids (child f g) e n (z + (a.c &&& c.c) - w - (eA + eC)) (Nat.shiftRight g 4) w (fAo eA w c.c) (fAo eC w a.c) a c oa oc ka kc kb (put m s x y v) = false := by
  simp only [mid, st_eq, bR, ← hw, ← heA, ← heC] at h
  have g1' : Nat.beq (Nat.land (Nat.sub (Nat.add z (Nat.land a.c c.c)) w) g) g = true := g1
  have g2' : Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.add z (Nat.land a.c c.c)) w) (Nat.add eA eC)) g) g = true := g2
  rw [g1', g2', Bool.cond_true, Bool.cond_true] at h
  exact h
lemma kids_false {ch : Bool → ((List W → Bool) → Bool) → ℕ → Bool} {e n z u w fA fC fN : ℕ} {a c : W} {oa oc ka kc kb : Bool} {mk : ℕ → (List W → Bool) → Bool}
    (hN : fN = fNo u w fA fC) (h : kids ch e n z u w fA fC a c oa oc ka kc kb mk = false) :
    (oa = true → oc = true → ch false (fun h => mk (fN + Nat.land (MU (fN + fA)) a.d + Nat.land (MU (fN + fC)) c.d) (fun r => rmk a.s false 0 c.s false 0 r h))
      (z - Nat.land (MU (w + fC)) a.d - Nat.land (MU (w + fA)) c.d) = false) ∧
    (oa = true → n + 1 ≤ e → ch kc (fun h => mk (fN + Nat.land (MU (fN + fA)) a.d) (fun r => rmk a.s false 0 c.s true (Nat.land (MU (w + fA)) c.d) r h))
      (z - Nat.land (MU (w + fC)) a.d - c.c) = false) ∧
    (oc = true → n + 1 ≤ e → ch ka (fun h => mk (fN + Nat.land (MU (fN + fC)) c.d) (fun r => rmk a.s true (Nat.land (MU (w + fC)) a.d) c.s false 0 r h))
      (z - a.c - Nat.land (MU (w + fA)) c.d) = false) ∧
    (n + 2 ≤ e → ch kb (fun h => mk fN (fun r => rmkB a.s (Nat.land (MU (w + fC)) a.d) c.s (Nat.land (MU (w + fA)) c.d) (a.d + c.d) r h))
      (z - a.c - c.c) = false) := by
  subst hN
  simp only [kids, bR] at h
  have b1 : n + 1 ≤ e → Nat.ble (Nat.succ n) e = true := fun h => Nat.ble_eq_true_of_le h
  have b2 : n + 2 ≤ e → Nat.ble (Nat.succ (Nat.succ n)) e = true := fun h => Nat.ble_eq_true_of_le h
  have key : ∀ {p q : Bool}, (bif p then true else q) = false → p = false ∧ q = false := fun {p q} h => by cases p <;> simp_all
  obtain ⟨h1, h2⟩ := key h
  obtain ⟨h3, h4⟩ := key h2
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_, fun q => ?_⟩
  · rw [p, q] at h1; exact h1
  · rw [b1 q, Bool.cond_true] at h3
    have := (key h3).2; rw [p] at this; exact this
  · rw [b1 q, Bool.cond_true] at h3
    have := (key h3).1; rw [p] at this; exact this
  · rw [b2 q] at h4; exact h4
lemma nc_spec {P : List ℕ} {a c o : W} {g w : ℕ} (hg : g = pk P.length (fun _ => 16)) (ha : WOk P a) (hc : WOk P c) (ho : WOk P o) (hw : w = o.c) :
    Nat.sub (Nat.shiftRight g 4) (Nat.lor (Nat.lor a.c c.c) w) = pk P.length (fun j => 1 - max (fl a j) (max (fl c j) (fl o j))) := by
  have hx : isPk P.length ((a.c ||| c.c) ||| w) := by rw [hw]; exact isPk_or (isPk_or ha.pc hc.pc) ho.pc
  have e : (a.c ||| c.c) ||| w = pk P.length (fun j => max (fl a j) (max (fl c j) (fl o j))) := by
    rw [pk_of hx]
    refine pk_congr fun j _ => ?_
    rw [hw, Nat.testBit_or, Nat.testBit_or]; unfold fl
    cases a.c.testBit (5 * j) <;> cases c.c.testBit (5 * j) <;> cases o.c.testBit (5 * j) <;> rfl
  change Nat.shiftRight g 4 - ((a.c ||| c.c) ||| w) = _
  rw [hg, shr4, e, pk_sub]
  intro j _
  have := fl_le a j; have := fl_le c j; have := fl_le o j; omega
lemma zfl_isPk {n np q nc : ℕ} (h : isPk n nc) : isPk n (zfl np q nc) := by
  unfold zfl zflG
  change isPk n (_ &&& nc)
  rw [Nat.and_comm]; exact isPk_and h
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma zfl_eq {q nc j : ℕ} {a o : ℕ} (hj : j < P.length) (hq : q = a ^^^ o) (h : fb (zfl np q nc) j = 1) : o &&& P.getD j 0 = a &&& P.getD j 0 := by
  obtain ⟨f, f1, f2, f3⟩ := X.hnp
  obtain ⟨h16, h0, _⟩ := zfl_spec f1 f2 (by decide) (fb_one.1 h)
  have h1 : q &&& P.getD j 0 = 0 := by
    rw [← f3 j hj h16, Nat.and_comm (P.getD j 0), ← Nat.and_assoc, h0, Nat.zero_and]
  subst hq
  apply Nat.eq_of_testBit_eq; intro i
  have := congrArg (fun x => x.testBit i) h1
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at this ⊢
  revert this
  cases a.testBit i <;> cases o.testBit i <;> cases (P.getD j 0).testBit i <;> simp
lemma gate_sound {f : ℕ → List W → Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a c : W} {d' : Bool} {oa oc ka kc kb : Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' a.s c.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hc : c ∈ v)
    (hoa : a.s ∉ S' → oa = true) (hoc : c.s ∉ S' → oc = true) (hka : a.s ∈ S' → c.s ∉ S' → ka = false) (hkc : c.s ∈ S' → a.s ∉ S' → kc = false)
    (hkb : a.s ∈ S' → c.s ∈ S' → kb = false)
    (hp : mid f m g np e (Nat.pred n) z v a c oa oc ka kc kb (opW d' a c).s (opW d' a c).a (opW d' a c).b = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' a.s c.s ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have wa := hs.wok a ha; have wc := hs.wok c hc
  have wo := opW_ok d' wa wc
  have hosS : ∀ w ∈ v, w.s ≠ (opW d' a c).s := fun w hw e => hfr (by
    rw [← opW_s, ← e]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  have ho0 : (opW d' a c).s ≠ 0 := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have ho1 : (opW d' a c).s ≠ m := fun e => hfr (by rw [← opW_s, e]; simp [C])
  have hab : a.s ≠ c.s := hb.1
  have ec : Nat.lor (opW d' a c).a (opW d' a c).b = (opW d' a c).c := by cases d' <;> rfl
  have er : (opW d' a c).r = 0 := by cases d' <;> rfl
  obtain ⟨w, hw⟩ : ∃ w, w = Nat.lor (opW d' a c).a (opW d' a c).b := ⟨_, rfl⟩
  have hw' : w = (opW d' a c).c := hw.trans ec
  obtain ⟨nc, hnc⟩ : ∃ nc, nc = Nat.sub (Nat.shiftRight g 4) (Nat.lor (Nat.lor a.c c.c) w) := ⟨_, rfl⟩
  have pnc : nc = pk P.length (fun j => 1 - max (fl a j) (max (fl c j) (fl (opW d' a c) j))) := by rw [hnc]; exact nc_spec X.hg wa wc wo hw'
  have hncP : isPk P.length nc := by rw [pnc]; exact pk_isPk fun j _ => by omega
  have fbnc : ∀ j < P.length, fb nc j = 1 - max (fl a j) (max (fl c j) (fl (opW d' a c) j)) := fun j hj => by
    rw [pnc]; exact fb_of_pk (fun j _ => by omega) hj
  obtain ⟨eA, heA⟩ : ∃ eA, eA = zfl np (Nat.xor a.s (opW d' a c).s) nc := ⟨_, rfl⟩
  have hEA : isPk P.length eA := by rw [heA]; exact zfl_isPk hncP
  have zle : ∀ {q x j : ℕ}, fb (zfl np q x) j ≤ fb x j := by
    intro q x j
    unfold fb zfl zflG
    change ((_ &&& x).testBit (5 * j)).toNat ≤ _
    rw [Nat.testBit_and]
    cases x.testBit (5 * j) <;> simp
    cases Nat.testBit _ _ <;> simp
  have fbA : ∀ j < P.length, fb eA j ≤ 1 - max (fl a j) (max (fl c j) (fl (opW d' a c) j)) := fun j hj => by
    rw [← fbnc j hj, heA]; exact zle
  have pnc2 : nc - eA = pk P.length (fun j => fb nc j - fb eA j) := by
    conv_lhs => rw [fb_pk hncP, fb_pk hEA]
    exact pk_sub fun j hj => by rw [fbnc j hj]; exact fbA j hj
  obtain ⟨eC, heC⟩ : ∃ eC, eC = zfl np (Nat.xor c.s (opW d' a c).s) (Nat.sub nc eA) := ⟨_, rfl⟩
  have hnc2 : isPk P.length (Nat.sub nc eA) := by
    change isPk P.length (nc - eA); rw [pnc2]; exact pk_isPk fun j _ => by have := fb_le nc j; omega
  have hEC : isPk P.length eC := by rw [heC]; exact zfl_isPk hnc2
  have fbC : ∀ j < P.length, fb eC j ≤ fb nc j - fb eA j := fun j hj => by
    rw [heC]
    refine zle.trans ?_
    change fb (nc - eA) j ≤ _
    rw [pnc2, fb_of_pk (fun j _ => by have := fb_le nc j; omega) hj]
  have he : ∀ j < P.length, fb eA j + fb eC j + max (fl a j) (max (fl c j) (fl (opW d' a c) j)) ≤ 1 := fun j hj => by
    have h1 := fbA j hj; have h2 := fbC j hj; rw [fbnc j hj] at h2
    have := fl_le a j; have := fl_le c j; have := fl_le (opW d' a c) j; omega
  have hAo : ∀ j < P.length, fb eA j = 1 → op d' a.s c.s &&& P.getD j 0 = a.s &&& P.getD j 0 := fun j hj h => by
    rw [← opW_s]; rw [heA] at h; exact zfl_eq X hj rfl h
  have hCo : ∀ j < P.length, fb eC j = 1 → op d' a.s c.s &&& P.getD j 0 = c.s &&& P.getD j 0 := fun j hj h => by
    rw [← opW_s]; rw [heC] at h; exact zfl_eq X hj rfl h
  obtain ⟨fA, hfA⟩ : ∃ fA, fA = fAo eA w c.c := ⟨_, rfl⟩
  obtain ⟨fC, hfC⟩ : ∃ fC, fC = fAo eC w a.c := ⟨_, rfl⟩
  obtain ⟨fN, hfN⟩ : ∃ fN, fN = fNo (Nat.shiftRight g 4) w fA fC := ⟨_, rfl⟩
  obtain ⟨da, hda⟩ : ∃ da, da = Nat.land (MU (w + fC)) a.d := ⟨_, rfl⟩
  obtain ⟨dc, hdc⟩ : ∃ dc, dc = Nat.land (MU (w + fA)) c.d := ⟨_, rfl⟩
  have main : ∀ qa qc : Bool, qa = decide (a.s ∈ S') → qc = decide (c.s ∈ S') → ∃ r0 : List W, r0.Perm (wd (opW d' a c) (fN + (bif qa then 0 else Nat.land (MU (fN + fA)) a.d) + (bif qc then 0 else Nat.land (MU (fN + fC)) c.d)) :: v) ∧
      (∀ h, put m (opW d' a c).s (opW d' a c).a (opW d' a c).b v (fN + (bif qa then 0 else Nat.land (MU (fN + fA)) a.d) + (bif qc then 0 else Nat.land (MU (fN + fC)) c.d)) h = h r0) ∧
      ((r0.filter (kp a.s qa c.s qc)).map (upd a.s da c.s dc)).length = S'.card ∧
      ((r0.filter (kp a.s qa c.s qc)).map (upd a.s da c.s dc)).length + (bif qa then 0 else 1) + (bif qc then 0 else 1) = v.length + 1 ∧
      StOk P T l k (z + (a.c &&& c.c) - w - (eA + eC) - (bif qa then a.c else da) - (bif qc then c.c else dc)) ((r0.filter (kp a.s qa c.s qc)).map (upd a.s da c.s dc)) S' ∧
      (∀ x ∈ (r0.filter (kp a.s qa c.s qc)).map (upd a.s da c.s dc), (x.s = op d' a.s c.s ∧ x.r = 0) ∨ ∃ w' ∈ v, w'.s = x.s ∧ w'.r = x.r) ∧
      Nat.beq (Nat.land (z + (a.c &&& c.c) - w) g) g = true ∧ Nat.beq (Nat.land (z + (a.c &&& c.c) - w - (eA + eC)) g) g = true := by
    intro qa qc h1 h2
    obtain ⟨r0, hr0, hins⟩ := ins_spec (wd (opW d' a c) (fN + (bif qa then 0 else Nat.land (MU (fN + fA)) a.d) + (bif qc then 0 else Nat.land (MU (fN + fC)) c.d))) v hosS
    have hsh := shape_upd (o := wd (opW d' a c) (fN + (bif qa then 0 else Nat.land (MU (fN + fA)) a.d) + (bif qc then 0 else Nat.land (MU (fN + fC)) c.d))) da dc hosS hr0 hs.rep.1 ha hc hab qa qc
    have hst := bi_st X hs hm hk hb hl ha hc h1 h2 hEA hEC he hAo hCo hw' hfA hfC hfN rfl (by rw [← hda, ← hdc]; exact hsh)
    rw [← hda, ← hdc] at hst
    have hlen := hsh.len
    refine ⟨r0, hr0, fun h => ?_, hst.1.rep.card.symm, by rw [List.length_map (as := v)] at hlen; exact hlen, hst.1, fun x hx => ?_, hst.2.1, hst.2.2⟩
    · rw [put_eq ec er ho0 ho1, hins]
    · rcases hsh.mem hx with rfl | hx'
      · exact Or.inl ⟨opW_s _ _ _, er⟩
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
        exact Or.inr ⟨y, hy, (upd_s _ _ _ _ _).symm, (upd_r _ _ _ _ _).symm⟩
  have hv2 : 2 ≤ v.length := by
    rw [← hs.rep.card]
    have : ({a.s, c.s} : Finset ℕ) ⊆ S := by
      intro x hx; simp at hx; rcases hx with rfl | rfl; exacts [hb.sub.1, hb.sub.2.1]
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair hab] at h2
  have hpr : Nat.pred v.length + 1 = v.length := by simp [Nat.pred_eq_sub_one]; omega
  by_cases q1 : a.s ∈ S' <;> by_cases q2 : c.s ∈ S'
  · obtain ⟨r0, p0, p1, p2, p3, p4, p5, g1, g2⟩ := main true true (by simp [q1]) (by simp [q2])
    have hkd := (kids_false hfN (by rw [hfA, hfC]; exact mid_false hw (by rw [heA, hnc]) (by rw [heC, hnc]) hp g1 g2)).2.2.2 (by rw [p2] at p3; simp only [Bool.cond_true, Bool.cond_false] at p3; omega)
    rw [← hda, ← hdc] at hkd
    simp only [Bool.cond_true, add_zero] at p0 p1 p3 p4
    refine ⟨_, _, child_sound X (fun h => ?_) (hkb q1 q2) p4 hmin hk hkd, p4, p5⟩
    rw [p1]
    unfold rmkB
    rw [bR]
    cases hz : Nat.beq (a.d + c.d) 0 with
    | false => rw [Bool.cond_false, rmk_eq]
    | true =>
      rw [Bool.cond_true]
      have hz0 : a.d + c.d = 0 := Nat.eq_of_beq_eq_true hz
      have ha0 : a.d = 0 := by omega
      have hc0 : c.d = 0 := by omega
      have e1 : r0.filter (kp a.s true c.s true) = r0 := by
        rw [List.filter_eq_self]; intro x _
        unfold kp; cases Nat.beq x.s a.s <;> cases Nat.beq x.s c.s <;> rfl
      rw [e1]
      congr 1
      have e2 : ∀ x ∈ r0, upd a.s da c.s dc x = x := by
        intro x hx
        have hda0 : da = 0 := by rw [hda, ha0]; exact Nat.and_zero _
        have hdc0 : dc = 0 := by rw [hdc, hc0]; exact Nat.and_zero _
        have hx' := p0.subset hx
        simp only [List.mem_cons] at hx'
        unfold upd
        rcases hx' with rfl | hx'
        · have n1 : (wd (opW d' a c) fN).s ≠ a.s := (hosS a ha).symm
          have n2 : (wd (opW d' a c) fN).s ≠ c.s := (hosS c hc).symm
          rw [beq_f n1, beq_f n2]; rfl
        · by_cases n1 : x.s = a.s
          · have := hs.rep.inj hx' ha n1
            subst this; rw [beq_t, hda0, ← ha0]; rfl
          · by_cases n2 : x.s = c.s
            · have := hs.rep.inj hx' hc n2
              subst this; rw [beq_f n1, beq_t, hdc0, ← hc0]; rfl
            · rw [beq_f n1, beq_f n2]; rfl
      conv_lhs => rw [← List.map_id r0]
      exact List.map_congr_left fun x hx => (e2 x hx).symm
  · obtain ⟨r0, p0, p1, p2, p3, p4, p5, g1, g2⟩ := main true false (by simp [q1]) (by simp [q2])
    have hkd := (kids_false hfN (by rw [hfA, hfC]; exact mid_false hw (by rw [heA, hnc]) (by rw [heC, hnc]) hp g1 g2)).2.2.1 (hoc q2) (by rw [p2] at p3; simp only [Bool.cond_true, Bool.cond_false] at p3; omega)
    rw [← hda, ← hdc] at hkd
    simp only [Bool.cond_true, Bool.cond_false, add_zero] at p0 p1 p3 p4
    refine ⟨_, _, child_sound X (fun h => ?_) (hka q1 q2) p4 hmin hk hkd, p4, p5⟩
    rw [p1, rmk_eq]; congr 1; exact upd_irrel (Or.inr rfl) (Or.inl rfl) _
  · obtain ⟨r0, p0, p1, p2, p3, p4, p5, g1, g2⟩ := main false true (by simp [q1]) (by simp [q2])
    have hkd := (kids_false hfN (by rw [hfA, hfC]; exact mid_false hw (by rw [heA, hnc]) (by rw [heC, hnc]) hp g1 g2)).2.1 (hoa q1) (by rw [p2] at p3; simp only [Bool.cond_true, Bool.cond_false] at p3; omega)
    rw [← hda, ← hdc] at hkd
    simp only [Bool.cond_true, Bool.cond_false, add_zero] at p0 p1 p3 p4
    refine ⟨_, _, child_sound X (fun h => ?_) (hkc q2 q1) p4 hmin hk hkd, p4, p5⟩
    rw [p1, rmk_eq]; congr 1; exact upd_irrel (Or.inl rfl) (Or.inr rfl) _
  · obtain ⟨r0, p0, p1, p2, p3, p4, p5, g1, g2⟩ := main false false (by simp [q1]) (by simp [q2])
    have hkd := (kids_false hfN (by rw [hfA, hfC]; exact mid_false hw (by rw [heA, hnc]) (by rw [heC, hnc]) hp g1 g2)).1 (hoa q1) (hoc q2)
    rw [← hda, ← hdc] at hkd
    simp only [Bool.cond_false] at p0 p1 p3 p4
    refine ⟨_, _, child_sound X (fun h => ?_) rfl p4 hmin hk hkd, p4, p5⟩
    rw [p1, rmk_eq]; congr 1; exact upd_irrel (Or.inl rfl) (Or.inl rfl) _
end sound
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma un_st {k k' t z : ℕ} {v r0 : List W} {S S' : Finset ℕ} {a : W} {ka : Bool} {dn : ℕ}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hb : Un m a.s S S')
    (hl : Live R m T k' t S') (ha : a ∈ v) (hka : ka = decide (a.s ∈ S'))
    (hdn : dn = (Nat.shiftRight g 4 - a.c) + (bif ka then 0 else a.d)) (hr0 : r0.Perm (wd (notW m a) dn :: v)) :
    StOk P T l k (z - a.c - (bif ka then a.c else 0)) ((r0.filter (kp a.s ka a.s ka)).map (upd a.s 0 a.s 0)) S' ∧
    ∀ x ∈ (r0.filter (kp a.s ka a.s ka)).map (upd a.s 0 a.s 0), (x.s = a.s ^^^ m ∧ x.r = 0) ∨ ∃ w' ∈ v, w'.s = x.s ∧ w'.r = x.r := by
  obtain ⟨b, D, hb15, hacc, hdv, hsum, hz⟩ := hs.bud
  have hle := cnt_le X hs.rep hs.wok hacc hm (by omega)
  have hfr := hb.fresh hl hm.2
  have hfS : a.s ^^^ m ∉ S := fun h => hfr (sub_C _ _ (by simpa using h))
  have wa := hs.wok a ha
  have haS : a.s ∈ S := hb.sub.1
  have hne : a.s ≠ a.s ^^^ m := fun e => hfS (e ▸ haS)
  set u := upd a.s 0 a.s 0 with hu
  set r := (r0.filter (kp a.s ka a.s ka)).map u with hr
  have us : ∀ x, (u x).s = x.s := fun x => upd_s _ _ _ _ x
  have pa : a.c = pk P.length (fl a) := fl_pk wa
  have wo : WOk P (notW m a) := by
    refine ⟨wa.pb, wa.pa, by rw [Nat.or_comm]; exact wa.ec, fun j hj h => ?_, fun j hj h => ?_⟩
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.cb j hj h]; simp
    · change (a.s ^^^ m) &&& _ = _
      rw [and_neg (X.hP j hj).1, wa.ca j hj h]; simp
  have hS' : ∀ x, x ∈ S' ↔ x = a.s ^^^ m ∨ (x ∈ S ∧ (x = a.s → ka = true)) := by
    intro x
    obtain ⟨U, e1, e2⟩ := hb
    rw [e2, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨by rw [e1]; simp [h], ?_⟩
        rintro rfl; rw [hka, e2]; simp [h]
    · rintro (h | ⟨h, f1⟩)
      · exact Or.inl h
      · rw [e1] at h; simp only [Finset.mem_insert] at h
        rcases h with h | h
        · have := f1 h; rw [hka, decide_eq_true_eq, e2, Finset.mem_insert] at this; rw [h]; exact this
        · exact Or.inr h
  have hnd0 : (r0.map W.s).Nodup := by
    refine (hr0.map W.s).nodup_iff.2 ?_
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => hfS ?_, hs.rep.1⟩
    rw [← hs.rep.2]; simpa [notW, wd] using hm
  have hmap : r.map W.s = (r0.filter (kp a.s ka a.s ka)).map W.s := by rw [hr]; exact map_upd_s _ _ _ _ _
  have hkp : ∀ x : W, kp a.s ka a.s ka x = true ↔ (x.s = a.s → ka = true) := by
    intro x; unfold kp
    by_cases h : x.s = a.s
    · rw [h, beq_t]; simp
    · rw [beq_f h]; simp [h]
  have hrep : Rep r S' := by
    refine ⟨?_, Finset.ext fun x => ?_⟩
    · rw [hmap]; exact hnd0.sublist (List.filter_sublist.map _)
    · rw [hmap, List.mem_toFinset, hS', List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
        have hy3 := hr0.subset hy1
        simp only [List.mem_cons] at hy3
        rcases hy3 with rfl | hy3
        · exact Or.inl rfl
        · exact Or.inr ⟨hs.rep.mem.2 ⟨y, hy3, rfl⟩, (hkp y).1 hy2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · refine ⟨wd (notW m a) dn, List.mem_filter.2 ⟨hr0.symm.subset (by simp), (hkp _).2 fun e => absurd e.symm hne⟩, rfl⟩
        · obtain ⟨y, hy, rfl⟩ := hs.rep.mem.1 h1
          exact ⟨y, List.mem_filter.2 ⟨hr0.symm.subset (by simp [hy]), (hkp _).2 h2⟩, rfl⟩
  have hmem : ∀ x ∈ r, x = wd (notW m a) dn ∨ ∃ y ∈ v, x = u y := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hy3 := hr0.subset (List.mem_filter.1 hy).1
    simp only [List.mem_cons] at hy3
    rcases hy3 with rfl | hy3
    · left
      rw [hu]; unfold upd
      have : (wd (notW m a) dn).s ≠ a.s := fun e => hne e.symm
      rw [beq_f this]; rfl
    · exact Or.inr ⟨y, hy3, rfl⟩
  have hwok : ∀ x ∈ r, WOk P x := fun x hx => by
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · exact ⟨wo.pa, wo.pb, wo.ec, wo.ca, wo.cb⟩
    · exact (hs.wok y hy).upd _ _ _ _
  have hgood : ∀ x ∈ r, Good l x.s := fun x hx => by
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · have hg := hs.good a ha
      refine ⟨fun i j h h1 h2 => ?_, fun i j h h1 h2 => ?_⟩
      · change (a.s ^^^ m).testBit i = (a.s ^^^ m).testBit j
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.1 i j h h1 h2, (X.lg i h1).1.1, (X.lg j h2).1.1]
      · change (a.s ^^^ m).testBit (NN + i) = (a.s ^^^ m).testBit (NN + j)
        rw [Nat.testBit_xor, Nat.testBit_xor, hg.2 i j h h1 h2, (X.lg i h1).1.2.1, (X.lg j h2).1.2.1]
    · rw [us]; exact hs.good y hy
  have hcnt : ∀ j, cnt r j + (bif ka then 0 else fl a j) = fl a j + cnt v j := by
    intro j
    have e0 := cnt_perm hr0 j
    rw [cnt_cons] at e0
    change cnt r0 j = fl a j + cnt v j at e0
    have e1 : cnt r j = cnt (r0.filter (kp a.s ka a.s ka)) j := by rw [hr]; exact cnt_upd _ _ _ _ _ _
    rw [e1, ← e0]
    cases hkk : ka with
    | true =>
      have : r0.filter (kp a.s true a.s true) = r0 := by
        rw [List.filter_eq_self]; intro x _
        unfold kp; cases Nat.beq x.s a.s <;> rfl
      rw [this]; simp
    | false =>
      have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
      have h1 := cnt_perm (filter_perm hnd0 har) j
      rw [cnt_cons] at h1
      have : r0.filter (kp a.s false a.s false) = r0.filter (fun w => !Nat.beq w.s a.s) := by
        congr 1; funext x; unfold kp; cases Nat.beq x.s a.s <;> rfl
      rw [this, ← h1]; simp only [Bool.cond_false]; omega
  let D' : ℕ → ℕ → ℕ := fun j s => if s = a.s ^^^ m then (1 - fl a j) + (if ka then 0 else D j a.s) else if s = a.s then 0 else D j s
  have kaif : ∀ x : ℕ, (if a.s ∈ S' then 0 else x) = if ka then 0 else x := fun x => by
    by_cases h : a.s ∈ S'
    · have e : ka = true := by rw [hka]; exact decide_eq_true h
      rw [e, ite_eq_left h]; rfl
    · have e : ka = false := by rw [hka]; exact decide_eq_false h
      rw [e, ite_eq_right h]; rfl
  have hg' : ∀ j, D' j (a.s ^^^ m) = (1 - fl a j) + (if a.s ∈ S' then 0 else D j a.s) := fun j => by rw [kaif]; simp only [D', ite_true]
  have ho' : ∀ j, ∀ s ∈ S', s ≠ a.s ^^^ m → s ≠ a.s → D' j s ≤ D j s := fun j s _ h1 h2 => by simp only [D', ite_eq_right h1, ite_eq_right h2]; exact le_rfl
  have hka' : ∀ j, D' j a.s = 0 := fun j => by simp only [D', ite_eq_right hne, ite_true]
  have hA : ∀ j < P.length, fl a j + (S'.filter (Cst (P.getD j 0))).card ≤ b j ∧ Acc (P.getD j 0) T k (b j - fl a j) (D' j) S' := by
    intro j hj
    obtain ⟨p1, p2, p3⟩ := X.hP j hj
    have h1 := fl_le a j
    have := (hacc j hj).un (D' := D' j) p1 p2 p3 hb hm hl hk (decide (fl a j = 1)) (fun h => wa.cst hj (by
        have := of_decide_eq_true h; exact fb_one.1 this)) ?_ ?_ (ho' j)
    · have e : (if decide (fl a j = 1) = true then 1 else 0) = fl a j := by
        generalize fl a j = x at *
        interval_cases x <;> rfl
      rw [e] at this; exact this
    · rw [hg']
      generalize fl a j = x at *
      interval_cases x <;> simp
    · intro _; rw [hka']; exact Nat.zero_le _
  have hle' : ∀ j < P.length, fl a j + cnt r j ≤ b j := fun j hj =>
    (Nat.add_le_add_left (cnt_card hrep hwok hj) _).trans (hA j hj).1
  refine ⟨⟨hrep, hwok, hgood, _, D', fun j hj => ?_, fun j hj => (hA j hj).2, ?_, fun j hj => ?_, ?_⟩, ?_⟩
  · have := hb15 j hj; omega
  · intro x hx
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · change dn = pk P.length (fun j => D' j (a.s ^^^ m))
      have e1 : Nat.shiftRight g 4 - a.c = pk P.length (fun j => 1 - fl a j) := by
        rw [X.hg, shr4]; conv_lhs => rw [pa]
        exact pk_sub fun j _ => fl_le a j
      have e2 : (bif ka then 0 else a.d) = pk P.length (fun j => if ka then 0 else D j a.s) := by
        cases hkk : ka
        · simpa using hdv a ha
        · simp [pk]
      rw [hdn, e1, e2, pk_add]
      exact pk_congr fun j _ => by simp only [D', ite_true]
    · by_cases h1 : y.s = a.s
      · have : u y = wd y 0 := by rw [hu]; unfold upd; rw [h1, beq_t]; rfl
        rw [this]
        change 0 = pk P.length (fun j => D' j y.s)
        rw [h1]
        have : pk P.length (fun j => D' j a.s) = pk P.length (fun _ => 0) := pk_congr fun j _ => hka' j
        rw [this]; simp [pk]
      · have : u y = y := by rw [hu]; unfold upd; rw [beq_f h1]; rfl
        rw [this, hdv y hy]
        refine pk_congr fun j hj => ?_
        have h3 : y.s ≠ a.s ^^^ m := fun e => hfS (e ▸ hs.rep.mem.2 ⟨y, hy, rfl⟩)
        simp only [D', ite_eq_right h3, ite_eq_right h1]
  · have h1 := hsum j hj
    have h2 := un_sum_le (D := D j) (D' := D' j) (e := 1 - fl a j) hb hfS (by omega) (by rw [hg']) (fun s hs' hne' => by
      by_cases h : s = a.s
      · subst h; rw [hka']; exact Nat.zero_le _
      · exact ho' j s hs' hne' h)
    omega
  · have ea : (bif ka then a.c else 0) = pk P.length (fun j => bif ka then fl a j else 0) := by
      cases ka
      · simp [pk]
      · exact pa
    have le1 : ∀ j, (bif ka then fl a j else 0) ≤ 1 := fun j => by cases ka <;> simp [fl_le]
    rw [ea, hz]
    conv_lhs => rw [pa]
    rw [pk_sub, pk_sub]
    · refine pk_congr fun j hj => ?_
      have q1 := hle j hj; have q2 := hle' j hj; have q4 := hb15 j hj
      have q5 := hcnt j; have q6 := fl_le a j
      cases ka <;> simp at q5 ⊢ <;> omega
    · intro j hj; have := hle j hj; have := le1 j; have := fl_le a j; omega
    · intro j hj; have := hle j hj; have := fl_le a j; omega
  · intro x hx
    rcases hmem x hx with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨y, hy, (us y).symm, (upd_r _ _ _ _ _).symm⟩
end sound
lemma ins_ff (o : W) (v : List W) : ins o v (fun _ => false) = false := by
  induction v with
  | nil => rfl
  | cons w v ih =>
    change (Bool.rec (motive := fun _ => Bool) (ins o v (fun _ => false)) (Bool.rec (motive := fun _ => Bool) false false (Nat.beq o.s w.s)) (Nat.ble w.s o.s) : Bool) = false
    cases Nat.ble w.s o.s <;> cases Nat.beq o.s w.s <;> first | exact ih | rfl
lemma ins_gz {o : W} {v : List W} {f : ℕ → List W → Bool} {g z : ℕ} {mk : List W → (List W → Bool) → Bool}
    (h : (bif Nat.beq (Nat.land z g) g then ins o v (fun v => child f g false (mk v) z) else false) = false) : ins o v (fun v => child f g false (mk v) z) = false := by
  cases t : Nat.beq (Nat.land z g) g with
  | true => rw [t] at h; exact h
  | false =>
    have e : (fun v => child f g false (mk v) z) = fun _ => false := by
      funext v; simp only [child, t]
    rw [e]; exact ins_ff o v
lemma nots_false {f : ℕ → ℕ → List W → Bool} {K : Bool → ℕ → ℕ → Bool} {m g e n z q lo : ℕ} {v r : List W} (h : nots f K m g e n z q lo v r = false)
    {a : W} (ha : a ∈ r) (hq : a.s + 1 ≠ q) (hlo : lo ≤ a.s) :
    (n ≤ e → K false a.s (a.s ^^^ m) = true → ins (wd (notW m a) (Nat.shiftRight g 4 - a.c + a.d)) v (fun v => child (f (a.s ^^^ m)) g false (rmk a.s false 0 a.s false 0 v) (z - a.c)) = false) ∧
    (n + 1 ≤ e → K true a.s (a.s ^^^ m) = true → ins (wd (notW m a) (Nat.shiftRight g 4 - a.c)) v (fun v => child (f (a.s ^^^ m)) g false (rmk a.s true 0 a.s true 0 v) (z - a.c - a.c)) = false) := by
  induction r with
  | nil => simp at ha
  | cons w r ih =>
    change (Bool.rec (motive := fun _ => Bool) (nots f K m g e n z q lo v r) true (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) (st (Nat.sub z w.c) fun z => (fun u =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (st (Nat.xor w.s m) fun s => Bool.rec (motive := fun _ => Bool) false (st u fun d1 => ins ⟨s, w.b, w.a, w.c, 0, d1⟩ v (fun v => child (f s) g false (rmk w.s true 0 w.s true 0 v) (Nat.sub z w.c))) (K true w.s s))
          (Nat.beq (Nat.land (Nat.sub z w.c) g) g)) (Nat.ble (Nat.succ n) e)) true
        (Bool.rec (motive := fun _ => Bool) false (Bool.rec (motive := fun _ => Bool) false (st (Nat.xor w.s m) fun s => Bool.rec (motive := fun _ => Bool) false (st (Nat.add u w.d) fun d1 => ins ⟨s, w.b, w.a, w.c, 0, d1⟩ v (fun v => child (f s) g false (rmk w.s false 0 w.s false 0 v) z)) (K false w.s s))
          (Nat.beq (Nat.land z g) g)) (Nat.ble n e)))
      (Nat.sub (Nat.shiftRight g 4) w.c)) false (Nat.ble (Nat.succ w.s) lo)) false (Nat.beq (Nat.succ w.s) q)) : Bool) = false at h
    simp only [bR, st_eq] at h
    have key : ∀ {p q : Bool}, (bif p then true else q) = false → p = false ∧ q = false := fun {p q} h => by cases p <;> simp_all
    obtain ⟨h1, h2⟩ := key h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · have hq' : Nat.beq (Nat.succ a.s) q = false := beq_f hq
      rw [hq', Bool.cond_false, show Nat.ble (Nat.succ a.s) lo = false from by
        cases h : Nat.ble (Nat.succ a.s) lo with
        | false => rfl
        | true => exact absurd (Nat.le_of_ble_eq_true h) (by omega), Bool.cond_false] at h1
      obtain ⟨h3, h4⟩ := key h1
      refine ⟨fun hn hK => ?_, fun hn hK => ?_⟩
      · rw [show Nat.ble n e = true from Nat.ble_eq_true_of_le hn, show K false a.s (Nat.xor a.s m) = true from hK] at h3
        exact ins_gz h3
      · rw [show Nat.ble (Nat.succ n) e = true from Nat.ble_eq_true_of_le hn, show K true a.s (Nat.xor a.s m) = true from hK] at h4
        exact ins_gz h4
    · exact ih h2 ha
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma nots_sound {f : ℕ → ℕ → List W → Bool} {K : Bool → ℕ → ℕ → Bool} {e n z q lo t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {a : W}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) (t + 1) S) (hk : k' ≤ k) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Un m a.s S S') (hl : Live R m T k' t S') (ha : a ∈ v) (hq : a.s + 1 ≠ q) {rr : List W} (har' : a ∈ rr)
    (hp : nots f K m g e n z q lo v rr = false) (hlo : lo ≤ a.s) (hK : ∀ b : Bool, (b = true ↔ a.s ∈ S') → K b a.s (a.s ^^^ m) = true) : ∃ z' r, f (a.s ^^^ m) z' r = false ∧ StOk P T l k z' r S' ∧
      ∀ w ∈ r, (w.s = a.s ^^^ m ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r := by
  subst hn
  have hmin := hb.min hl hm.2
  have hfr := hb.fresh hl hm.2
  have hosS : ∀ w ∈ v, w.s ≠ (notW m a).s := fun w hw e => hfr (by
    change a.s ^^^ m ∈ _
    have : w.s = a.s ^^^ m := e
    rw [← this]; exact sub_C _ _ (by simpa using hs.rep.mem.2 ⟨w, hw, rfl⟩))
  obtain ⟨h1, h2⟩ := nots_false hp har' hq hlo
  by_cases q1 : a.s ∈ S'
  · obtain ⟨r0, hr0, hins⟩ := ins_spec (wd (notW m a) (Nat.shiftRight g 4 - a.c)) v hosS
    obtain ⟨hst, hmem⟩ := un_st X hs hm hk hb hl ha (ka := true) (by simp [q1]) (by simp) hr0
    have hc := hst.rep.card
    have hlen : ((r0.filter (kp a.s true a.s true)).map (upd a.s 0 a.s 0)).length = v.length + 1 := by
      have : r0.filter (kp a.s true a.s true) = r0 := by
        rw [List.filter_eq_self]; intro x _
        unfold kp; cases Nat.beq x.s a.s <;> rfl
      rw [this, List.length_map, hr0.length_eq]; simp
    have h := h2 (by omega) (hK true (by simp [q1]))
    rw [hins] at h
    simp only [Bool.cond_true] at hst
    exact ⟨_, _, child_sound X (fun h => rmk_eq _ _ _ _ _ _ _ h) rfl hst hmin hk h, hst, hmem⟩
  · obtain ⟨r0, hr0, hins⟩ := ins_spec (wd (notW m a) (Nat.shiftRight g 4 - a.c + a.d)) v hosS
    obtain ⟨hst, hmem⟩ := un_st X hs hm hk hb hl ha (ka := false) (by simp [q1]) (by simp) hr0
    have hc := hst.rep.card
    have hnd0 : (r0.map W.s).Nodup := by
      refine (hr0.map W.s).nodup_iff.2 ?_
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
      exact ⟨fun w hw => hosS w hw, hs.rep.1⟩
    have har : a ∈ r0 := hr0.symm.subset (by simp [ha])
    have hlen : ((r0.filter (kp a.s false a.s false)).map (upd a.s 0 a.s 0)).length = v.length := by
      have e : r0.filter (kp a.s false a.s false) = r0.filter (fun w => !Nat.beq w.s a.s) := by
        congr 1; funext x; unfold kp; cases Nat.beq x.s a.s <;> rfl
      have h5 := (filter_perm hnd0 har).length_eq
      rw [hr0.length_eq] at h5
      simp only [List.length_cons] at h5
      rw [e, List.length_map]; omega
    have h := h1 (by omega) (hK false (by simp [q1]))
    rw [hins] at h
    simp only [Bool.cond_false, Nat.sub_zero] at hst
    exact ⟨_, _, child_sound X (fun h => rmk_eq _ _ _ _ _ _ _ h) rfl hst hmin hk h, hst, hmem⟩
end sound
noncomputable section hitcore
end hitcore
noncomputable section core12
end core12
lemma len_eq (v : List W) : len v = v.length := by
  induction v with
  | nil => rfl
  | cons w v ih => change Nat.succ (len v) = _; rw [ih]; rfl
lemma geo_succ (w n : ℕ) : geo w (n + 1) = 2 ^ w * geo w n + 1 := by
  change (geo w n <<< w) + 1 = _; rw [Nat.shiftLeft_eq, Nat.mul_comm]
lemma mul_geo {w x : ℕ} (hx : x < 2 ^ w) : ∀ n i, i < w * n → (x * geo w n).testBit i = x.testBit (i % w) := by
  intro n
  induction n with
  | zero => intro i hi; simp at hi
  | succ n ih =>
    intro i hi
    rw [geo_succ, show x * (2 ^ w * geo w n + 1) = 2 ^ w * (x * geo w n) + x by ring, Nat.testBit_two_pow_mul_add _ hx]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h]
    · rw [ih (i - w) (by rw [Nat.mul_succ] at hi; omega), ← Nat.mod_eq_sub_mod (by omega)]
lemma mul_geo_lt {w x : ℕ} (hx : x < 2 ^ w) : ∀ n, x * geo w n < 2 ^ (w * n) := by
  intro n
  induction n with
  | zero => change x * 0 < _; simp
  | succ n ih =>
    rw [geo_succ, show x * (2 ^ w * geo w n + 1) = 2 ^ w * (x * geo w n) + x by ring, Nat.mul_succ, pow_add, Nat.mul_comm (2 ^ (w * n))]
    have : 2 ^ w * (x * geo w n) + 2 ^ w ≤ 2 ^ w * 2 ^ (w * n) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    omega
lemma dbl_bit {m x i : ℕ} (hx : x < 2 ^ m) (hi : i < 2 * m) : (dbl m x).testBit i = x.testBit (i % m) := by
  change (x ||| x <<< m).testBit i = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < m
  · rw [Nat.mod_eq_of_lt h]; simp [show ¬ m ≤ i by omega]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (show i - m < m by omega),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [show m ≤ i by omega]
lemma dbl_lt {m x : ℕ} (hx : x < 2 ^ m) : dbl m x < 2 ^ (2 * m) := by
  change x ||| x <<< m < _
  refine Nat.or_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))) ?_
  rw [Nat.shiftLeft_eq, two_mul, pow_add]
  exact Nat.mul_lt_mul_of_pos_right hx (by positivity)
lemma rep3 {m x i : ℕ} (hx : x < 2 ^ m) (hi : i < 8 * m) : (dbl (4 * m) (dbl (2 * m) (dbl m x))).testBit i = x.testBit (i % m) := by
  have h1 := dbl_lt hx
  have h2 := dbl_lt h1
  rw [dbl_bit (by rw [show 4 * m = 2 * (2 * m) by ring]; exact h2) (by omega), dbl_bit h1 (by have := Nat.mod_lt i (show 4 * m > 0 by omega); omega),
    dbl_bit hx (by have := Nat.mod_lt (i % (4 * m)) (show 2 * m > 0 by omega); omega), Nat.mod_mod_of_dvd _ ⟨2, by ring⟩,
    Nat.mod_mod_of_dvd _ ⟨4, by ring⟩]
lemma Pos.mem {v : List W} {w : W} {i : ℕ} (h : Pos v w i) : w ∈ v := by
  obtain ⟨p, t, rfl, _⟩ := h; simp
lemma Pos.uniq {v : List W} {w w' : W} {i : ℕ} (h : Pos v w i) (h' : Pos v w' i) : w = w' := by
  obtain ⟨p, t, rfl, e⟩ := h
  obtain ⟨p', t', e', rfl⟩ := h'
  have := List.append_inj_right' (s₁ := p) (s₂ := p') (t₁ := w :: t) (t₂ := w' :: t') e' (by simp [e])
  exact (List.cons.inj this).1
lemma Pos.cons {v : List W} {w x : W} {i : ℕ} (h : Pos v w i) : Pos (x :: v) w i := by
  obtain ⟨p, t, rfl, e⟩ := h; exact ⟨x :: p, t, rfl, e⟩
lemma Pos.lt {v : List W} {w : W} {i : ℕ} (h : Pos v w i) : i < v.length := by
  obtain ⟨p, t, rfl, rfl⟩ := h; simp; omega
lemma sp_lt {l : ℕ} (hl : ∀ i, l.testBit i = true → AA.testBit i = true) {d : Bool} {s i : ℕ} (h : (sp d l s).testBit i = true) : i < NN := by
  rw [sp_bit, Bool.and_eq_true] at h
  by_contra hc
  have := hl i h.1
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le AA_lt1 (Nat.pow_le_pow_right (by omega) (by omega)))] at this
  simp at this
lemma pkd_bit {l : ℕ} (hl : ∀ i, l.testBit i = true → AA.testBit i = true) {d : Bool} {v : List W} {i b : ℕ} (hb : b < NN)
    (h : (pkd d l v).testBit (NN * i + b) = true) : ∃ w, Pos v w i ∧ (sp d l w.s).testBit b = true := by
  induction v with
  | nil => simp [pkd] at h
  | cons w t ih =>
    change (sp d l w.s <<< (NN * len t) ||| pkd d l t).testBit (NN * i + b) = true at h
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, len_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · have h3 := sp_lt hl h2
      have : i = t.length := by
        rcases Nat.lt_trichotomy i t.length with q | q | q
        · have : NN * (i + 1) ≤ NN * t.length := Nat.mul_le_mul_left _ q
          rw [Nat.mul_succ] at this; omega
        · exact q
        · have : NN * (t.length + 1) ≤ NN * i := Nat.mul_le_mul_left _ q
          rw [Nat.mul_succ] at this; omega
      subst this
      refine ⟨w, ⟨[], t, rfl, rfl⟩, ?_⟩
      rwa [Nat.add_sub_cancel_left] at h2
    · obtain ⟨x, hx, h⟩ := ih h
      exact ⟨x, hx.cons, h⟩
lemma twice_sub {d : Bool} {l i : ℕ} {v : List W} (h : (twice d l v).testBit i = true) : l.testBit i = true := by
  induction v with
  | nil => simp [twice] at h
  | cons w v ih =>
    change ((sp d l w.s &&& cov d l v) ||| twice d l v).testBit i = true at h
    rw [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h
    · have := h.1; rw [sp_bit, Bool.and_eq_true] at this; exact this.1
    · exact ih h
lemma wst_sub {d : Bool} {l i : ℕ} {v : List W} (h : (wst d l v).testBit i = true) : l.testBit i = true := by
  change (l ^^^ twice d l v).testBit i = true at h
  rw [Nat.testBit_xor] at h
  cases h1 : l.testBit i with
  | true => rfl
  | false =>
    rw [h1, Bool.false_xor] at h
    rw [twice_sub h] at h1; simp at h1
lemma lt_of_bits {x n : ℕ} (h : ∀ i, x.testBit i = true → i < n) : x < 2 ^ n := by
  by_contra hc
  obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_lt hc)
  have := h i hb; omega
lemma bit_lt {x n i : ℕ} (hx : x < 2 ^ n) (h : x.testBit i = true) : i < n := by
  by_contra hc
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))] at h
  simp at h
lemma laneM {a b c k : ℕ} (hb : b < a) : (a * k + b) % (a * c) = a * (k % c) + b := by
  rw [Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb, Nat.add_zero, Nat.add_comm]
section lanes
variable {l o : ℕ} (hl : ∀ i, l.testBit i = true → AA.testBit i = true) (ho : ∀ i, o.testBit i = true → l.testBit i = true)
include hl
lemma o_lt (ho : ∀ i, o.testBit i = true → l.testBit i = true) : o < 2 ^ NN :=
  lt_of_bits fun i hi => bit_lt AA_lt1 (hl i (ho i hi))
include ho
lemma U_bit {d : Bool} {v : List W} {i b : ℕ} (hb : b < NN) (h : (Nat.land (pkd d l v) (Nat.mul o RL)).testBit (NN * i + b) = true) :
    i < 12 ∧ ∃ w, Pos v w i ∧ (Nat.land (sp d l w.s) o).testBit b = true := by
  simp only [nl, Nat.testBit_and, Bool.and_eq_true] at h
  have h2 : (o * geo NN 12).testBit (NN * i + b) = true := h.2
  have hlt := bit_lt (mul_geo_lt (o_lt hl ho) 12) h2
  have hi : i < 12 := by
    by_contra hc
    have : NN * 12 ≤ NN * i := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [mul_geo (o_lt hl ho) _ _ hlt, Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at h2
  obtain ⟨w, hw, hs⟩ := pkd_bit hl hb h.1
  exact ⟨hi, w, hw, by simp only [nl, Nat.testBit_and, hs, h2, Bool.and_self]⟩
end lanes
lemma flagR {l o : ℕ} (hl : ∀ i, l.testBit i = true → AA.testBit i = true) (ho : ∀ i, o.testBit i = true → l.testBit i = true)
    {L : List (ℕ × ℕ)} (hL : L.all segOk = true) (hLR : L.all segOkR = true) {d : Bool} {v : List W} {i : ℕ} {s : ℕ × ℕ} (hs : s ∈ L) (hi : i < 12)
    (h : (Nat.mod (Nat.add (Nat.land (pkd d l v) (Nat.mul o RL)) AAR) PLN).testBit (NN * i + s.2) = true) :
    ∃ w b, Pos v w i ∧ s.1 < b ∧ b < s.2 ∧ (Nat.land (sp d l w.s) o).testBit b = true := by
  have h1 := List.all_eq_true.1 hL s hs
  have h2 := List.all_eq_true.1 hLR s hs
  simp only [segOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  simp only [segOkR, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h2
  obtain ⟨hN, h2⟩ := h2
  obtain ⟨e1, e2⟩ := h2 i hi
  have hh : (Nat.land (pkd d l v) (Nat.mul o RL) + AAR).testBit (NN * i + s.2) = true := by
    have h : ((Nat.land (pkd d l v) (Nat.mul o RL) + AAR) % 2 ^ LNN).testBit (NN * i + s.2) = true := h
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at h; exact h.2
  have nb : ∀ c, c < NN → AA.testBit c = false → (Nat.land (pkd d l v) (Nat.mul o RL)).testBit (NN * i + c) = false := by
    intro c hc hA
    by_contra hb
    obtain ⟨_, w, _, hw⟩ := U_bit hl ho hc (by simpa using hb)
    simp only [nl, Nat.testBit_and, Bool.and_eq_true] at hw
    rw [hl c (ho c hw.2)] at hA; simp at hA
  obtain ⟨t, t1, t2, t3⟩ := carry (u := Nat.land (pkd d l v) (Nat.mul o RL)) (A := AAR) (p := NN * i + s.1) (h := NN * i + s.2) (by omega) e1 e2
    (nb _ hN h1.2) (nb _ (by omega) h1.1.2) hh
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show NN * i ≤ t by omega)
  obtain ⟨_, w, hw, hb⟩ := U_bit hl ho (show b < NN by omega) t3
  exact ⟨w, b, hw, by omega, by omega, hb⟩
lemma one_bit {i : ℕ} (h : (1 : ℕ).testBit i = true) : i = 0 := by
  by_contra hc
  rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hc)] at h; simp at h
lemma laneC {X G p : ℕ} (hp : p < 84) (hX : X.testBit (NN * p + NN) = false) (hX2 : X.testBit (NN * p + 63) = false)
    (h : (Nat.add (Nat.land G X) MRR).testBit (NN * p + NN) = true) : ∃ b < NN, (Nat.land G X).testBit (NN * p + b) = true := by
  have hk := List.all_eq_true.1 lanes_ok p (List.mem_range.2 hp)
  simp only [laneOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
  obtain ⟨t, t1, t2, t3⟩ := carry (u := Nat.land G X) (A := MRR) (p := NN * p + 63) (h := NN * p + NN) (by have := HXY_lt.2.2; omega) hk.1.1.1.1.1 hk.1.1.1.1.2
    (by simp only [nl, Nat.testBit_and, hX, Bool.and_false]) (by simp only [nl, Nat.testBit_and, hX2, Bool.and_false]) h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le (show NN * p ≤ t by omega)
  exact ⟨b, by omega, t3⟩
lemma gather {w Q E : ℕ} (hQ : Q + 1 < w) (hb : ∀ i, E.testBit i = true → i % w = 0 ∧ i < w * Q) {q : ℕ}
    (h : (E % (2 ^ (w - 1) - 1)).testBit q = true) : E.testBit (w * q) = true := by
  have key : ∀ n, ∃ s, s < 2 ^ n ∧ (E % 2 ^ (w * n)) ≡ s [MOD 2 ^ (w - 1) - 1] ∧ ∀ q, s.testBit q = true → E.testBit (w * q) = true := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, by rw [Nat.mul_zero, pow_zero, Nat.mod_one], by simp⟩
    | succ n ih =>
      obtain ⟨s, h1, h2, h3⟩ := ih
      have hd : E / 2 ^ (w * n) % 2 ^ w = (E.testBit (w * n)).toNat := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        by_cases hi : i = 0
        · subst hi; cases hE : E.testBit (w * n) <;> simp [hE, show 0 < w by omega]
        · have h0 : E.testBit (w * n + i) = true → ¬ i < w := by
            intro he hlt
            have := (hb _ he).1
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at this; exact hi this
          have h1 : ((E.testBit (w * n)).toNat).testBit i = false := by
            cases E.testBit (w * n)
            · simp
            · by_contra hc
              exact hi (one_bit (by simpa using hc))
          rw [h1]
          by_cases hlt : i < w
          · have : E.testBit (w * n + i) = false := by
              by_contra hc; exact h0 (by simpa using hc) hlt
            rw [Nat.add_comm] at this
            simp [this]
          · simp [hlt]
      have he : E % 2 ^ (w * (n + 1)) = 2 ^ (w * n) * (E.testBit (w * n)).toNat + E % 2 ^ (w * n) := by
        rw [Nat.mul_succ, pow_add, Nat.mod_mul, hd, Nat.add_comm]
      refine ⟨2 ^ n * (E.testBit (w * n)).toNat + s, ?_, ?_, ?_⟩
      · rw [pow_succ]
        cases E.testBit (w * n)
        · simp; omega
        · simp; omega
      · rw [he]
        refine Nat.ModEq.add (Nat.ModEq.mul_right _ ?_) h2
        have e1 : 2 ^ (w - 1) ≡ 1 [MOD 2 ^ (w - 1) - 1] := by
          have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
          exact ((Nat.modEq_iff_dvd' this).2 dvd_rfl).symm
        calc 2 ^ (w * n) = 2 ^ ((w - 1) * n + n) := by congr 1; rw [← Nat.succ_mul]; congr 1; omega
          _ = (2 ^ (w - 1)) ^ n * 2 ^ n := by rw [pow_add, pow_mul]
          _ ≡ 1 ^ n * 2 ^ n [MOD _] := Nat.ModEq.mul_right _ (e1.pow n)
          _ = 2 ^ n := by simp
      · intro q hq
        rw [Nat.testBit_two_pow_mul_add _ h1] at hq
        split_ifs at hq with hlt
        · exact h3 q hq
        · by_cases h0 : q - n = 0
          · have : q = n := by omega
            subst this
            rw [h0] at hq
            cases hE : E.testBit (w * q) with
            | true => rfl
            | false => rw [hE] at hq; simp at hq
          · exfalso
            cases hE : E.testBit (w * n) with
            | true =>
              rw [hE] at hq
              exact h0 (one_bit hq)
            | false => rw [hE] at hq; simp at hq
  obtain ⟨s, h1, h2, h3⟩ := key Q
  have hE : E < 2 ^ (w * Q) := lt_of_bits fun i hi => (hb i hi).2
  rw [Nat.mod_eq_of_lt hE] at h2
  have hs : s < 2 ^ (w - 1) - 1 := by
    have e2 : 2 ^ Q * 2 ≤ 2 ^ (w - 1) := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    rcases Nat.eq_zero_or_pos Q with rfl | hQ0
    · have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simp at h1; omega
    · have : 2 ^ 1 ≤ 2 ^ Q := Nat.pow_le_pow_right (by omega) hQ0
      omega
  have : E % (2 ^ (w - 1) - 1) = s := by
    have := h2
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt hs]
  rw [this] at h
  exact h3 q h
lemma edg_spec {l o : ℕ} (hl : ∀ i, l.testBit i = true → AA.testBit i = true) (ho : ∀ i, o.testBit i = true → l.testBit i = true)
    {d : Bool} {v : List W} {p : ℕ} (h : (edg d l o v).testBit p = true) :
    12 ≤ p ∧ p < 84 ∧ ∃ a b, Pos v a (p % 13) ∧ Pos v b (p % 12) ∧ Hq d l o a.s b.s := by
  obtain ⟨hHX, hHY, hN⟩ := HXY_lt
  set F := Nat.mod (Nat.add (Nat.land (pkd d l v) (Nat.mul o RL)) AAR) PLN with hF
  have hF1 : F < 2 ^ (NN * 12) := by
    have e0 : PLN = 2 ^ (NN * 12) := PLN_eq
    rw [hF, ← e0]; exact Nat.mod_lt _ (by rw [e0]; exact Nat.two_pow_pos _)
  set G := Nat.land (dbl LN4 (dbl LN2 (dbl LNN F))) (dbl LM4 (dbl LM2 (dbl LM1 F))) with hG
  set E := Nat.land (Nat.land (Nat.add (Nat.land G HXR) MRR) (Nat.add (Nat.land G HYR) MRR)) TOPR with hE
  have hbits : ∀ i, E.testBit i = true → i % NN = 0 ∧ i < NN * 85 ∧ 13 * NN ≤ i := by
    intro i hi
    have hT : (geo NN 72 <<< (13 * NN)).testBit i = true := by
      rw [hE, nl, Nat.testBit_and, Bool.and_eq_true] at hi; exact hi.2
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hT
    obtain ⟨t1, t2⟩ := hT
    have t2 : (1 * geo NN 72).testBit (i - 13 * NN) = true := by rwa [one_mul]
    have h1 : 1 < 2 ^ NN := Nat.one_lt_two_pow (by omega)
    have hlt := bit_lt (mul_geo_lt h1 72) t2
    rw [mul_geo h1 _ _ hlt] at t2
    have t2 := one_bit t2
    refine ⟨?_, by omega, t1⟩
    have : (i - 13 * NN + NN * 13) % NN = 0 := by rw [Nat.add_mul_mod_self_left]; exact t2
    rwa [Nat.mul_comm NN, Nat.sub_add_cancel t1] at this
  have h : ((E % GMD) >>> 1).testBit p = true := h
  rw [Nat.testBit_shiftRight, GMD_eq] at h
  have hp := gather (Q := 85) (by omega) (fun i hi => ⟨(hbits i hi).1, (hbits i hi).2.1⟩) h
  obtain ⟨_, b2, b3⟩ := hbits _ hp
  have p1 : 12 ≤ p := by
    by_contra hc
    have : NN * (1 + p) ≤ NN * 12 := Nat.mul_le_mul_left _ (by omega)
    omega
  have p2 : p < 84 := by
    by_contra hc
    have : NN * 85 ≤ NN * (1 + p) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hp : E.testBit (NN * p + NN) = true := by rwa [show NN * p + NN = NN * (1 + p) by ring]
  rw [hE, nl, nl, Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at hp
  obtain ⟨⟨hx, hy⟩, _⟩ := hp
  have hk := List.all_eq_true.1 lanes_ok p (List.mem_range.2 p2)
  simp only [laneOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
  obtain ⟨x, hx1, hx2⟩ := laneC p2 hk.1.1.1.2 hk.1.1.2 hx
  obtain ⟨y, hy1, hy2⟩ := laneC p2 hk.1.2 hk.2 hy
  have gb : ∀ b, b < NN → G.testBit (NN * p + b) = true → F.testBit (NN * (p % 12) + b) = true ∧ F.testBit (NN * (p % 13) + b) = true := by
    intro b hb hgb
    rw [hG, nl, Nat.testBit_and, Bool.and_eq_true] at hgb
    obtain ⟨g1, g2⟩ := hgb
    have hlt : NN * p + b < NN * 84 := by
      have : NN * (p + 1) ≤ NN * 84 := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have g1 : (dbl (4 * (NN * 12)) (dbl (2 * (NN * 12)) (dbl (NN * 12) F))).testBit (NN * p + b) = true := by
      have e1 : LN4 = 4 * (NN * 12) := by change 48 * NN = _; ring
      have e2 : LN2 = 2 * (NN * 12) := by change 24 * NN = _; ring
      have e3 : LNN = NN * 12 := by change 12 * NN = _; ring
      rwa [e1, e2, e3] at g1
    have g2 : (dbl (4 * (NN * 13)) (dbl (2 * (NN * 13)) (dbl (NN * 13) F))).testBit (NN * p + b) = true := by
      have e1 : LM4 = 4 * (NN * 13) := by change 52 * NN = _; ring
      have e2 : LM2 = 2 * (NN * 13) := by change 26 * NN = _; ring
      have e3 : LM1 = NN * 13 := by change 13 * NN = _; ring
      rwa [e1, e2, e3] at g2
    rw [rep3 hF1 (by omega), laneM hb] at g1
    rw [rep3 (lt_of_lt_of_le hF1 (Nat.pow_le_pow_right (by omega) (by omega))) (by omega), laneM hb] at g2
    exact ⟨g1, g2⟩
  have big : ∀ {H : ℕ}, H < 2 ^ NN → ∀ {b : ℕ}, b < NN → (Nat.mul H (geo NN 84)).testBit (NN * p + b) = true → H.testBit b = true := by
    intro H hH b hb hh
    have hh : (H * geo NN 84).testBit (NN * p + b) = true := hh
    rw [mul_geo hH _ _ (bit_lt (mul_geo_lt hH 84) hh), Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hh
    exact hh
  have fin : ∀ {L : List (ℕ × ℕ)} {H : ℕ}, L.all segOk = true → L.all segOkR = true → H < 2 ^ NN → H = bitsOf L → ∀ {x : ℕ}, x < NN →
      (Nat.land G (Nat.mul H (geo NN 84))).testBit (NN * p + x) = true → ∃ a b, Pos v a (p % 13) ∧ Pos v b (p % 12) ∧
      ∃ s ∈ L, ∃ i1 i2, s.1 < i1 ∧ i1 < s.2 ∧ s.1 < i2 ∧ i2 < s.2 ∧ (Nat.land (sp d l a.s) o).testBit i1 = true ∧ (Nat.land (sp d l b.s) o).testBit i2 = true := by
    intro L H q1 q2 q3 q4 x q5 q6
    rw [nl, Nat.testBit_and, Bool.and_eq_true] at q6
    obtain ⟨g1, g2⟩ := gb x q5 q6.1
    have hb := big q3 q5 q6.2
    rw [q4] at hb
    obtain ⟨s, hs, rfl⟩ := bitsOf_bit hb
    obtain ⟨b, i2, w1, w2, w3, w4⟩ := flagR hl ho q1 q2 hs (Nat.mod_lt _ (by omega)) g1
    have hp13 : p % 13 < 12 := by
      by_contra hc
      have e : p % 13 = 12 := by omega
      rw [e] at g2
      have := bit_lt hF1 g2
      omega
    obtain ⟨a, i1, v1, v2, v3, v4⟩ := flagR hl ho q1 q2 hs hp13 g2
    exact ⟨a, b, v1, w1, s, hs, i1, i2, v2, v3, w2, w3, v4, w4⟩
  obtain ⟨a, b, r1, r2, r3⟩ := fin segX_ok segXR_ok hHX HX_eq hx1 hx2
  obtain ⟨a', b', r4, r5, r6⟩ := fin segY_ok segYR_ok hHY HY_eq hy1 hy2
  obtain rfl := r4.uniq r1
  obtain rfl := r5.uniq r2
  exact ⟨p1, p2, a', b', r1, r2, r3, r6⟩
lemma f12_bit {w x : ℕ} (h : (f12 w).testBit x = true) : x < 12 ∧ ∃ k < 8, w.testBit (12 * k + x) = true := by
  have h : ((((w ||| w >>> 48) ||| (w ||| w >>> 48) >>> 24) ||| ((w ||| w >>> 48) ||| (w ||| w >>> 48) >>> 24) >>> 12) &&& (2 ^ 12 - 1)).testBit x = true := h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h := h.1
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact ⟨0, by omega, by simpa using h⟩
  · exact ⟨4, by omega, by convert h using 2⟩
  · exact ⟨2, by omega, by convert h using 2⟩
  · exact ⟨6, by omega, by convert h using 2; omega⟩
  · exact ⟨1, by omega, by convert h using 2⟩
  · exact ⟨5, by omega, by convert h using 2; omega⟩
  · exact ⟨3, by omega, by convert h using 2; omega⟩
  · exact ⟨7, by omega, by convert h using 2; omega⟩
lemma f13_bit {w x : ℕ} (h : (f13 w).testBit x = true) : x < 12 ∧ ∃ k < 8, w.testBit (13 * k + x) = true := by
  have h : ((((w ||| w >>> 52) ||| (w ||| w >>> 52) >>> 26) ||| ((w ||| w >>> 52) ||| (w ||| w >>> 52) >>> 26) >>> 13) &&& (2 ^ 12 - 1)).testBit x = true := h
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h := h.1
  simp only [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
  rcases h with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact ⟨0, by omega, by simpa using h⟩
  · exact ⟨4, by omega, by convert h using 2⟩
  · exact ⟨2, by omega, by convert h using 2⟩
  · exact ⟨6, by omega, by convert h using 2; omega⟩
  · exact ⟨1, by omega, by convert h using 2⟩
  · exact ⟨5, by omega, by convert h using 2; omega⟩
  · exact ⟨3, by omega, by convert h using 2; omega⟩
  · exact ⟨7, by omega, by convert h using 2; omega⟩
lemma Adj.symm {e x y : ℕ} (h : Adj e x y) : Adj e y x := by
  obtain ⟨p, hp, h⟩ := h; exact ⟨p, hp, h.symm⟩
lemma Adj.ne {e x y : ℕ} (he : Eb e) (h : Adj e x y) : x ≠ y := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨h1, h2⟩ := he p hp
  have key : ∀ p < 84, 12 ≤ p → p % 13 ≠ p % 12 := by decide
  have := key p h2 h1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · exact this.symm
lemma nbr_adj {e S x : ℕ} (he : Eb e) (hS : S < 2 ^ 12) (h : (nbr e S).testBit x = true) : x < 12 ∧ ∃ y, S.testBit y = true ∧ Adj e x y := by
  have h : (f12 (e &&& S * 302268352895954163081217) ||| f13 (e &&& S * 4723519685917965029377)).testBit x = true := h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨h1, k, hk, h2⟩ := f12_bit h
    rw [Nat.testBit_and, Bool.and_eq_true, ← geo13] at h2
    have hp := he _ h2.1
    rw [mul_geo (lt_of_lt_of_le hS (by norm_num)) 7 _ (by omega)] at h2
    exact ⟨h1, _, h2.2, _, h2.1, Or.inr ⟨rfl, by omega⟩⟩
  · obtain ⟨h1, k, hk, h2⟩ := f13_bit h
    rw [Nat.testBit_and, Bool.and_eq_true, ← geo12] at h2
    have hp := he _ h2.1
    rw [mul_geo hS 7 _ (by omega)] at h2
    exact ⟨h1, _, h2.2, _, h2.1, Or.inl ⟨by omega, rfl⟩⟩
lemma nbr_lt {e S : ℕ} : nbr e S < 2 ^ 12 := by
  refine lt_of_bits fun i hi => ?_
  have h : (f12 (e &&& S * 302268352895954163081217) ||| f13 (e &&& S * 4723519685917965029377)).testBit i = true := hi
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (f12_bit h).1
  · exact (f13_bit h).1
lemma bfs_ok {e : ℕ} (he : Eb e) {c : ℕ → Bool} (hc : Pc e c) {κ : Bool} {k : ℕ → Bool} (hk : ∀ C, k C = false) :
    ∀ fuel A B, A < 2 ^ 12 → B < 2 ^ 12 → (∀ y, A.testBit y = true → c y = κ) → (∀ y, B.testBit y = true → c y = !κ) → bfs e fuel A B k = false := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro A B hA hB cA cB
    change (st (Nat.lor A (nbr e B)) fun a => st (Nat.lor B (nbr e a)) fun b => Bool.rec (motive := fun _ => Bool) true
      (Bool.rec (motive := fun _ => Bool) (bfs e fuel a b k) (k (Nat.lor a b)) (Nat.beq (Nat.lor A B) (Nat.lor a b))) (Nat.beq (Nat.land a b) 0)) = false
    rw [st_eq, st_eq, bR, bR]
    set a := Nat.lor A (nbr e B) with ha
    set b := Nat.lor B (nbr e a) with hb
    have ha1 : a < 2 ^ 12 := by rw [ha]; exact Nat.or_lt_two_pow hA nbr_lt
    have hb1 : b < 2 ^ 12 := by rw [hb]; exact Nat.or_lt_two_pow hB nbr_lt
    have ca : ∀ y, a.testBit y = true → c y = κ := by
      intro y hy
      rw [ha, no, Nat.testBit_or, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · exact cA y hy
      · obtain ⟨_, z, hz, hadj⟩ := nbr_adj he hB hy
        have := hc _ _ hadj; rw [cB z hz] at this
        cases h : c y <;> cases κ <;> simp_all
    have cb : ∀ y, b.testBit y = true → c y = !κ := by
      intro y hy
      rw [hb, no, Nat.testBit_or, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · exact cB y hy
      · obtain ⟨_, z, hz, hadj⟩ := nbr_adj he ha1 hy
        have := hc _ _ hadj; rw [ca z hz] at this
        cases h : c y <;> cases κ <;> simp_all
    have h0 : Nat.beq (Nat.land a b) 0 = true := by
      rw [Nat.beq_eq]
      by_contra hne
      obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero hne
      rw [nl, Nat.testBit_and, Bool.and_eq_true] at hy
      have e1 := ca y hy.1; have e2 := cb y hy.2
      rw [e1] at e2; cases κ <;> simp at e2
    rw [h0, cond_true, ih a b ha1 hb1 ca cb, hk]
    cases Nat.beq (Nat.lor A B) (Nat.lor a b) <;> rfl
lemma pow_bit {j y : ℕ} (h : (2 ^ j).testBit y = true) : y = j := by
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h; exact h.symm
lemma nonb_ok {e : ℕ} (he : Eb e) {c : ℕ → Bool} (hc : Pc e c) : ∀ fuel r, nonb e fuel r = false := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro r
    change (Bool.rec (motive := fun _ => Bool) (bfs e 12 (Nat.gcd r 2048) 0 (fun c => nonb e fuel (Nat.sub r (Nat.land r c)))) false (Nat.beq r 0)) = false
    rw [bR]
    have : bfs e 12 (Nat.gcd r 2048) 0 (fun c => nonb e fuel (Nat.sub r (Nat.land r c))) = false := by
      obtain ⟨j, hj, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show Nat.gcd r 2048 ∣ 2 ^ 11 from Nat.gcd_dvd_right r 2048)
      rw [hg]
      refine bfs_ok he hc (κ := c j) (fun C => ih _) 12 _ _ (Nat.pow_lt_pow_right (by omega) (by omega)) (by norm_num) ?_ (by simp)
      intro y hy; rw [pow_bit hy]
    rw [this]; cases Nat.beq r 0 <;> rfl
lemma nonbip_ok {e : ℕ} (he : Eb e) {c : ℕ → Bool} (hc : Pc e c) : nonbip e = false := nonb_ok he hc _ _
lemma del_bit {e j p : ℕ} (he : Eb e) (h : (del e (2 ^ j)).testBit p = true) : e.testBit p = true ∧ p % 13 ≠ j ∧ p % 12 ≠ j := by
  have h : ((e ||| tch (2 ^ j)) ^^^ tch (2 ^ j)).testBit p = true := h
  rw [Nat.testBit_xor, Nat.testBit_or] at h
  have hT : (tch (2 ^ j)).testBit p = false := by
    cases hb : (tch (2 ^ j)).testBit p with
    | false => rfl
    | true => rw [hb] at h; simp at h
  rw [hT] at h
  have hep : e.testBit p = true := by simpa using h
  have hp := he p hep
  have hT : (2 ^ j * 302268352895954163081217 ||| 2 ^ j * 4723519685917965029377).testBit p = false := hT
  rw [Nat.testBit_or, Bool.or_eq_false_iff] at hT
  refine ⟨hep, fun hj => ?_, fun hj => ?_⟩
  · have h1 := hT.1
    have hlt : j < 13 := by omega
    rw [← geo13, mul_geo (Nat.pow_lt_pow_right (by omega) hlt) 7 _ (by omega), hj, Nat.testBit_two_pow_self] at h1
    simp at h1
  · have h1 := hT.2
    have hlt : j < 12 := by omega
    rw [← geo12, mul_geo (Nat.pow_lt_pow_right (by omega) hlt) 7 _ (by omega), hj, Nat.testBit_two_pow_self] at h1
    simp at h1
lemma del_Eb {e j : ℕ} (he : Eb e) : Eb (del e (2 ^ j)) := fun p hp => he p (del_bit he hp).1
lemma del_adj {e j x y : ℕ} (he : Eb e) (h : Adj (del e (2 ^ j)) x y) : Adj e x y ∧ x ≠ j ∧ y ≠ j := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := del_bit he hp
  refine ⟨⟨p, h1, h⟩, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h2, h3⟩
  · exact ⟨h3, h2⟩
lemma ne0_adj {e : ℕ} (h : ne0 e = true) : ∃ x y, Adj e x y := by
  unfold ne0 at h
  rw [bR] at h
  cases h0 : Nat.beq e 0 with
  | true => rw [h0] at h; simp at h
  | false =>
    have hne : e ≠ 0 := fun e0 => by rw [e0] at h0; simp at h0
    obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero hne
    exact ⟨_, _, p, hp, Or.inl ⟨rfl, rfl⟩⟩
lemma gcd_bit {M : ℕ} (h0 : M ≠ 0) (h1 : M < 2 ^ 12) : ∃ k, k < 12 ∧ Nat.gcd M 4096 = 2 ^ k ∧ M.testBit k = true := by
  obtain ⟨k, hk, hg⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show Nat.gcd M 4096 ∣ 2 ^ 12 from Nat.gcd_dvd_right M 4096)
  have hd : 2 ^ k ∣ M := hg ▸ Nat.gcd_dvd_left M 4096
  have hk12 : k < 12 := by
    by_contra hc
    have : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd
    omega
  refine ⟨k, hk12, hg, ?_⟩
  by_contra hb
  have hb : M.testBit k = false := by simpa using hb
  have h2 : 2 ^ (k + 1) ∣ M := by
    obtain ⟨q, rfl⟩ := hd
    have hq : (2 ^ k * q + 0).testBit k = q.testBit 0 := by
      rw [Nat.testBit_two_pow_mul_add _ (by positivity)]; simp
    rw [Nat.add_zero] at hq
    rw [hq, Nat.testBit_zero] at hb
    have : q % 2 = 0 := by simp at hb; omega
    obtain ⟨r, rfl⟩ := Nat.dvd_of_mod_eq_zero this
    exact ⟨r, by rw [pow_succ]; ring⟩
  have h3 : 2 ^ (k + 1) ∣ Nat.gcd M 4096 := Nat.dvd_gcd h2 (by
    change 2 ^ (k + 1) ∣ 2 ^ 12
    exact pow_dvd_pow 2 (by omega))
  rw [hg] at h3
  have := Nat.le_of_dvd (by positivity) h3
  rw [pow_succ] at this
  have : 0 < 2 ^ k := by positivity
  omega
lemma bRn (c : Bool) (e t : ℕ) : (Bool.rec (motive := fun _ => ℕ) e t c : ℕ) = bif c then t else e := by cases c <;> rfl
lemma tri_ok {e : ℕ} (he : Eb e) : ∀ fuel r, tri e fuel r = 0 ∨ ∃ x y z, Adj e x y ∧ Adj e x z ∧ Adj e y z ∧ tri e fuel r = 2 ^ x ||| 2 ^ y ||| 2 ^ z := by
  intro fuel
  induction fuel with
  | zero => intro r; exact Or.inl rfl
  | succ fuel ih =>
    intro r
    have e0 : tri e (fuel + 1) r = bif Nat.beq r 0 then 0 else tri1 e (Nat.gcd r 2048) (tri e fuel (Nat.sub r (Nat.gcd r 2048))) := by
      change Bool.rec (motive := fun _ => Nat) (tri1 e (Nat.gcd r 2048) (tri e fuel (Nat.sub r (Nat.gcd r 2048)))) 0 (Nat.beq r 0) = _
      rw [bRn]
    rw [e0]
    cases hr : Nat.beq r 0 with
    | true => exact Or.inl rfl
    | false =>
      rw [cond_false]
      obtain ⟨x, hx, hgx⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (show Nat.gcd r 2048 ∣ 2 ^ 11 from Nat.gcd_dvd_right r 2048)
      have hrest := ih (Nat.sub r (Nat.gcd r 2048))
      generalize tri e fuel (Nat.sub r (Nat.gcd r 2048)) = rest at hrest ⊢
      rw [hgx]
      have hi : 2 ^ x < 2 ^ 12 := Nat.pow_lt_pow_right (by omega) (by omega)
      simp only [tri1, tri2, tri3, tri4, tri5, bRn]
      cases hM : Nat.beq (Nat.land (nbr e (nbr e (2 ^ x))) (nbr e (2 ^ x))) 0 with
      | true => rw [cond_true]; exact hrest
      | false =>
        rw [cond_false]
        have hM0 : nbr e (nbr e (2 ^ x)) &&& nbr e (2 ^ x) ≠ 0 := fun h => by rw [nl, h] at hM; simp at hM
        obtain ⟨y, hy, hgy, hby⟩ := gcd_bit hM0 (lt_of_le_of_lt Nat.and_le_left nbr_lt)
        rw [Nat.testBit_and, Bool.and_eq_true] at hby
        obtain ⟨_, x', hx', axy⟩ := nbr_adj he hi hby.2
        obtain rfl := pow_bit hx'
        have hgy' : Nat.gcd (Nat.land (nbr e (nbr e (2 ^ x'))) (nbr e (2 ^ x'))) 4096 = 2 ^ y := hgy
        rw [hgy']
        cases hL : Nat.beq (Nat.land (nbr e (2 ^ y)) (nbr e (2 ^ x'))) 0 with
        | true => rw [cond_true]; exact hrest
        | false =>
          rw [cond_false]
          have hz0 : nbr e (2 ^ y) &&& nbr e (2 ^ x') ≠ 0 := fun h => by rw [nl, h] at hL; simp at hL
          obtain ⟨z, hz, hgz, hbz⟩ := gcd_bit hz0 (lt_of_le_of_lt Nat.and_le_left nbr_lt)
          rw [Nat.testBit_and, Bool.and_eq_true] at hbz
          obtain ⟨_, y', hy', azy⟩ := nbr_adj he (Nat.pow_lt_pow_right (by omega) hy) hbz.1
          obtain rfl := pow_bit hy'
          obtain ⟨_, x'', hx'', azx⟩ := nbr_adj he hi hbz.2
          obtain rfl := pow_bit hx''
          have hgz' : Nat.gcd (Nat.land (nbr e (2 ^ y')) (nbr e (2 ^ x''))) 4096 = 2 ^ z := hgz
          exact Or.inr ⟨x'', y', z, axy.symm, azx.symm, azy.symm, by rw [hgz']; rfl⟩
lemma pos_cons {x w : W} {t : List W} {i : ℕ} (h : Pos (x :: t) w i) : (w = x ∧ i = t.length) ∨ Pos t w i := by
  obtain ⟨pre, t', e, rfl⟩ := h
  cases pre with
  | nil => simp only [List.nil_append, List.cons.injEq] at e; exact Or.inl ⟨e.1.symm, by rw [e.2]⟩
  | cons y pre => simp only [List.cons_append, List.cons.injEq] at e; exact Or.inr ⟨pre, t', e.2, rfl⟩
lemma pos_inj {v : List W} (hv : (v.map W.s).Nodup) {a b : W} {i j : ℕ} (ha : Pos v a i) (hb : Pos v b j) (e : a.s = b.s) : i = j := by
  induction v with
  | nil => obtain ⟨p, t, h, _⟩ := ha; simp at h
  | cons x t ih =>
    rw [List.map_cons, List.nodup_cons] at hv
    rcases pos_cons ha with ⟨rfl, rfl⟩ | ha' <;> rcases pos_cons hb with ⟨rfl, rfl⟩ | hb'
    · rfl
    · exact absurd (List.mem_map.2 ⟨b, hb'.mem, e.symm⟩) hv.1
    · exact absurd (List.mem_map.2 ⟨a, ha'.mem, e⟩) hv.1
    · exact ih hv.2 ha' hb'
lemma pos_ex {v : List W} {w : W} (h : w ∈ v) : ∃ i, Pos v w i := by
  obtain ⟨p, t, rfl⟩ := List.append_of_mem h
  exact ⟨_, p, t, rfl, rfl⟩
lemma Eb_edg {l o : ℕ} (hl : ∀ i, l.testBit i = true → AA.testBit i = true) (ho : ∀ i, o.testBit i = true → l.testBit i = true)
    {d : Bool} {v : List W} : Eb (edg d l o v) := fun p hp => by
  obtain ⟨h1, h2, _⟩ := edg_spec hl ho hp; exact ⟨h1, h2⟩
lemma he' (t : ℕ) : pos' t = true ∨ t = 0 := by
  rcases Nat.eq_zero_or_pos t with h | h
  · exact Or.inr h
  · exact Or.inl (by simp [pos', h])
section keep
variable {m T : ℕ}
lemma keep_col {d : Bool} {a b k0 t : ℕ} {S S1 : Finset ℕ} (hb : Bi R d a b S S1) (hl : Live R m T k0 t S1) (hm : Min R m T (k0 + 1) t S) (ha : a ∈ S1) (hbn : b ∉ S1) :
    ∃ (x : ℕ) (g : ℕ → ℕ), S.card + t + x = k0 + 1 ∧ (∀ p ∈ S, p ≠ a → g p ≤ x) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ a → q ≠ a → p ≠ q → Ht NN m T (pos' t) S p q → g p ≠ g q := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := id hb
  have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U := fun h => hfS (by simp [h])
  have haU : a ∈ U := by
    rcases Finset.mem_insert.1 ha with h | h
    · exact absurd (show op d a b ∈ insert a (insert b U) by rw [← h]; simp) hfS
    · exact h
  have hbU : b ∉ U := fun h => hbn (by simp [h])
  have eS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (by simp [haU])
  obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he' t)
  rw [Finset.card_insert_of_notMem hf] at h1
  refine ⟨x, fun p => f (if p = a ∨ p = b then op d a b else p), ?_, fun p hp _ => h2 _ (phi_mem hp), ?_⟩
  · rw [eS, Finset.card_insert_of_notMem hbU]; exact h1
  · intro p hp q hq hpa hqa hpq hh
    have hh' := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun _ => hbU) (fun e => absurd e hqa) (fun _ => hbU) hh
    refine h3 _ (phi_mem hp) _ (phi_mem hq) ?_ hh'
    simp only [hpa, hqa, false_or]
    have h1' : p = b ∨ p ∈ U := by simp at hp; grind
    have h2' : q = b ∨ q ∈ U := by simp at hq; grind
    split_ifs with r s s
    · exact absurd (r.trans s.symm) hpq
    · intro e; exact hf (e ▸ h2'.resolve_left s)
    · intro e; exact hf (e ▸ h1'.resolve_left r)
    · exact hpq
lemma keep_col2 {d : Bool} {a b k0 t : ℕ} {S S1 : Finset ℕ} (hb : Bi R d a b S S1) (hl : Live R m T k0 t S1) (hm : Min R m T (k0 + 1) t S) (ha : a ∈ S1) (hbn : b ∈ S1) :
    ∃ (x : ℕ) (g : ℕ → ℕ), S.card + t + x + 1 = k0 + 1 ∧ (∀ p ∈ S, p ≠ a → p ≠ b → g p ≤ x) ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ a → p ≠ b → q ≠ a → q ≠ b → p ≠ q → Ht NN m T (pos' t) S p q → g p ≠ g q := by
  obtain ⟨hab, U, rfl, rfl, hal⟩ := id hb
  have hfS : op d a b ∉ insert a (insert b U) := fun h => hb.fresh hl hm.2 (sub_C _ _ (by simpa using h))
  have hf : op d a b ∉ U := fun h => hfS (by simp [h])
  have haU : a ∈ U := by
    rcases Finset.mem_insert.1 ha with h | h
    · exact absurd (show op d a b ∈ insert a (insert b U) by rw [← h]; simp) hfS
    · exact h
  have hbU : b ∈ U := by
    rcases Finset.mem_insert.1 hbn with h | h
    · exact absurd (show op d a b ∈ insert a (insert b U) by rw [← h]; simp) hfS
    · exact h
  have eS : insert a (insert b U) = U := by
    rw [Finset.insert_eq_of_mem (by simp [haU]), Finset.insert_eq_of_mem hbU]
  obtain ⟨x, f, h1, h2, h3⟩ := chrom (N := NN) (e := pos' t) hl (hb.min hl hm.2).2 (he' t)
  rw [Finset.card_insert_of_notMem hf] at h1
  refine ⟨x, f, by rw [eS]; omega, ?_, ?_⟩
  · intro p hp hpa hpb
    have := h2 _ (phi_mem (g := op d a b) hp)
    simpa [hpa, hpb] using this
  · intro p hp q hq hpa hpb hqa hqb hpq hh
    have hh' := ht_bi hab (Or.inr rfl) hl hp hq (fun e => absurd e hpa) (fun e => absurd e hpb) (fun e => absurd e hqa) (fun e => absurd e hqb) hh
    have m1 := phi_mem (g := op d a b) hp
    have m2 := phi_mem (g := op d a b) hq
    simp only [hpa, hpb, hqa, hqb, or_self, if_false] at hh' m1 m2
    exact h3 _ m1 _ m2 hpq hh'
end keep
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma Hq_ht {v : List W} {S : Finset ℕ} {d : Bool} (hr : Rep v S) (hgd : ∀ w ∈ v, Good l w.s) {a b : W} (ha : a ∈ v) (hb : b ∈ v)
    (h : Hq false l (wst d l v) a.s b.s) : Ht NN m T d S a.s b.s := by
  obtain ⟨⟨s, hs1, i1, i2, a1, a2, b1, b2, a3, b3⟩, ⟨s', hs2, j1, j2, c1, c2, d1, d2, c3, d3⟩⟩ := h
  have uq : ∀ {w : W} {i : ℕ}, w ∈ v → (Nat.land (sp false l w.s) (wst d l v)).testBit i = true →
      l.testBit i = true ∧ Uq NN d S w.s i ∧ w.s.testBit i = true := by
    intro w i hw hi
    have hi2 := hi
    simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true] at hi2
    obtain ⟨⟨hl, hs⟩, ho⟩ := hi2
    have hsd : sepb NN d w.s i = true := by
      cases d
      · exact hs
      · exact sepb_weak _ hs
    obtain ⟨q1, q2⟩ := uq_of hr hw (d := d) (l := l) (i := i) (by
      simp only [nl, Nat.testBit_and, sp_bit, Bool.and_eq_true]; exact ⟨⟨hl, hsd⟩, ho⟩)
    refine ⟨q1, q2, ?_⟩
    revert hs; simp only [sepb, cond_false]; cases w.s.testBit i <;> simp
  obtain ⟨l1, u1, p1⟩ := uq ha a3
  obtain ⟨l2, u2, p2⟩ := uq hb b3
  obtain ⟨l3, u3, p3⟩ := uq ha c3
  obtain ⟨l4, u4, p4⟩ := uq hb d3
  refine ⟨i1, i2, j1, j2, (X.lg _ l1).1, (X.lg _ l2).1, (X.lg _ l3).1, (X.lg _ l4).1, ?_, ?_, u1, u2, u3, u4, by rw [p1, p3], by rw [p2, p4]⟩
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.mem.1 hw
    exact (hgd w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  · intro w hw; obtain ⟨w', hw', rfl⟩ := hr.mem.1 hw
    exact (hgd w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
lemma Hq_rect {v : List W} {S : Finset ℕ} {t k k' : ℕ} (hr : Rep v S) (hgd : ∀ w ∈ v, Good l w.s) (hm : Min R m T k' t S) (hk : k' ≤ k)
    (hn : v.length + t = k + 1) {a b : W} (ha : a ∈ v) (hb : b ∈ v) (hab : a.s ≠ b.s) (h : Hq (pos' t) l (wst (pos' t) l v) a.s b.s) : False := by
  obtain ⟨⟨s, hs1, i1, i2, a1, a2, b1, b2, a3, b3⟩, ⟨s', hs2, j1, j2, c1, c2, d1, d2, c3, d3⟩⟩ := h
  have hs := hm.size
  have hcard := hr.card
  have hpos : 0 < S.card := hm.1.pos
  have htight : S.card + t = k' + 1 := by omega
  obtain ⟨l1, u1⟩ := uq_of hr ha a3
  obtain ⟨l2, u2⟩ := uq_of hr hb b3
  obtain ⟨l3, u3⟩ := uq_of hr ha c3
  obtain ⟨l4, u4⟩ := uq_of hr hb d3
  have g1 : ∀ w ∈ S, w.testBit i1 = w.testBit i2 := by
    intro w hw; obtain ⟨w', hw', rfl⟩ := hr.mem.1 hw
    exact (hgd w' hw').1 _ _ ⟨s, hs1, a1, a2, b1, b2⟩ l1 l2
  have g2 : ∀ w ∈ S, w.testBit (NN + j1) = w.testBit (NN + j2) := by
    intro w hw; obtain ⟨w', hw', rfl⟩ := hr.mem.1 hw
    exact (hgd w' hw').2 _ _ ⟨s', hs2, c1, c2, d1, d2⟩ l3 l4
  have ma := hr.mem.2 ⟨a, ha, rfl⟩
  have mb := hr.mem.2 ⟨b, hb, rfl⟩
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · have hd' : pos' 0 = false := by simp [pos']
    rw [hd'] at u1 u2 u3 u4
    exact rect0 hm.1 hm.2 (by simpa using htight) (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
      ma mb hab g1 g2 u1 u2 u3 u4
  · have hd' : pos' t = true := by simp [pos', htp]
    rw [hd'] at u1 u2 u3 u4
    exact rect1 hm.1 hm.2 htight (X.lg _ l1).1 (X.lg _ l2).1 (X.lg _ l3).1 (X.lg _ l4).1
      ma mb hab g1 g2 u1 u2 u3 u4
lemma adj_ht {v : List W} {S : Finset ℕ} {d : Bool} (hr : Rep v S) (hgd : ∀ w ∈ v, Good l w.s) {x y : ℕ} (h : Adj (edg false l (wst d l v) v) x y) :
    ∃ a b, Pos v a x ∧ Pos v b y ∧ a.s ≠ b.s ∧ Ht NN m T d S a.s b.s := by
  have hl : ∀ i, l.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i hi).2
  have hadj := h.ne (Eb_edg hl (fun i hi => wst_sub hi))
  obtain ⟨p, hp, hxy⟩ := h
  obtain ⟨_, _, a, b, pa, pb, hq⟩ := edg_spec hl (fun i hi => wst_sub hi) hp
  have hh := Hq_ht X hr hgd pa.mem pb.mem hq
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, b, pa, pb, fun e => hadj (pos_inj hr.1 pa pb e), hh⟩
  · exact ⟨b, a, pb, pa, fun e => hadj (pos_inj hr.1 pb pa e), hh.symm⟩
omit X in
open Classical in
lemma pc_of {v : List W} {A : ℕ → ℕ → Prop} {Q : W → Prop} (f : ℕ → ℕ) (h1 : ∀ w ∈ v, Q w → f w.s ≤ 1)
    (h2 : ∀ x y, A x y → ∃ a b, Pos v a x ∧ Pos v b y ∧ Q a ∧ Q b ∧ f a.s ≠ f b.s) :
    ∀ x y, A x y → decide (∃ w, Pos v w x ∧ f w.s = 1) ≠ decide (∃ w, Pos v w y ∧ f w.s = 1) := by
  intro x y hxy
  obtain ⟨a, b, pa, pb, qa, qb, hf⟩ := h2 x y hxy
  have val : ∀ {w i}, Pos v w i → ((∃ w, Pos v w i ∧ f w.s = 1) ↔ f w.s = 1) := by
    intro w i hw
    constructor
    · rintro ⟨w', hw', h⟩; rwa [hw.uniq hw']
    · intro h; exact ⟨w, hw, h⟩
  have e1 := h1 a pa.mem qa; have e2 := h1 b pb.mem qb
  simp only [val pa, val pb]
  intro hc
  have hc' : (f a.s = 1) ↔ (f b.s = 1) := by simpa using hc
  omega
end sound
section kp
variable {m T k k' t : ℕ} {v : List W} {S : Finset ℕ}
lemma tst1_kp {h : ℕ} (hEb : Eb h) (hr : Rep v S) (hm : Min R m T k' t S) (hk : k' ≤ k) (hn : v.length + t = k)
    (hadj : ∀ x y, Adj h x y → ∃ a b, Pos v a x ∧ Pos v b y ∧ a.s ≠ b.s ∧ Ht NN m T (pos' t) S a.s b.s) :
    ∃ (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool), (∀ F, tst1 h F = F κ κ2) ∧ KP R m T k' t S v κ κ2 := by
  classical
  have hcard := hr.card
  have mem : ∀ {w i}, Pos v w i → w.s ∈ S := fun hw => hr.mem.2 ⟨_, hw.mem, rfl⟩
  have pne : ∀ {a b i j}, Pos v a i → Pos v b j → i ≠ j → a.s ≠ b.s := fun ha hb hij e => hij (pos_inj hr.1 ha hb e)
  have hb : nonbip h = false := by
    obtain ⟨x, f, q1, q2, q3⟩ := chrom (N := NN) (e := pos' t) hm.1 hm.2 (he' t)
    refine nonbip_ok hEb (c := fun i => decide (∃ w, Pos v w i ∧ f w.s = 1)) (pc_of (v := v) (Q := fun _ => True) f (fun w hw _ => ?_) fun x y hxy => ?_)
    · have := q2 w.s (hr.mem.2 ⟨w, hw, rfl⟩); omega
    · obtain ⟨a, b, pa, pb, hne, hht⟩ := hadj x y hxy
      exact ⟨a, b, pa, pb, trivial, trivial, q3 _ (mem pa) _ (mem pb) hne hht⟩
  refine ⟨fun i => ne0 (del h i), kT2, fun F => ?_, ?_, ?_⟩
  · unfold tst1; rw [hb]
  · rintro d a b S1 k0 rfl hbi hlv ha hbn w i hw rfl
    by_contra hc
    obtain ⟨x, y, hxy⟩ := ne0_adj (by simpa using hc)
    obtain ⟨hxy, hx, hy⟩ := del_adj hEb hxy
    obtain ⟨a', b', pa, pb, hne, hht⟩ := hadj x y hxy
    obtain ⟨x0, g, g1, g2, g3⟩ := keep_col hbi hlv hm ha hbn
    have e1 := g2 _ (mem pa) (pne pa hw hx)
    have e2 := g2 _ (mem pb) (pne pb hw hy)
    have := g3 _ (mem pa) _ (mem pb) (pne pa hw hx) (pne pb hw hy) hne hht
    omega
  · rintro d a b S1 k0 rfl hbi hlv ha hbn
    obtain ⟨x0, g, g1, _⟩ := keep_col2 hbi hlv hm ha hbn
    omega
lemma tst2_kp {h : ℕ} (hEb : Eb h) (hr : Rep v S) (hm : Min R m T k' t S) (hk : k' ≤ k) (hn : v.length + t + 1 = k)
    (hadj : ∀ x y, Adj h x y → ∃ a b, Pos v a x ∧ Pos v b y ∧ a.s ≠ b.s ∧ Ht NN m T (pos' t) S a.s b.s) :
    ∃ (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool), (∀ F, tst2 h F = F κ κ2) ∧ KP R m T k' t S v κ κ2 := by
  classical
  have hcard := hr.card
  have mem : ∀ {w i}, Pos v w i → w.s ∈ S := fun hw => hr.mem.2 ⟨_, hw.mem, rfl⟩
  have pne : ∀ {a b i j}, Pos v a i → Pos v b j → i ≠ j → a.s ≠ b.s := fun ha hb hij e => hij (pos_inj hr.1 ha hb e)
  have c1 : ∀ {d : Bool} {a b : ℕ} {S1 : Finset ℕ} {k0 : ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → a ∈ S1 → b ∉ S1 →
      ∀ w i, Pos v w i → w.s = a → ∃ c : ℕ → Bool, ∀ x y, (Adj h x y ∧ x ≠ i ∧ y ≠ i) → c x ≠ c y := by
    rintro d a b S1 k0 rfl hbi hlv ha hbn w i hw rfl
    obtain ⟨x0, g, g1, g2, g3⟩ := keep_col hbi hlv hm ha hbn
    refine ⟨fun i => decide (∃ w, Pos v w i ∧ g w.s = 1), pc_of (v := v) (Q := fun x => x.s ≠ w.s) g (fun x hx hq => ?_) fun x y hxy => ?_⟩
    · have := g2 x.s (hr.mem.2 ⟨x, hx, rfl⟩) hq; omega
    · obtain ⟨hxy, hx, hy⟩ := hxy
      obtain ⟨a', b', pa, pb, hne, hht⟩ := hadj x y hxy
      exact ⟨a', b', pa, pb, pne pa hw hx, pne pb hw hy, g3 _ (mem pa) _ (mem pb) (pne pa hw hx) (pne pb hw hy) hne hht⟩
  have c2 : ∀ {d : Bool} {a b : ℕ} {S1 : Finset ℕ} {k0 : ℕ}, k' = k0 + 1 → Bi R d a b S S1 → Live R m T k0 t S1 → a ∈ S1 → b ∈ S1 →
      ∀ wa i wb j, Pos v wa i → wa.s = a → Pos v wb j → wb.s = b → ∀ x y, Adj h x y → x ≠ i → x ≠ j → y ≠ i → y ≠ j → False := by
    rintro d a b S1 k0 rfl hbi hlv ha hbn wa i wb j hwa rfl hwb rfl x y hxy xi xj yi yj
    obtain ⟨x0, g, g1, g2, g3⟩ := keep_col2 hbi hlv hm ha hbn
    obtain ⟨a', b', pa, pb, hne, hht⟩ := hadj x y hxy
    have e1 := g2 _ (mem pa) (pne pa hwa xi) (pne pa hwb xj)
    have e2 := g2 _ (mem pb) (pne pb hwa yi) (pne pb hwb yj)
    have := g3 _ (mem pa) _ (mem pb) (pne pa hwa xi) (pne pa hwb xj) (pne pb hwa yi) (pne pb hwb yj) hne hht
    omega
  have k1ok : ∀ {i}, (∃ c : ℕ → Bool, ∀ x y, (Adj h x y ∧ x ≠ i ∧ y ≠ i) → c x ≠ c y) → nonbip (del h (2 ^ i)) = false :=
    fun ⟨c, hc⟩ => nonbip_ok (del_Eb hEb) (c := c) fun x y hxy => hc x y (del_adj hEb hxy)
  have k2ok : ∀ {i j}, (∀ x y, Adj h x y → x ≠ i → x ≠ j → y ≠ i → y ≠ j → False) → ne0 (del (del h (2 ^ i)) (2 ^ j)) = false := by
    intro i j hn
    by_contra hc
    obtain ⟨x, y, hxy⟩ := ne0_adj (by simpa using hc)
    obtain ⟨hxy, xj, yj⟩ := del_adj (del_Eb hEb) hxy
    obtain ⟨hxy, xi, yi⟩ := del_adj hEb hxy
    exact hn x y hxy xi xj yi yj
  rcases tri_ok hEb 12 (f12 h) with hT | ⟨x, y, z, axy, axz, ayz, hT⟩
  · refine ⟨k1 h, k2 h, fun F => ?_, ?_, ?_⟩
    · unfold tst2; rw [st_eq, hT]; rfl
    · intro d a b S1 k0 q1 q2 q3 q4 q5 w i q6 q7
      exact k1ok (c1 q1 q2 q3 q4 q5 w i q6 q7)
    · intro d a b S1 k0 q1 q2 q3 q4 q5 wa i wb j q6 q7 q8 q9
      exact k2ok (c2 q1 q2 q3 q4 q5 wa i wb j q6 q7 q8 q9)
  · generalize hTm : tri h 12 (f12 h) = Tm at hT
    have hT0 : Nat.beq Tm 0 = false := by
      rw [hT]
      refine Bool.eq_false_iff.2 fun hc => ?_
      have hc := Nat.eq_of_beq_eq_true hc
      have : (2 ^ x ||| 2 ^ y ||| 2 ^ z).testBit x = true := by simp [Nat.testBit_or, Nat.testBit_two_pow_self]
      rw [hc] at this; simp at this
    have bT : ∀ i, Tm.testBit i = true ↔ (i = x ∨ i = y ∨ i = z) := by
      intro i
      rw [hT]
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((q | q) | q)
        · exact Or.inl q.symm
        · exact Or.inr (Or.inl q.symm)
        · exact Or.inr (Or.inr q.symm)
      · rintro (q | q | q)
        · exact Or.inl (Or.inl q.symm)
        · exact Or.inl (Or.inr q.symm)
        · exact Or.inr q.symm
    have nxy := axy.ne hEb; have nxz := axz.ne hEb; have nyz := ayz.ne hEb
    refine ⟨k3 h Tm, k4 h Tm, fun F => ?_, ?_, ?_⟩
    · unfold tst2; rw [st_eq]; beta_reduce; rw [hTm, bR, hT0]; rfl
    · intro d a b S1 k0 q1 q2 q3 q4 q5 w i q6 q7
      obtain ⟨c, hc⟩ := c1 q1 q2 q3 q4 q5 w i q6 q7
      unfold k3
      rw [bR, k1ok ⟨c, hc⟩]
      cases h0 : Nat.beq (Nat.land (2 ^ i) Tm) 0 with
      | false => rfl
      | true =>
        exfalso
        have h0 : 2 ^ i &&& Tm = 0 := Nat.eq_of_beq_eq_true h0
        have hi : ¬ (i = x ∨ i = y ∨ i = z) := fun hi => by
          have : (2 ^ i &&& Tm).testBit i = true := by rw [Nat.testBit_and, Nat.testBit_two_pow_self, (bT i).2 hi]; rfl
          rw [h0] at this; simp at this
        push Not at hi
        have key : ∀ {p q}, Adj h p q → p ≠ i → q ≠ i → c p ≠ c q := fun hpq hp hq => hc _ _ ⟨hpq, hp, hq⟩
        have e1 := key axy hi.1.symm hi.2.1.symm
        have e2 := key axz hi.1.symm hi.2.2.symm
        have e3 := key ayz hi.2.1.symm hi.2.2.symm
        exact (by decide : ∀ a b d : Bool, a ≠ b → a ≠ d → b ≠ d → False) _ _ _ e1 e2 e3
    · intro d a b S1 k0 q1 q2 q3 q4 q5 wa i wb j q6 q7 q8 q9
      have hn := c2 q1 q2 q3 q4 q5 wa i wb j q6 q7 q8 q9
      unfold k4
      rw [bR, k2ok hn]
      cases h0 : Nat.beq (Nat.land (Nat.lor (2 ^ i) (2 ^ j)) Tm) (Nat.lor (2 ^ i) (2 ^ j)) with
      | true => rfl
      | false =>
        exfalso
        have : ¬ ((i = x ∨ i = y ∨ i = z) ∧ (j = x ∨ j = y ∨ j = z)) := by
          rintro ⟨hi, hj⟩
          have : (2 ^ i ||| 2 ^ j) &&& Tm = 2 ^ i ||| 2 ^ j := by
            apply Nat.eq_of_testBit_eq; intro r
            rw [Nat.testBit_and]
            cases hr : (2 ^ i ||| 2 ^ j).testBit r with
            | false => rfl
            | true =>
              rw [Nat.testBit_or, Bool.or_eq_true] at hr
              rcases hr with hr | hr
              · rw [pow_bit hr, (bT i).2 hi]; rfl
              · rw [pow_bit hr, (bT j).2 hj]; rfl
          have h0 : Nat.beq ((2 ^ i ||| 2 ^ j) &&& Tm) (2 ^ i ||| 2 ^ j) = false := h0
          rw [this, Nat.beq_refl] at h0; simp at h0
        have tr := hn x y axy; have tr2 := hn x z axz; have tr3 := hn y z ayz
        by_cases hi : i = x ∨ i = y ∨ i = z
        · have hj : ¬ (j = x ∨ j = y ∨ j = z) := fun hj => this ⟨hi, hj⟩
          push Not at hj
          rcases hi with rfl | rfl | rfl
          · exact tr3 nxy.symm hj.2.1.symm nxz.symm hj.2.2.symm
          · exact tr2 nxy hj.1.symm nyz.symm hj.2.2.symm
          · exact tr nxz hj.1.symm nyz hj.2.1.symm
        · push Not at hi
          by_cases hjx : x = j
          · subst hjx; exact tr3 hi.2.1.symm nxy.symm hi.2.2.symm nxz.symm
          · by_cases hjy : y = j
            · subst hjy; exact tr2 hi.1.symm nxy hi.2.2.symm nyz.symm
            · exact tr hi.1.symm hjx hi.2.1.symm hjy
end kp
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma tsn_eq (d : Bool) (l e : ℕ) (v : List W) (F : (ℕ → Bool) → (ℕ → ℕ → Bool) → Bool) :
    tsn d l e v F = bif Nat.beq v.length e then (bif Nat.beq (edg d l (wst d l v) v) 0 then F kF kF2 else false) else
      (bif Nat.beq (v.length + 1) e then tst1 (edg false l (wst d l v) v) F else
        (bif Nat.beq (v.length + 2) e then tst2 (edg false l (wst d l v) v) F else F kF kF2)) := by
  unfold tsn
  beta_reduce
  rw [bR, bR, bR, bR, st_eq, st_eq, len_eq]
lemma rect0_ok {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) (hn : v.length + t = k + 1) :
    Nat.beq (edg (pos' t) l (wst (pos' t) l v) v) 0 = true := by
  have hl : ∀ i, l.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i hi).2
  have key : ∀ p < 84, 12 ≤ p → p % 13 ≠ p % 12 := by decide
  rw [Nat.beq_eq]
  by_contra hne
  obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero hne
  obtain ⟨q1, q2, a, b, pa, pb, hq⟩ := edg_spec hl (fun i hi => wst_sub hi) hp
  exact Hq_rect X hs.rep hs.good hm hk hn pa.mem pb.mem (fun e => key p q2 q1 (pos_inj hs.rep.1 pa pb e)) hq
lemma tsn_gen (d : Bool) (l e : ℕ) (v : List W) (F : (ℕ → Bool) → (ℕ → ℕ → Bool) → Bool) {h0 h : ℕ}
    (e0 : edg d l (wst d l v) v = h0) (e1 : edg false l (wst d l v) v = h) :
    tsn d l e v F = bif Nat.beq v.length e then (bif Nat.beq h0 0 then F kF kF2 else false) else
      (bif Nat.beq (v.length + 1) e then tst1 h F else (bif Nat.beq (v.length + 2) e then tst2 h F else F kF kF2)) := by
  subst e0 e1
  exact tsn_eq X d l e v F
lemma tsn_sound {k k' t z : ℕ} {v : List W} {S : Finset ℕ} (hs : StOk P T l k z v S) (hm : Min R m T k' t S) (hk : k' ≤ k) :
    ∃ (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool), (∀ F, tsn (pos' t) l (k + 1 - t) v F = F κ κ2) ∧ KP R m T k' t S v κ κ2 := by
  have hl : ∀ i, l.testBit i = true → AA.testBit i = true := fun i hi => (X.lg i hi).2
  have hsz := hm.size
  have hcard := hs.rep.card
  have kp0 : KP R m T k' t S v kF kF2 := ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨h0, e0⟩ : ∃ h0, edg (pos' t) l (wst (pos' t) l v) v = h0 := ⟨_, rfl⟩
  obtain ⟨h, e1⟩ : ∃ h, edg false l (wst (pos' t) l v) v = h := ⟨_, rfl⟩
  have E := fun F => tsn_gen X (pos' t) l (k + 1 - t) v F e0 e1
  have hz : v.length + t = k + 1 → Nat.beq h0 0 = true := fun hn => by
    have := rect0_ok X hs hm hk hn
    rwa [e0] at this
  have hEb : Eb h := by
    have : Eb (edg false l (wst (pos' t) l v) v) := Eb_edg hl (fun i hi => wst_sub hi)
    rwa [e1] at this
  have hadj : ∀ x y, Adj h x y → ∃ a b, Pos v a x ∧ Pos v b y ∧ a.s ≠ b.s ∧ Ht NN m T (pos' t) S a.s b.s := by
    intro x y hxy
    rw [← e1] at hxy
    exact adj_ht X hs.rep hs.good hxy
  clear e0 e1
  generalize tsn (pos' t) l (k + 1 - t) v = G at E ⊢
  cases h1 : Nat.beq v.length (k + 1 - t) with
  | true =>
    have h1' := Nat.eq_of_beq_eq_true h1
    have h0' := hz (by omega)
    exact ⟨kF, kF2, fun F => by rw [E, h1, h0', cond_true, cond_true], kp0⟩
  | false =>
    cases h2 : Nat.beq (v.length + 1) (k + 1 - t) with
    | true =>
      have h2' := Nat.eq_of_beq_eq_true h2
      obtain ⟨κ, κ2, q1, q2⟩ := tst1_kp hEb hs.rep hm hk (by omega) hadj
      exact ⟨κ, κ2, fun F => by rw [E, h1, h2, cond_false, cond_true, q1], q2⟩
    | false =>
      cases h3 : Nat.beq (v.length + 2) (k + 1 - t) with
      | false => exact ⟨kF, kF2, fun F => by rw [E, h1, h2, h3, cond_false, cond_false, cond_false], kp0⟩
      | true =>
        have h3' := Nat.eq_of_beq_eq_true h3
        obtain ⟨κ, κ2, q1, q2⟩ := tst2_kp hEb hs.rep hm hk (by omega) hadj
        exact ⟨κ, κ2, fun F => by rw [E, h1, h2, h3, cond_false, cond_false, cond_true, q1], q2⟩
end sound
lemma Live.rel {R' : ℕ → ℕ} {m T k t : ℕ} {S : Finset ℕ} (h : Live R m T k t S) (hR : ∀ d a b, Al R d a b → Al R' d a b) : Live R' m T k t S := by
  induction h with
  | stop => exact .stop
  | un _ ih => exact .un ih
  | bi hab hal _ ih => exact .bi hab (hR _ _ _ hal) ih
lemma Bi.rel {R' : ℕ → ℕ} {a b : ℕ} {d : Bool} {S S' : Finset ℕ} (h : Bi R d a b S S') (hR : ∀ d a b, Al R d a b → Al R' d a b) : Bi R' d a b S S' := by
  obtain ⟨hab, U, e1, e2, hal⟩ := h; exact ⟨hab, U, e1, e2, hR _ _ _ hal⟩
lemma scan_false {p : X → Bool} {xs : List X} (h : scan p xs = false) : ∀ c ∈ xs, p c = false := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (scan p r) true (p a) : Bool) = false at h
    rw [bR] at h
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · revert h; cases p c <;> simp
    · refine ih ?_ c hc
      revert h; cases scan p r <;> simp
lemma pairs_false {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) : xs.Pairwise (fun a c => h a c = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairs h r) true (scan (h a) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · apply scan_false; revert hp; cases scan (h a) r <;> simp
    · apply ih; revert hp; cases pairs h r <;> simp
lemma pairsP_false {h : X → X → Bool} {xs : List X} {q : ℕ} {a c : X} (hp : pairsP q h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s ≠ q) : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [beq_f hcq, Bool.cond_false] at h2
lemma pairsQ_false {h : X → X → Bool} {xs : List X} {q q' : ℕ} {a c : X} (hp : pairsQ q q' h xs = false) (ha : a ∈ xs) (hq : a.s = q)
    (hc : c ∈ xs) (hcq : c.s = q') : h a c = false := by
  have h1 := scan_false hp a ha
  simp only [bR] at h1
  rw [hq, Nat.beq_refl, Bool.cond_true] at h1
  have h2 := scan_false h1 c hc
  beta_reduce at h2
  rwa [hcq, Nat.beq_refl, Bool.cond_true] at h2
lemma pos_eq (t : ℕ) : pos t = pos' t := by cases t <;> simp [pos, pos']
lemma fr_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r = 0) : a ∈ fr xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (fr xs) (x :: fr xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [h]; simp
    · cases Nat.beq x.w.r 0
      · exact ih ha
      · exact List.mem_cons_of_mem _ (ih ha)
lemma fs_mem {xs : List X} {a : X} (ha : a ∈ xs) (h : a.w.r ≠ 0) : a ∈ fs xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    change a ∈ Bool.rec (motive := fun _ => List X) (x :: fs xs) (fs xs) (Nat.beq x.w.r 0)
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · rw [beq_f h]; simp
    · cases Nat.beq x.w.r 0
      · exact List.mem_cons_of_mem _ (ih ha)
      · exact ih ha
lemma pairs_any {h : X → X → Bool} {xs : List X} (hp : pairs h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) :
    h a c = false ∨ h c a = false := by
  have hpw := pairs_false hp
  have : Std.Symm (fun a c : X => h a c = false ∨ h c a = false) := ⟨fun a b h => h.symm⟩
  exact (hpw.imp (S := fun a c => h a c = false ∨ h c a = false) fun h => Or.inl h).forall ha hc hne
lemma pairsN_false {h : X → X → Bool} {xs : List X} (hp : pairsN h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c)
    (hr : a.w.r = 0 ∨ c.w.r = 0) : h a c = false ∨ h c a = false := by
  simp only [pairsN, bR] at hp
  cases h1 : pairs h (fr xs) with
  | true => rw [h1] at hp; simp at hp
  | false =>
    rw [h1, cond_false] at hp
    by_cases hra : a.w.r = 0
    · by_cases hrc : c.w.r = 0
      · exact pairs_any h1 (fr_mem ha hra) (fr_mem hc hrc) hne
      · exact Or.inl (scan_false (scan_false hp a (fr_mem ha hra)) c (fs_mem hc hrc))
    · have hrc := hr.resolve_left hra
      exact Or.inr (scan_false (scan_false hp c (fr_mem hc hrc)) a (fs_mem ha hra))
lemma mkX_of {d : Bool} {l o : ℕ} {v : List W} {w : W} {i : ℕ} (h : Pos v w i) : xof d l o w i ∈ mkX d l o v := by
  obtain ⟨pre, t, rfl, rfl⟩ := h
  induction pre with
  | nil =>
    change _ ∈ (⟨w, w.s, Nat.shiftRight w.s NN, Nat.land (sp d l w.s) o, Nat.shiftLeft 1 (len t)⟩ : X) :: mkX d l o t
    rw [len_eq]
    have : Nat.shiftLeft 1 t.length = 2 ^ t.length := by change 1 <<< _ = _; rw [Nat.shiftLeft_eq, one_mul]
    rw [this]; exact List.mem_cons_self
  | cons x pre ih => exact List.mem_cons_of_mem _ ih
lemma mkX_mem {d : Bool} {l o : ℕ} {v : List W} {p : X} (h : p ∈ mkX d l o v) : ∃ w i, Pos v w i ∧ p = xof d l o w i := by
  induction v with
  | nil => simp [mkX] at h
  | cons x v ih =>
    change p ∈ (⟨x, x.s, Nat.shiftRight x.s NN, Nat.land (sp d l x.s) o, Nat.shiftLeft 1 (len v)⟩ : X) :: mkX d l o v at h
    rw [len_eq] at h
    have e : Nat.shiftLeft 1 v.length = 2 ^ v.length := by change 1 <<< _ = _; rw [Nat.shiftLeft_eq, one_mul]
    rw [e] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨x, v.length, ⟨[], v, rfl, rfl⟩, rfl⟩
    · obtain ⟨w, i, ⟨pre, t, e1, e2⟩, e3⟩ := ih h
      exact ⟨w, i, ⟨x :: pre, t, by rw [e1]; rfl, e2⟩, e3⟩
lemma Pos.ex {v : List W} {w : W} (h : w ∈ v) : ∃ i, Pos v w i := by
  obtain ⟨pre, t, rfl⟩ := List.append_of_mem h; exact ⟨t.length, pre, t, rfl, rfl⟩
lemma nodeH_eq (h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool) (d : Bool) (l e n : ℕ) (v : List W) (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool)
    (go : (X → X → Bool) → List X → Bool) : nodeH h d l e n v κ κ2 go = go (pair (modeH h n e κ κ2)) (mkX d l (wst d l v) v) := by
  unfold nodeH modeH
  cases Nat.ble n e <;> cases Nat.ble (Nat.succ (Nat.succ n)) e <;> rfl
lemma pair_false {h : W → W → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {d : Bool} {l o i j : ℕ} {a c : W}
    (hp : pair h (xof d l o a i) (xof d l o c j) = false) (d' : Bool) :
    h a c (2 ^ i) (2 ^ j) (dfc d d' l o a c) (dfc d d' l o c a) (opW d' a c).s (opW d' a c).a (opW d' a c).b = false := by
  simp only [pair, xof, bR] at hp
  rw [Bool.cond_eq_ite] at hp
  split_ifs at hp with h1
  · cases d'
    · rw [Bool.not_eq_true] at h1; exact h1
    · exact hp
lemma modeH_false {h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool} {n e : ℕ} {κ : ℕ → Bool} {κ2 : ℕ → ℕ → Bool} {a c : W} {ia ic da dc s x y : ℕ}
    {A C : Prop} (hf : modeH h n e κ κ2 a c ia ic da dc s x y = false) (hA : ¬ A → da = 0) (hC : ¬ C → dc = 0)
    (h0 : ¬ n ≤ e → ¬ A ∧ ¬ C) (k1 : A → ¬ C → κ ia = false) (k2 : C → ¬ A → κ ic = false) (k3 : A → C → κ2 ia ic = false) :
    ∃ oa oc ka kc kb, (¬ A → oa = true) ∧ (¬ C → oc = true) ∧ (A → ¬ C → ka = false) ∧ (C → ¬ A → kc = false) ∧ (A → C → kb = false) ∧
      h a c oa oc ka kc kb s x y = false := by
  unfold modeH at hf
  cases b1 : Nat.ble n e with
  | false =>
    have hne : ¬ n ≤ e := fun h => by rw [Nat.ble_eq_true_of_le h] at b1; simp at b1
    obtain ⟨nA, nC⟩ := h0 hne
    rw [b1] at hf
    simp only [Bool.cond_false, f0, hA nA, hC nC] at hf
    exact ⟨true, true, true, true, true, fun _ => rfl, fun _ => rfl, fun h _ => absurd h nA, fun h _ => absurd h nC, fun h _ => absurd h nA, hf⟩
  | true =>
    rw [b1, Bool.cond_true] at hf
    have bz : ∀ {z : ℕ}, Nat.beq z 0 = false → z ≠ 0 := fun hz e => by rw [e] at hz; simp at hz
    cases b2 : Nat.ble (Nat.succ (Nat.succ n)) e with
    | true =>
      rw [b2, Bool.cond_true] at hf
      refine ⟨Nat.beq da 0, Nat.beq dc 0, false, false, false, fun hn => by rw [hA hn]; rfl, fun hn => by rw [hC hn]; rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hf⟩
    | false =>
      rw [b2, Bool.cond_false] at hf
      simp only [f1, bR] at hf
      cases z1 : Nat.beq da 0 with
      | true =>
        rw [z1, Bool.cond_true] at hf
        cases z2 : Nat.beq dc 0 with
        | true =>
          rw [z2, Bool.cond_true] at hf
          exact ⟨true, true, κ ia, κ ic, κ2 ia ic, fun _ => rfl, fun _ => rfl, k1, k2, k3, hf⟩
        | false =>
          have hCt : C := by by_contra hn; exact bz z2 (hC hn)
          rw [z2, Bool.cond_false] at hf
          cases z3 : κ ic with
          | false =>
            rw [z3, Bool.cond_false] at hf
            exact ⟨true, false, true, false, κ2 ia ic, fun _ => rfl, fun h => absurd hCt h, fun _ h => absurd hCt h, fun _ _ => rfl, k3, hf⟩
          | true =>
            have hAt : A := by by_contra hn; rw [k2 hCt hn] at z3; simp at z3
            rw [z3, Bool.cond_true, k3 hAt hCt, Bool.cond_false] at hf
            exact ⟨false, false, true, true, false, fun h => absurd hAt h, fun h => absurd hCt h, fun _ h => absurd hCt h, fun _ h => absurd hAt h, fun _ _ => rfl, hf⟩
      | false =>
        have hAt : A := by by_contra hn; exact bz z1 (hA hn)
        rw [z1, Bool.cond_false] at hf
        cases z2 : Nat.beq dc 0 with
        | true =>
          rw [z2, Bool.cond_true] at hf
          cases z3 : κ ia with
          | false =>
            rw [z3, Bool.cond_false] at hf
            exact ⟨false, true, false, true, κ2 ia ic, fun h => absurd hAt h, fun _ => rfl, fun _ _ => rfl, fun _ h => absurd hAt h, k3, hf⟩
          | true =>
            have hCt : C := by by_contra hn; rw [k1 hAt hn] at z3; simp at z3
            rw [z3, Bool.cond_true, k3 hAt hCt, Bool.cond_false] at hf
            exact ⟨false, false, true, true, false, fun h => absurd hAt h, fun h => absurd hCt h, fun _ h => absurd hCt h, fun _ h => absurd hAt h, fun _ _ => rfl, hf⟩
        | false =>
          have hCt : C := by by_contra hn; exact bz z2 (hC hn)
          rw [z2, Bool.cond_false, k3 hAt hCt, Bool.cond_false] at hf
          exact ⟨false, false, true, true, false, fun h => absurd hAt h, fun h => absurd hCt h, fun _ h => absurd hCt h, fun _ h => absurd hAt h, fun _ _ => rfl, hf⟩
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma cv_ok {t k k' z : ℕ} {v : List W} {S : Finset ℕ} {b : Bool} (hs : StOk P T l k z v S) (hl : Live R m T k' t S)
    (h : cv (pos' t) l v b = false) : b = false := by
  have hcov : Nat.beq (cov (pos' t) l v) l = true := by
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    cases hli : l.testBit i with
    | false =>
      by_contra hc
      obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
      rw [sp_bit, hli] at hw; simp at hw
    | true =>
      rw [cov_bit]
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hw
      exact ⟨w', hw', by rw [sp_bit, hli, hs1]; rfl⟩
  simp only [cv, bR, hcov, cond_true] at h
  cases hp : pos' t <;> rw [hp] at h <;> simpa using h
lemma nodeH_bi {f : ℕ → List W → Bool} {h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {κ : ℕ → Bool} {κ2 : ℕ → ℕ → Bool} {go : (L_meta_136266.X → L_meta_136266.X → Bool) → List L_meta_136266.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hKP : KP R m T (k' + 1) t S v κ κ2)
    (hh : ∀ (a c : W) (oa oc ka kc kb : Bool) (x1 y1 : ℕ), op d' a.s c.s = op d' x y → h a c oa oc ka kc kb (op d' a.s c.s) x1 y1 = false →
      mid f m g np e (Nat.pred n) z v a c oa oc ka kc kb (op d' a.s c.s) x1 y1 = false)
    (hgo : ∀ h xs, go h xs = false → xs = mkX d l (wst d l v) v → ∀ a c : L_meta_136266.X, a ∈ xs → c ∈ xs → a.w ∈ v → c.w ∈ v → a.s = a.w.s → c.s = c.w.s → a.s = x → c.s = y →
      h a c = false ∨ h c a = false)
    (hp : nodeH h d l e n v κ κ2 go = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r := by
  rw [nodeH_eq] at hp
  have one : ∀ {a c : W} {i j : ℕ}, Pos v a i → Pos v c j → Bi R d' a.s c.s S S' → op d' a.s c.s = op d' x y →
      pair (modeH h n e κ κ2) (xof d l (wst d l v) a i) (xof d l (wst d l v) c j) = false →
      ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r := by
    intro a c i j ha hc hb1 hop hpp
    have hpp := pair_false hpp d'
    have filt : ∀ {x y : W}, (∀ i, (Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v)).testBit i = true → bif d' then y.s.testBit (NN + i) = false else y.s.testBit i = true) →
        dfc (pos' t) d' l (wst (pos' t) l v) x y = 0 := by
      intro x y hu
      unfold dfc
      generalize Nat.land (sp (pos' t) l x.s) (wst (pos' t) l v) = u at *
      cases d'
      · simp only [Bool.cond_false, nl, nx] at hu ⊢
        apply Nat.eq_of_testBit_eq; intro i
        have := hu i
        rw [Nat.testBit_xor, Nat.testBit_and]; cases h1 : u.testBit i <;> simp_all
      · simp only [Bool.cond_true, nl, nsr] at hu ⊢
        apply Nat.eq_of_testBit_eq; intro i
        have := hu i
        rw [Nat.testBit_and, Nat.testBit_shiftRight]; cases h1 : u.testBit i <;> simp_all
    have fa : a.s ∉ S' → dfc d d' l (wst d l v) a c = 0 := fun h => by
      subst hd; exact filt fun i hi => drop_ok X hs.rep hb1 hl ha.mem h hi
    have fc : c.s ∉ S' → dfc d d' l (wst d l v) c a = 0 := fun h => by
      subst hd; exact filt fun i hi => drop_ok X hs.rep hb1.symm hl hc.mem h hi
    have hfS : op d' a.s c.s ∉ S := fun h => hb1.fresh hl hm.2 (sub_C _ _ (by simpa using h))
    have hcards : (a.s ∈ S' ∨ c.s ∈ S') → v.length ≤ S'.card := by
      intro hor
      rw [← hs.rep.card]
      obtain ⟨hac, U, e1, e2, _⟩ := hb1
      have hf : op d' a.s c.s ∉ U := fun h => hfS (by rw [e1]; simp [h])
      have nga : a.s ≠ op d' a.s c.s := fun h => hfS (by rw [← h, e1]; simp)
      have ngc : c.s ≠ op d' a.s c.s := fun h => hfS (by rw [← h, e1]; simp)
      have hU : a.s ∈ U ∨ c.s ∈ U := by
        rcases hor with h | h
        · left; rw [e2, Finset.mem_insert] at h; exact h.resolve_left nga
        · right; rw [e2, Finset.mem_insert] at h; exact h.resolve_left ngc
      rw [e2, Finset.card_insert_of_notMem hf, e1]
      rcases hU with h | h
      · rw [Finset.insert_eq_of_mem (by simp [h])]; exact Finset.card_insert_le _ _
      · rw [Finset.insert_eq_of_mem h]; exact Finset.card_insert_le _ _
    have hmo := modeH_false (A := a.s ∈ S') (C := c.s ∈ S') hpp fa fc (fun hne => by
        constructor
        · intro h; have := hcards (Or.inl h); omega
        · intro h; have := hcards (Or.inr h); omega)
      (fun hA hC => hKP.g1 rfl hb1 hl hA hC a i ha rfl) (fun hC hA => hKP.g1 rfl hb1.symm hl hC hA c j hc rfl)
      (fun hA hC => hKP.g2 rfl hb1 hl hA hC a i c j ha rfl hc rfl)
    obtain ⟨oa, oc, ka, kc, kb, q1, q2, q3, q4, q5, q6⟩ := hmo
    have hmid := hh a c oa oc ka kc kb (opW d' a c).a (opW d' a c).b hop (by rw [← opW_s]; exact q6)
    obtain ⟨z', r, r1, r2, r3⟩ := gate_sound X hs hm hk hn hSe hb1 hl ha.mem hc.mem q1 q2 q3 q4 q5 (by rw [opW_s]; exact hmid)
    exact ⟨z', r, r1, r2, fun w hw => by rw [← hop]; exact r3 w hw⟩
  obtain ⟨a, ha, rfl⟩ := hs.rep.mem.1 hb.sub.1
  obtain ⟨c, hc, rfl⟩ := hs.rep.mem.1 hb.sub.2.1
  obtain ⟨i, hi⟩ := Pos.ex ha
  obtain ⟨j, hj⟩ := Pos.ex hc
  rcases hgo _ _ hp rfl (xof d l (wst d l v) a i) (xof d l (wst d l v) c j) (mkX_of hi) (mkX_of hj) ha hc rfl rfl rfl rfl with q | q
  · exact one hi hj hb rfl q
  · exact one hj hi hb.symm (op_comm _ _ _) q
omit X in
lemma un_ord {T k0 t0 a a' : ℕ} {d : Bool} {S S1 S2 S3 : Finset ℕ} (hm : ∀ q < k0 + 3, ¬ Sol Z0 m T q (C m S)) (hu : Un m a S S1) (hne : a' ≠ a ^^^ m)
    (hu' : Un m a' S1 S2) (hb : Bi R d (a ^^^ m) (a' ^^^ m) S2 S3) (hl : Live R m T k0 t0 S3) :
    ∃ a a' S1, Un m a S S1 ∧ a' ≠ a ^^^ m ∧ Un m a' S1 S2 ∧ Bi R d (a ^^^ m) (a' ^^^ m) S2 S3 ∧ a ≤ a' := by
  rcases le_total a a' with h | h
  · exact ⟨a, a', S1, hu, hne, hu', hb, h⟩
  · have hf := hu.fresh (hu'.live (hb.live hl)) hm
    obtain ⟨U, rfl, rfl⟩ := hu
    obtain ⟨V, e1, rfl⟩ := hu'
    have hfU : a ^^^ m ∉ U := fun e => hf (Or.inl (by simp [e]))
    have hoV : a ^^^ m ∈ V := by
      have h1 : a ^^^ m ∈ insert a' V := by rw [← e1]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.1 h1).resolve_left (Ne.symm hne)
    have eU : U = insert a' (V.erase (a ^^^ m)) := by
      rw [← Finset.erase_insert hfU, e1, Finset.erase_insert_of_ne hne]
    refine ⟨a', a, insert (a' ^^^ m) (insert a (V.erase (a ^^^ m))), ⟨insert a (V.erase (a ^^^ m)), ?_, rfl⟩, fun e => hne ?_,
      ⟨insert (a' ^^^ m) (V.erase (a ^^^ m)), Finset.insert_comm _ _ _, ?_⟩, hb.symm, h⟩
    · rw [eU, Finset.insert_comm]
    · rw [e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · rw [Finset.insert_comm, Finset.insert_erase hoV]
lemma nck_ok {t k k' z : ℕ} {v : List W} {S S' : Finset ℕ} {a : W} (hs : StOk P T l k z v S) (ha : a ∈ v) (hu : Un m a.s S S') (hl : Live R m T k' t S') (b : Bool)
    (hb : b = true ↔ a.s ∈ S') : nck (pos' t) l (cov false l v) (twice false l v) b a.s (a.s ^^^ m) = true := by
  cases ht : pos' t with
  | true => rfl
  | false =>
    simp only [nck, bR, cond_false]
    rw [Nat.beq_eq]; apply Nat.eq_of_testBit_eq; intro i
    have hsub : ∀ s, (sp false l s).testBit i = true → l.testBit i = true := fun s h => by
      rw [sp_bit, Bool.and_eq_true] at h; exact h.1
    cases hli : l.testBit i with
    | false =>
      have h1 : ∀ s, (sp false l s).testBit i = false := fun s => by rw [sp_bit, hli]; rfl
      have h2 : (cov false l v).testBit i = false := by
        by_contra hc
        obtain ⟨w, _, hw⟩ := (cov_bit _ _ _ _).1 (by simpa using hc)
        rw [h1] at hw; simp at hw
      have h3 : (twice false l v).testBit i = false := by
        by_contra hc
        have := twice_sub (by simpa using hc); rw [hli] at this; simp at this
      cases b <;> simp [no, nl, nx, h1, h2, h3]
    | true =>
      obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := X.lg i hli
      obtain ⟨w, hw, hs1⟩ := hl.cov m1 m2 t1 t2
      rw [ht] at hs1
      have hsp : (sp false l w).testBit i = true := by rw [sp_bit, hli, hs1]; rfl
      obtain ⟨U, e1, e2⟩ := hu
      have hw0 := hw
      rw [e2, Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · simp [no, hsp]
      have hwS : w ∈ S := by rw [e1]; exact Finset.mem_insert_of_mem hw
      obtain ⟨w', hw', rfl⟩ := hs.rep.mem.1 hwS
      have hC : (cov false l v).testBit i = true := (cov_bit _ _ _ _).2 ⟨w', hw', hsp⟩
      cases b with
      | true => simp [no, hC]
      | false =>
        have hne : a.s ≠ w'.s := fun e => by
          have : a.s ∈ S' := by rw [e]; exact hw0
          simpa using hb.2 this
        cases hsa : (sp false l a.s).testBit i with
        | false => simp [no, nl, nx, hC, hsa]
        | true =>
          have hT : (twice false l v).testBit i = true := by
            by_contra hc
            have hp := twice_bit false l i v (by simpa using hc)
            haveI : Std.Symm (fun w w' : W => ¬ ((sp false l w.s).testBit i = true ∧ (sp false l w'.s).testBit i = true)) :=
              ⟨fun a b h h' => h h'.symm⟩
            exact hp.forall ha hw' (fun e => hne (by rw [e])) ⟨hsa, hsp⟩
          simp [no, hT]
lemma mv_false (F : ℕ → ℕ → ℕ → List W → Bool) (l m g np k t z : ℕ) (v : List W) (κ : ℕ → Bool) (κ2 : ℕ → ℕ → Bool) (h : mv F l m g np k t z v κ κ2 = false) :
    node (F (k - 1) t) (pos' t) l m g np (k - t) v.length z v κ κ2 pairsN = false ∧
    ∀ s, t = s + 1 → nots (fun q z v => cv (pos' s) l v (tsn (pos' s) l (k - s) v (fun κ κ2 =>
      bif node (F (k - 2) s) (pos' s) l m g np (k - 1 - s) v.length z v κ κ2 (pairsP q) then true
      else prd s (fun s => nots (fun q' z v => cv (pos' s) l v (tsn (pos' s) l (k - 1 - s) v (fun κ κ2 =>
        node (F (k - 3) s) (pos' s) l m g np (k - 2 - s) v.length z v κ κ2 (pairsQ q q'))))
        (nck (pos' s) l (cov false l v) (twice false l v)) m g (k - 1 - s) v.length z (q + 1) (q ^^^ m) v v)))) (nck (pos' s) l (cov false l v) (twice false l v)) m g (k - s) v.length z 0 0 v v = false := by
  clear X
  simp only [mv, st_eq, len_eq, bR, pos_eq] at h
  have key : ∀ {p q : Bool}, (bif p then true else q) = false → p = false ∧ q = false := fun {p q} h => by cases p <;> simp_all
  obtain ⟨h1, h2⟩ := key h
  refine ⟨h1, ?_⟩
  rintro s rfl
  exact h2
end sound
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma node_bi {f : ℕ → List W → Bool} {d : Bool} {e n z t k k' : ℕ} {v : List W} {S S' : Finset ℕ} {x y : ℕ} {d' : Bool}
    {κ : ℕ → Bool} {κ2 : ℕ → ℕ → Bool} {go : (L_meta_136266.X → L_meta_136266.X → Bool) → List L_meta_136266.X → Bool}
    (hs : StOk P T l (k + 1) z v S) (hm : Min R m T (k' + 1) t S) (hk : k' ≤ k) (hd : d = pos' t) (hn : n = v.length)
    (hSe : S'.card ≤ e) (hb : Bi R d' x y S S') (hl : Live R m T k' t S') (hKP : KP R m T (k' + 1) t S v κ κ2)
    (hgo : ∀ h xs, go h xs = false → xs = mkX d l (wst d l v) v → ∀ a c : L_meta_136266.X, a ∈ xs → c ∈ xs → a.w ∈ v → c.w ∈ v → a.s = a.w.s → c.s = c.w.s → a.s = x → c.s = y →
      h a c = false ∨ h c a = false)
    (hp : node f d l m g np e n z v κ κ2 go = false) :
    ∃ z' r, f z' r = false ∧ StOk P T l k z' r S' ∧ ∀ w ∈ r, (w.s = op d' x y ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r :=
  nodeH_bi X hs hm hk hd hn hSe hb hl hKP (fun _ _ _ _ _ _ _ _ _ _ h => h) hgo hp
lemma mv_sound (hR : RR R) {F : ℕ → ℕ → ℕ → List W → Bool}
    (hF : ∀ (k t z : ℕ) (v : List W) (S : Finset ℕ), F k t z v = false → StOk P T l k z v S → Cod R v → ∀ k' ≤ k, ¬ Min R m T k' t S)
    {k t z : ℕ} {v : List W} {S : Finset ℕ} {κ : ℕ → Bool} {κ2 : ℕ → ℕ → Bool} (hs : StOk P T l k z v S) (hcod : Cod R v) (hlen : 2 ≤ v.length)
    (h : mv F l m g np k t z v κ κ2 = false) : ∀ k' ≤ k, Min R m T k' t S → KP R m T k' t S v κ κ2 → False := by
  intro k' hk hm hKP
  obtain ⟨hA, hN⟩ := mv_false X F l m g np k t z v κ κ2 h
  have hcard := hs.rep.card
  have codB : ∀ {v r : List W} {o : ℕ}, Cod R v → (∀ w ∈ r, (w.s = o ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r) → Cod R r := by
    intro v r o hv hr w hw
    rcases hr w hw with ⟨_, h⟩ | ⟨w', h1, h2, h3⟩
    · exact Or.inl h
    · rw [← h2, ← h3]; exact hv w' h1
  have sizeB : ∀ {k k' t : ℕ} {S S1 : Finset ℕ} {d : Bool} {a b : ℕ}, Min R m T (k' + 1) t S → k' + 1 ≤ k → Bi R d a b S S1 → Live R m T k' t S1 → S1.card ≤ k - t := by
    intro k k' t S S1 d a b hm hk hb hl
    have hs := (hb.min hl hm.2).size.1; omega
  have sizeU : ∀ {k k' t : ℕ} {S S1 : Finset ℕ} {a : ℕ}, Min R m T (k' + 1) (t + 1) S → k' + 1 ≤ k → Un m a S S1 → Live R m T k' t S1 → S1.card ≤ k - t := by
    intro k k' t S S1 a hm hk hb hl
    have hs := (hb.min hl hm.2).size.1; omega
  rcases first_move k' t S hm (by omega) with
    ⟨k0, d, a, b, S1, rfl, hb, hl⟩ | ⟨k0, t0, a, d, c, S1, S2, rfl, rfl, hu, hb, hl⟩ |
    ⟨k0, t0, a, a', d, S1, S2, S3, rfl, rfl, hu, hne, hu', hb, hl⟩
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hs hm (by omega) rfl rfl (sizeB hm hk hb hl) hb hl hKP (fun h xs hp hxs a c ha hc hav hcv eas ecs hax hcy => by
      refine pairsN_false hp ha hc ?_ ?_
      · rintro rfl
        exact hb.1 (by rw [← hax, ← hcy])
      · by_contra hc'
        push Not at hc'
        obtain ⟨_, U, _, _, hal⟩ := hb
        have h1 : a.w.r = R a.w.s := (hcod _ hav).resolve_left hc'.1
        have h2 : c.w.r = R c.w.s := (hcod _ hcv).resolve_left hc'.2
        rw [← hax, ← hcy, eas, ecs] at hal
        exact hR _ _ _ (by rw [← h1]; exact hc'.1) (by rw [← h2]; exact hc'.2) hal) hA
    exact hF _ _ _ _ _ hf hst (codB hcod hmem) k0 (by simpa using hk) (hb.min hl hm.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hl1 := hb.live hl
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN t0 rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 1) hs hm (by omega) rfl (sizeU hm hk hu hl1) hu hl1 hwa (by omega) hwa h2 (Nat.zero_le _) (nck_ok X hs hwa hu hl1)
    have hm1 := hu.min hl1 hm.2
    have hf1 := cv_ok X hst1 hl1 hf1
    obtain ⟨κ', κ2', hF1, hKP1⟩ := tsn_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    rw [Bool.not_eq_true] at hf2
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst1 hm1 (by omega) rfl rfl (sizeB (k := k + 1) hm1 (by omega) hb hl) hb hl hKP1 (fun h xs hp hxs a c ha hc hav hcv eas ecs hax hcy => by
      refine Or.inl (pairsP_false hp ha hax hc fun e => hb.1 ?_)
      rw [← hcy, e]) hf2
    exact hF _ _ _ _ _ hf hst (codB (codB hcod hmem1) hmem) k0 (by simpa using hk) (hb.min hl hm1.2)
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    obtain ⟨a, a', S1, hu, hne, hu', hb, hle⟩ := un_ord hm.2 hu hne hu' hb hl
    have hl1 := hb.live hl
    have hl2 := hu'.live hl1
    obtain ⟨wa, hwa, rfl⟩ := hs.rep.mem.1 hu.sub.1
    have h2 := hN (t0 + 1) rfl
    obtain ⟨z1, r1, hf1, hst1, hmem1⟩ := nots_sound X (k := k + 2) hs hm (by omega) rfl (sizeU hm hk hu hl2) hu hl2 hwa (by omega) hwa h2 (Nat.zero_le _) (nck_ok X hs hwa hu hl2)
    have hm1 := hu.min hl2 hm.2
    have hf1 := cv_ok X hst1 hl2 hf1
    obtain ⟨κ', κ2', hF1, hKP1⟩ := tsn_sound X hst1 hm1 (by omega)
    have hf1 := (hF1 _).symm.trans hf1
    beta_reduce at hf1
    rw [Bool.cond_eq_ite] at hf1
    split_ifs at hf1 with hf2
    obtain ⟨wa', hwa', rfl⟩ := hst1.rep.mem.1 hu'.sub.1
    obtain ⟨z2, r2, hf3, hst2, hmem2⟩ := nots_sound X (k := k + 1) hst1 hm1 (by omega) rfl (sizeU (k := k + 2) hm1 (by omega) hu' hl1) hu' hl1 hwa' (by omega) hwa' hf1 (by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]; exact hle) (nck_ok X hst1 hwa' hu' hl1)
    have hm2 := hu'.min hl1 hm1.2
    have hf3 := cv_ok X hst2 hl1 hf3
    obtain ⟨κ3, κ23, hF3, hKP3⟩ := tsn_sound X hst2 hm2 (by omega)
    have hf3 := (hF3 _).symm.trans hf3
    beta_reduce at hf3
    obtain ⟨z', r, hf, hst, hmem⟩ := node_bi X hst2 hm2 (by omega) rfl rfl (sizeB (k := k + 1) hm2 (by omega) hb hl) hb hl hKP3 (fun h xs hp hxs a c ha hc hav hcv eas ecs hax hcy =>
      Or.inl (pairsQ_false hp ha hax hc hcy)) hf3
    exact hF _ _ _ _ _ hf hst (codB (codB (codB hcod hmem1) hmem2) hmem) k0 (by simpa using hk) (hb.min hl hm2.2)
theorem look_sound (hR : RR R) : ∀ (fuel k t z : ℕ) (v : List W) (S : Finset ℕ), look l m g np fuel k t z v = false → StOk P T l k z v S → Cod R v →
    ∀ k' ≤ k, ¬ Min R m T k' t S := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hm
    change (Bool.rec (motive := fun _ => Bool) (tsn (pos t) l (k + 1 - t) v (fun κ κ2 => mv (look l m g np fuel) l m g np k t z v κ κ2)) true (Nat.ble (len v) 1) : Bool) = false at h
    rw [bR, pos_eq, len_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      obtain ⟨κ, κ2, hFy, hKP⟩ := tsn_sound X hs hm hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      exact mv_sound X hR ih hs hcod hlen hy k' hk hm hKP
end sound
lemma lz_lg (Z i : ℕ) (h : (lz Z).testBit i = true) : Lg NN (mz Z) (tz Z) i ∧ AA.testBit i = true := by
  have hA : AA.testBit i = true := by
    simp only [lz, nl, Nat.testBit_and, Bool.and_eq_true] at h; exact h.1
  have hT : TG.testBit i = true := by
    have := congrArg (fun x => x.testBit i) AA_TG
    simp [hA] at this; exact this
  have m1 : (mz Z).testBit i = true := by simp [mz, no, h]
  have m2 : (mz Z).testBit (NN + i) = true := by
    simp only [mz, no, Nat.testBit_or, Nat.shiftLeft_eq, Bool.or_eq_true]
    right
    change (lz Z <<< NN).testBit (NN + i) = true
    rw [Nat.testBit_shiftLeft]; simp [h]
  refine ⟨⟨m1, m2, ?_, ?_⟩, hA⟩
  · simp only [tz, nl, Nat.testBit_and, hT, m1]; rfl
  · simp only [tz, nl, Nat.testBit_and]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le TG_lt (Nat.pow_le_pow_right (by omega) (by omega)))]; rfl
lemma segGood_eq {w o : ℕ} {s : ℕ × ℕ} (h : segGood w o s = true) {i j : ℕ} (h1 : s.1 < i) (h2 : i < s.2) (h3 : s.1 < j) (h4 : j < s.2) :
    w.testBit (o + i) = w.testBit (o + j) := by
  have key : ∀ i, s.1 < i → i < s.2 → w.testBit (o + i) = ((w >>> (o + s.1 + 1)) % 2 ^ (s.2 - s.1 - 1)).testBit (i - s.1 - 1) := by
    intro i h1 h2
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show o + s.1 + 1 + (i - s.1 - 1) = o + i by omega]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega]
  rw [key i h1 h2, key j h3 h4]
  simp only [segGood, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    simp [show i - s.1 - 1 < s.2 - s.1 - 1 by omega, show j - s.1 - 1 < s.2 - s.1 - 1 by omega]
lemma raw_wire_good {w : ℕ} (hw : w ∈ rawP) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  have h := List.all_eq_true.1 raw_good w hw
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i j hij h1 h2 => ?_, fun i j hij h1 h2 => ?_⟩ <;> obtain ⟨s, hs, a1, a2, a3, a4⟩ := hij
  · have := segGood_eq (h.1 s hs) a1 a2 a3 a4
    simp only [Nat.zero_add] at this
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.1, (lz_lg Z j h2).1.1]
  · have := segGood_eq (h.2 s hs) a1 a2 a3 a4
    rw [Nat.testBit_and, Nat.testBit_and, this, (lz_lg Z i h1).1.2.1, (lz_lg Z j h2).1.2.1]
lemma raw_get (v : ℕ) : rawP.getD v 0 = 0 ∨ rawP.getD v 0 ∈ rawP := by
  rw [List.getD_eq_getElem?_getD]
  cases h : rawP[v]? with
  | none => exact Or.inl rfl
  | some x => exact Or.inr (List.mem_of_getElem? h)
lemma raw_get_good (v Z : ℕ) : Good (lz Z) (rawP.getD v 0 &&& mz Z) := by
  rcases raw_get v with h | h
  · rw [h, Nat.zero_and]; exact ⟨fun i j _ _ _ => by simp, fun i j _ _ _ => by simp⟩
  · exact raw_wire_good h Z
lemma wire_good {E : List (Bool × ℕ × ℕ)} {w : ℕ} (hw : w ∈ rawL E) (Z : ℕ) : Good (lz Z) (w &&& mz Z) := by
  simp only [rawL, List.mem_append, List.mem_map] at hw
  rcases hw with h | ⟨e, _, rfl⟩
  · exact raw_wire_good h Z
  · rw [tw, and_op]; exact op_good _ (raw_get_good _ Z) (raw_get_good _ Z)
lemma raw_avail (E : List (Bool × ℕ × ℕ)) (v Z : ℕ) : rawP.getD v 0 &&& mz Z ∈ C (mz Z) (WZ E Z) := by
  rcases raw_get v with h | h
  · rw [h, Nat.zero_and]; exact Or.inr (by simp)
  · exact Or.inl ⟨_, by simp only [rawL, List.mem_append]; exact Or.inl h, rfl⟩
lemma WZ_nil_sub (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : WZ [] Z ⊆ WZ E Z := by
  rintro x ⟨w, hw, rfl⟩
  refine ⟨w, ?_, rfl⟩
  simp only [rawL, List.map_nil, List.append_nil, List.mem_append] at hw ⊢
  exact Or.inl hw
lemma impA {e : Bool × ℕ × ℕ} {Z L : ℕ} (h : trivE e Z = true) (hI : Imp [] Z L) : Imp [e] Z L := by
  intro q hq hs
  refine hI q hq (hs.mono le_rfl ?_)
  rintro x (⟨w, hw, rfl⟩ | hx)
  · simp only [rawL, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact Or.inl ⟨w, by simp only [rawL, List.map_nil, List.append_nil]; exact hw, rfl⟩
    · simp only [trivE, Bool.or_eq_true, List.any_eq_true, nl] at h
      rcases h with (h | h) | ⟨w, hw, h⟩
      · rw [Nat.eq_of_beq_eq_true h]; exact Or.inr (by simp)
      · rw [Nat.eq_of_beq_eq_true h]; exact Or.inr (by simp)
      · rw [← Nat.eq_of_beq_eq_true h]; exact Or.inl ⟨w, by simp only [rawL, List.map_nil, List.append_nil]; exact hw, rfl⟩
  · exact Or.inr hx
lemma sol_add {e : Bool × ℕ × ℕ} {E : List (Bool × ℕ × ℕ)} {Z q : ℕ} {S : Set ℕ} (hS : S ⊆ C (mz Z) (WZ E Z))
    (hs : Sol Z0 (mz Z) (tz Z) q (insert (tw e &&& mz Z) S)) : Sol Z0 (mz Z) (tz Z) (q + 1) (C (mz Z) (WZ E Z)) := by
  refine .bi (d := e.1) (raw_avail E e.2.1 Z) (raw_avail E e.2.2 Z) (al0 _ _ _) (hs.mono le_rfl ?_)
  rw [← and_op]
  exact Set.insert_subset_insert hS
lemma impB {e : Bool × ℕ × ℕ} {Z L : ℕ} (hI : Imp [] Z L) : Imp [e] Z (L - 1) := by
  intro q hq hs
  refine hI (q + 1) (by omega) (sol_add (e := e) (S := C (mz Z) (WZ [] Z)) subset_rfl (hs.mono le_rfl ?_))
  rintro x (⟨w, hw, rfl⟩ | hx)
  · simp only [rawL, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact Or.inr (Or.inl ⟨w, by simp only [rawL, List.map_nil, List.append_nil]; exact hw, rfl⟩)
    · exact Or.inl rfl
  · exact Or.inr (Or.inr hx)
lemma forb_ok {E : List (Bool × ℕ × ℕ)} {f : Bool × ℕ × ℕ} {Z L : ℕ} (hE : E.length ≤ 1) (hf : Imp [f] Z (L + E.length)) :
    ∀ q < L, ¬ Sol Z0 (mz Z) (tz Z) q (C (mz Z) (insert (tw f &&& mz Z) (WZ E Z))) := by
  intro q hq hs
  have hsub : C (mz Z) (insert (tw f &&& mz Z) (WZ [] Z)) ⊆ C (mz Z) (WZ [f] Z) := by
    rintro x ((rfl | hx) | hx)
    · exact Or.inl ⟨tw f, by simp [rawL], rfl⟩
    · exact Or.inl (WZ_nil_sub _ _ hx)
    · exact Or.inr hx
  match E, hE, hf, hs with
  | [], _, hf, hs => exact hf q (by simpa using hq) (hs.mono le_rfl hsub)
  | [e], _, hf, hs =>
    refine hf (q + 1) (by simpa using hq) (sol_add (e := e) (S := C (mz Z) (insert (tw f &&& mz Z) (WZ [] Z))) hsub (hs.mono le_rfl ?_))
    rintro x ((rfl | ⟨w, hw, rfl⟩) | hx)
    · exact Or.inr (Or.inl (Or.inl rfl))
    · simp only [rawL, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inr (Or.inl (Or.inr ⟨w, by simp only [rawL, List.map_nil, List.append_nil]; exact hw, rfl⟩))
      · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)
lemma Imp.mono {E : List (Bool × ℕ × ℕ)} {Z L L' : ℕ} (h : Imp E Z L) (hL : L' ≤ L) : Imp E Z L' := fun q hq => h q (by omega)
lemma tabE_ok {e : Bool × ℕ × ℕ} {own : List ℕ} {raw : List (ℕ × ℕ)} (hr : ∀ x ∈ raw, Imp [] x.1 x.2)
    (ho : ∀ x ∈ raw, x.1 ∈ own → Imp [e] x.1 x.2) : ∀ y ∈ tabE e own raw, Imp [e] y.1 y.2 := by
  intro y hy
  simp only [tabE, List.mem_map] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  change Imp [e] x.1 (tabV e own x)
  unfold tabV
  cases h : own.any (fun c => Nat.beq c x.1) with
  | true =>
    rw [List.any_eq_true] at h
    obtain ⟨c, hc, h⟩ := h
    rw [Nat.eq_of_beq_eq_true h] at hc
    exact ho x hx hc
  | false =>
    cases h2 : trivE e x.1 with
    | true => exact impA h2 (hr x hx)
    | false => exact impB (hr x hx)
lemma tz_sub {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') : tz Z &&& mz Z' = tz Z' := by
  simp only [tz, nl, Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]
lemma Im_WZ {E : List (Bool × ℕ × ℕ)} {Z Z' : ℕ} (h : mz Z' &&& mz Z = mz Z') {S : Finset ℕ} (hS : (S : Set ℕ) ⊆ WZ E Z) : Im (mz Z') S ⊆ WZ E Z' := by
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hS hy
  exact ⟨w, hw, by simp only [Nat.and_assoc]; rw [Nat.and_comm (mz Z), h]⟩
lemma shl_lt {a N : ℕ} (h : a < 2 ^ N) : a <<< N < 2 ^ (2 * N) := by
  rw [Nat.shiftLeft_eq, two_mul, pow_add]; exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
lemma mz_lt (Z : ℕ) : mz Z < 2 ^ (2 * NN) := by
  have h1 : lz Z < 2 ^ NN := lt_of_le_of_lt Nat.and_le_left AA_lt
  have h2 : fz Z < 2 ^ NN := lt_of_le_of_lt Nat.and_le_left (by
    unfold FPM; exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos 64) (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by unfold NN; norm_num)))
  have h3 : lz Z <<< NN < 2 ^ (2 * NN) := shl_lt h1
  have h4 : (2 : ℕ) ^ NN ≤ 2 ^ (2 * NN) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (lt_of_lt_of_le h1 h4) (lt_of_lt_of_le h2 h4)) h3
lemma npOf_eq (P : List ℕ) : npOf P = lane (WL NN) 16 (fun j => P.getD j 0) := by
  rw [npOf, laneL_eq, List.length_map, List.length_range]
  refine lane_congr fun j hj => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl
lemma PZ_lt (Q : List (ℕ × ℕ)) (j : ℕ) : (PZ Q).getD j 0 < 2 ^ (2 * NN) := by
  rw [PZ, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases Q[j]? with
  | none => exact Nat.two_pow_pos _
  | some x => exact mz_lt _
noncomputable section
end
lemma pL_cons (d : ℕ) (L : List ℕ) : pL (d :: L) = 2 ^ 5 * pL L + d := by
  change (pL L <<< 5) + d = _; rw [Nat.shiftLeft_eq]; ring
lemma pL_pk (L : List ℕ) : pL L = pk L.length (fun j => L.getD j 0) := by
  induction L with
  | nil => simp [pL, pk]
  | cons d L ih =>
    rw [pL_cons, ih, pk, pk, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.mul_zero, pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show 5 * (j + 1) = 5 * j + 5 by ring, pow_add]; ring
lemma pL_bit {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : ∀ i, (pL L).testBit i = true ↔ (i % 5 = 0 ∧ i / 5 < L.length ∧ L.getD (i / 5) 0 = 1) := by
  induction L with
  | nil => intro i; simp [pL]
  | cons d L ih =>
    intro i
    have hd := h d (by simp)
    have ih := ih fun x hx => h x (by simp [hx])
    rw [pL_cons, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · have : i / 5 = 0 := by omega
      rw [this]
      rcases Nat.eq_zero_or_pos i with rfl | hp
      · interval_cases d <;> simp
      · constructor
        · intro hb
          have : d.testBit i = false := Nat.testBit_lt_two_pow (lt_of_le_of_lt hd (Nat.one_lt_two_pow (by omega)))
          rw [this] at hb; simp at hb
        · intro hb; omega
    · rw [ih, show i / 5 = (i - 5) / 5 + 1 by omega]
      simp only [List.length_cons, List.getD_cons_succ]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨by omega, by omega, c⟩
lemma pL_isPk {L : List ℕ} (h : ∀ d ∈ L, d ≤ 1) : isPk L.length (pL L) := fun i hi => by
  have := (pL_bit h i).1 hi; exact ⟨this.1, this.2.1⟩
noncomputable section
end
lemma fl0_eq (s : ℕ) (P : List ℕ) : fl0 s P = pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) 0)) := by
  induction P with
  | nil => rfl
  | cons n P ih => rw [List.map_cons, pL_cons, ← ih]; change (fl0 s P) <<< 5 + _ = _; rw [Nat.shiftLeft_eq]; ring
lemma fl1_eq (s : ℕ) (P : List ℕ) : fl1 s P = pL (P.map fun n => bit01 (Nat.beq (Nat.land s n) n)) := by
  induction P with
  | nil => rfl
  | cons n P ih => rw [List.map_cons, pL_cons, ← ih]; change (fl1 s P) <<< 5 + _ = _; rw [Nat.shiftLeft_eq]; ring
lemma mkW_ok (P : List ℕ) (s : ℕ) : WOk P (mkW P s) := by
  have h01 : ∀ f : ℕ → Bool, ∀ d ∈ P.map (fun n => bit01 (f n)), d ≤ 1 := by
    intro f d hd; simp only [List.mem_map] at hd
    obtain ⟨n, _, rfl⟩ := hd; cases f n <;> simp [bit01]
  have bt : ∀ f : ℕ → Bool, ∀ j < P.length, (pL (P.map fun n => bit01 (f n))).testBit (5 * j) = true → f (P.getD j 0) = true := by
    intro f j hj h
    have h := ((pL_bit (h01 f) _).1 h).2.2
    rw [show 5 * j / 5 = j by omega, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp at h ⊢
    cases hf : f P[j] <;> simp [bit01, hf] at h ⊢
  refine ⟨?_, ?_, rfl, fun j hj h => ?_, fun j hj h => ?_⟩
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) 0)
    rw [List.length_map, ← fl0_eq] at this; exact this
  · have := pL_isPk (h01 fun n => Nat.beq (Nat.land s n) n)
    rw [List.length_map, ← fl1_eq] at this; exact this
  · change (fl0 s P).testBit (5 * j) = true at h
    rw [fl0_eq] at h
    exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) 0) j hj h)
  · change (fl1 s P).testBit (5 * j) = true at h
    rw [fl1_eq] at h
    exact Nat.eq_of_beq_eq_true (bt (fun n => Nat.beq (Nat.land s n) n) j hj h)
noncomputable section
end
lemma mkA_eq (P L : List ℕ) : ∀ h, mkA P L h = h (L.map (mkW P)) := by
  induction L with
  | nil => intro h; rfl
  | cons s L ih =>
    intro h
    change st s (fun s => st (fl0 s P) fun a => st (fl1 s P) fun b => st (Nat.lor a b) fun c => mkA P L fun r => h (⟨s, a, b, c, 3, 0⟩ :: r)) = _
    simp only [st_eq]; rw [ih]; rfl
lemma frcP_eq (L : List ℕ) : ∀ h, frcP L h = h L := by
  induction L with
  | nil => intro h; rfl
  | cons s L ih =>
    intro h
    change st s (fun s => frcP L fun r => h (s :: r)) = _
    simp only [st_eq]; rw [ih]
lemma anySub_false {d : Bool} {l : ℕ} {v : List W} : ∀ {c : ℕ} {h : List W → Bool}, (∀ i, c.testBit i = true → l.testBit i = true) → anySub d l v c h = false →
    ∀ r, r.Sublist v → (∀ i, l.testBit i = true → c.testBit i = true ∨ (cov d l r).testBit i = true) → h r = false := by
  induction v with
  | nil => intro c h _ hh r hr _; rw [List.sublist_nil.1 hr]; exact hh
  | cons w v ih =>
    intro c h hcl hh r hr hcov
    change (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (anySub d l v c h) (Nat.beq (Nat.lor c (cov d l v)) l)) true
      (st (Nat.lor c (sp d l w.s)) fun c => anySub d l v c fun r => h (w :: r)) : Bool) = false at hh
    rw [bR, bR, st_eq] at hh
    cases h1 : anySub d l v (Nat.lor c (sp d l w.s)) (fun r => h (w :: r)) with
    | true => rw [h1] at hh; simp at hh
    | false =>
      rw [h1, Bool.cond_false] at hh
      have hc2 : ∀ i, (cov d l v).testBit i = true → l.testBit i = true := by
        intro i hi
        obtain ⟨w', _, hw'⟩ := (cov_bit _ _ _ _).1 hi
        rw [sp_bit, Bool.and_eq_true] at hw'; exact hw'.1
      cases hr with
      | cons _ hr =>
        have : Nat.beq (Nat.lor c (cov d l v)) l = true := by
          rw [Nat.beq_eq]
          apply Nat.eq_of_testBit_eq; intro i
          rw [no, Nat.testBit_or]
          cases hli : l.testBit i with
          | false =>
            by_contra hc
            rw [Bool.not_eq_false, Bool.or_eq_true] at hc
            rcases hc with h | h
            · rw [hcl i h] at hli; simp at hli
            · rw [hc2 i h] at hli; simp at hli
          | true =>
            rcases hcov i hli with h | h
            · rw [h]; rfl
            · obtain ⟨w', hw', h2⟩ := (cov_bit _ _ _ _).1 h
              rw [(cov_bit d l i v).2 ⟨w', hr.subset hw', h2⟩]; simp
        rw [this, Bool.cond_true] at hh
        exact ih hcl hh r hr hcov
      | cons_cons _ hr =>
        rename_i r'
        refine ih (c := Nat.lor c (sp d l w.s)) ?_ h1 r' hr ?_
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true] at hi
          rcases hi with h | h
          · exact hcl i h
          · rw [sp_bit, Bool.and_eq_true] at h; exact h.1
        · intro i hi
          rw [no, Nat.testBit_or, Bool.or_eq_true]
          rcases hcov i hi with h | h
          · exact Or.inl (Or.inl h)
          · change (Nat.lor (sp d l w.s) (cov d l r')).testBit i = true at h
            rw [no, Nat.testBit_or, Bool.or_eq_true] at h
            rcases h with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
lemma addN_cons (o w : ℕ) (t : List ℕ) : addN o (w :: t) = bif Nat.ble w o then (bif Nat.beq o w then w :: t else o :: w :: t) else w :: addN o t := by
  change Bool.rec (motive := fun _ => List ℕ) (w :: addN o t) (Bool.rec (motive := fun _ => List ℕ) (o :: w :: t) (w :: t) (Nat.beq o w)) (Nat.ble w o) = _
  cases Nat.ble w o <;> cases Nat.beq o w <;> rfl
lemma addN_spec {o : ℕ} {v : List ℕ} (hv : Srt v) : Srt (addN o v) ∧ ∀ w, w ∈ addN o v ↔ w = o ∨ w ∈ v := by
  induction v with
  | nil => exact ⟨List.pairwise_singleton _ _, by simp [addN]⟩
  | cons x t ih =>
    have hp := List.pairwise_cons.1 hv
    obtain ⟨i1, i2⟩ := ih hp.2
    rw [addN_cons]
    cases h1 : Nat.ble x o with
    | true =>
      have hle := Nat.le_of_ble_eq_true h1
      cases h2 : Nat.beq o x with
      | true =>
        have e := Nat.eq_of_beq_eq_true h2
        refine ⟨hv, fun w => ?_⟩
        simp only [Bool.cond_true, List.mem_cons]; constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h)
          · exact Or.inl e
          · exact h
      | false =>
        have hne : o ≠ x := fun e => by rw [e, Nat.beq_refl] at h2; simp at h2
        refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, hv⟩, fun w => by simp⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · omega
        · have := hp.1 w hw; omega
    | false =>
      have hlt : o < x := by
        by_contra hc; rw [Nat.ble_eq_true_of_le (by omega)] at h1; simp at h1
      refine ⟨List.pairwise_cons.2 ⟨fun w hw => ?_, i1⟩, fun w => ?_⟩
      · rcases (i2 w).1 hw with rfl | h
        · exact hlt
        · exact hp.1 w h
      · simp only [Bool.cond_false, List.mem_cons, i2]; grind
lemma avl_spec (m : ℕ) (L : List ℕ) : Srt (avl m L) ∧ ∀ w, w ∈ avl m L ↔ w ≠ 0 ∧ w ≠ m ∧ ∃ x ∈ L, w = x &&& m := by
  induction L with
  | nil => exact ⟨List.Pairwise.nil, by simp [avl]⟩
  | cons y L ih =>
    obtain ⟨i1, i2⟩ := ih
    have e : avl m (y :: L) = bif Nat.beq (Nat.land y m) 0 then avl m L else bif Nat.beq (Nat.land y m) m then avl m L else addN (Nat.land y m) (avl m L) := by
      change Bool.rec (motive := fun _ => List ℕ) (Bool.rec (motive := fun _ => List ℕ) (addN (Nat.land y m) (avl m L)) (avl m L) (Nat.beq (Nat.land y m) m)) (avl m L) (Nat.beq (Nat.land y m) 0) = _
      cases Nat.beq (Nat.land y m) 0 <;> cases Nat.beq (Nat.land y m) m <;> rfl
    rw [e]
    cases h1 : Nat.beq (Nat.land y m) 0 with
    | true =>
      have h0 : y &&& m = 0 := Nat.eq_of_beq_eq_true h1
      refine ⟨i1, fun w => ?_⟩
      simp only [Bool.cond_true, i2, List.mem_cons]
      constructor
      · rintro ⟨a, b, x, hx, e⟩; exact ⟨a, b, x, Or.inr hx, e⟩
      · rintro ⟨a, b, x, rfl | hx, e'⟩
        · exact absurd (e'.trans h0) a
        · exact ⟨a, b, x, hx, e'⟩
    | false =>
      cases h1' : Nat.beq (Nat.land y m) m with
      | true =>
        have h0 : y &&& m = m := Nat.eq_of_beq_eq_true h1'
        refine ⟨i1, fun w => ?_⟩
        simp only [Bool.cond_true, Bool.cond_false, i2, List.mem_cons]
        constructor
        · rintro ⟨a, b, x, hx, e⟩; exact ⟨a, b, x, Or.inr hx, e⟩
        · rintro ⟨a, b, x, rfl | hx, e'⟩
          · exact absurd (e'.trans h0) b
          · exact ⟨a, b, x, hx, e'⟩
      | false =>
        have n1 : y &&& m ≠ 0 := fun e => by
          have : Nat.beq (Nat.land y m) 0 = true := by rw [nl, e]; rfl
          rw [this] at h1; simp at h1
        have n2 : y &&& m ≠ m := fun e => by
          have : Nat.beq (Nat.land y m) m = true := by rw [nl, e]; exact Nat.beq_refl m
          rw [this] at h1'; simp at h1'
        obtain ⟨j1, j2⟩ := addN_spec (o := Nat.land y m) i1
        refine ⟨j1, fun w => ?_⟩
        rw [Bool.cond_false, Bool.cond_false, j2, i2]
        constructor
        · rintro (rfl | ⟨a, b, x, hx, e'⟩)
          · exact ⟨n1, n2, y, by simp, rfl⟩
          · exact ⟨a, b, x, by simp [hx], e'⟩
        · rintro ⟨a, b, x, hx, e'⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · exact Or.inl e'
          · exact Or.inr ⟨a, b, x, hx, e'⟩
lemma hb_mod (H x : ℕ) : hb H x = hb H (x % MM) := by
  unfold hb
  change Nat.beq ((H >>> (x % MM)) &&& 1) 1 = Nat.beq ((H >>> (x % MM % MM)) &&& 1) 1
  rw [Nat.mod_mod]
lemma fbOk_spec {E F : List (Bool × ℕ × ℕ)} {fb : ℕ × ℕ} (h : fbOk E F fb = true) {x y : ℕ} (hx : x ∈ WZ E 0) (hy : y ∈ WZ E 0) (hxy : x ≠ y) {d : Bool}
    (hb : fbit fb.1 fb.2 (op d x y) = true) : ∃ f ∈ F, op d x y = tw f &&& mz 0 := by
  obtain ⟨wx, hwx, rfl⟩ := hx
  obtain ⟨wy, hwy, rfl⟩ := hy
  simp only [fbOk, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.any_eq_true, exists_exists_and_eq_and] at h
  have h := (h wx hwx wy hwy).resolve_left fun e => hxy (Nat.eq_of_beq_eq_true e)
  simp only [nl, no] at h
  cases d with
  | false =>
    rcases h.1 with h | ⟨f, hf, h⟩
    · change fbit fb.1 fb.2 (wx &&& mz 0 &&& (wy &&& mz 0)) = true at hb
      rw [h] at hb; simp at hb
    · exact ⟨f, hf, Nat.eq_of_beq_eq_true h⟩
  | true =>
    rcases h.2 with h | ⟨f, hf, h⟩
    · change fbit fb.1 fb.2 (wx &&& mz 0 ||| (wy &&& mz 0)) = true at hb
      rw [h] at hb; simp at hb
    · exact ⟨f, hf, Nat.eq_of_beq_eq_true h⟩
lemma fbit_triv (s : ℕ) : fbit 1 0 s = false := by
  unfold fbit
  change Nat.beq ((0 >>> (s % 1)) &&& 1) 1 = false
  rw [Nat.zero_shiftRight]; rfl
lemma sumc_eq {P : List ℕ} {v : List W} (hw : ∀ w ∈ v, WOk P w) : sumc v = pk P.length (cnt v) := by
  induction v with
  | nil => simp [sumc, pk, cnt]
  | cons w v ih =>
    change w.c + sumc v = _
    rw [ih fun x hx => hw x (by simp [hx]), fl_pk (hw w (by simp)), pk_add]
    exact pk_congr fun j _ => by rw [cnt_cons]
lemma pk16 (Q : List (ℕ × ℕ)) (K : ℕ) : pL (Q.map fun e => 16 + (K - e.2)) = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2)) := by
  rw [pL_pk, PZ, List.length_map, List.length_map]
  refine pk_congr fun j hj => ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
lemma RZ_set (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : {x | RZ E Z x ≠ 0} = WZ E Z := by
  ext x; simp only [RZ, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]
lemma RZ_mem {E : List (Bool × ℕ × ℕ)} {Z x : ℕ} (h : RZ E Z x ≠ 0) : x ∈ WZ E Z := by
  have : x ∈ {x | RZ E Z x ≠ 0} := h
  rwa [RZ_set] at this
lemma RZ_R2 (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : ∀ d a b, (RZ E Z a = 0 ∨ RZ E Z b = 0) → Al (RZ E Z) d a b := by
  intro d a b h
  unfold Al
  rcases h with h | h <;> rw [h] <;> simp
lemma hasP_ok {p : ℕ} {v : List W} (h : p = 0 ∨ ∃ w ∈ v, w.s = p) : hasP p v = true := by
  unfold hasP
  rw [bR]
  rcases h with rfl | ⟨w, hw, rfl⟩
  · rfl
  · have : (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) = true := by
      induction v with
      | nil => simp at hw
      | cons x v ih =>
        change (Bool.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun w' _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq w'.s w.s)) v : Bool) true (Nat.beq x.s w.s) : Bool) = true
        rw [bR]
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · rw [Nat.beq_refl]; rfl
        · rw [ih hw]; cases Nat.beq x.s w.s <;> rfl
    rw [this]; cases Nat.beq w.s 0 <;> rfl
noncomputable section
end
lemma frcQ_eq (Q : List (ℕ × ℕ)) : ∀ h, frcQ Q h = h Q := by
  induction Q with
  | nil => intro h; rfl
  | cons x Q ih =>
    intro h
    change st x.1 (fun c => st x.2 fun L => frcQ Q fun r => h ((c, L) :: r)) = _
    simp only [st_eq]; rw [ih]
lemma lnW_eq (v : List W) : lnW v = v.length := by
  induction v with
  | nil => rfl
  | cons w v ih => change Nat.succ (lnW v) = _; rw [ih]; rfl
lemma anyN_false {h : ℕ → Bool} {L : List ℕ} (hh : anyN h L = false) : ∀ t ∈ L, h t = false := by
  induction L with
  | nil => simp
  | cons a L ih =>
    change (Bool.rec (motive := fun _ => Bool) (anyN h L) true (h a) : Bool) = false at hh
    rw [bR] at hh
    intro t ht
    cases ha : h a with
    | true => rw [ha] at hh; simp at hh
    | false =>
      rw [ha, Bool.cond_false] at hh
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ha
      · exact ih hh t ht
lemma pre_eq (E : List (Bool × ℕ × ℕ)) (Q : List (ℕ × ℕ)) (Z K : ℕ) (h : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool) :
    pre E Q Z K h = h (lz Z) (mz Z) (npOf (PZ Q)) (pL (Q.map fun _ => 16)) (pL (Q.map fun e => 16 + (K - e.2))) (pwr E Z) ((avl (mz Z) (rawL E)).map (mkW (PZ Q))) := by
  simp only [pre, frcQ_eq, frcP_eq, st_eq, mkA_eq]
lemma chkT_chk {top : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool} {E : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {fb : ℕ × ℕ} {Z K : ℕ} {ts : List ℕ} {H ph : ℕ}
    (h : chkT top E Q fb Z K ts H ph = false) : ∀ t ∈ ts, chkG top E Q fb Z K t H ph = false := by
  intro t ht
  simp only [chkT, chkG, st_eq, pre_eq] at h ⊢
  exact anyN_false h t ht
lemma RZ_RR (E : List (Bool × ℕ × ℕ)) (Z : ℕ) : ∀ d a b, RZ E Z a ≠ 0 → RZ E Z b ≠ 0 → ¬ Al (RZ E Z) d a b := by
  intro d a b ha hb h
  have h3 : ∀ x, RZ E Z x ≠ 0 → RZ E Z x = 3 := by
    intro x hx; unfold RZ at hx ⊢; split_ifs at hx ⊢ with h
    · rfl
    · simp at hx
  unfold Al at h
  rw [h3 a ha, h3 b hb] at h
  cases d <;> simp at h
theorem imp_FK {top : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List W → Bool} (htop : TopOk top)
    {E F : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {fb : ℕ × ℕ} {Z L K : ℕ} (hLK : L ≤ K + 1) (hK : K ≤ 20) (hK2 : ∀ e ∈ Q, K ≤ e.2 + 15) (hE : E = [] ∨ ∃ e, E = [e] ∧ e.2.1 < 10 ∧ e.2.2 < 10 ∧ Imp [] Z L)
    (hp : pOk Z Q = true) (hI : ∀ e ∈ Q, Imp E e.1 e.2)
    (hfb : fb = (1, 0) ∨ (Z = 0 ∧ fbOk E F fb = true)) (hF : ∀ e ∈ F, Imp [e] 0 (L - 1 + E.length))
    (hb : (∃ e ∈ Q, L ≤ e.2) ∨ ∀ t < L, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkG top E Q fb Z K t p.1 p.2 = false) : Imp E Z L := by
  intro q hq hsol
  simp only [pOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hp
  obtain ⟨⟨hp0, hp1⟩, hp2⟩ := hp
  have nb : ∀ {x y : ℕ}, Nat.beq x y = false → x ≠ y := fun h e => by rw [e, Nat.beq_refl] at h; simp at h
  have hT : tz Z &&& mz Z = tz Z := by simp only [tz, nl, Nat.and_assoc, Nat.and_self]
  have hE1 : E.length ≤ 1 := by rcases hE with rfl | ⟨e, rfl, _⟩ <;> simp
  classical
  have hex : ∃ q, Sol Z0 (mz Z) (tz Z) q (C (mz Z) (WZ E Z)) := ⟨q, hsol⟩
  have hqL : Nat.find hex < L := lt_of_le_of_lt (Nat.find_min' hex hsol) hq
  obtain ⟨k, hk, t, S, hS, hl⟩ := (Nat.find_spec hex).live
  have hCS : C (mz Z) (S : Set ℕ) ⊆ C (mz Z) (WZ E Z) := by
    rintro x (hx | hx)
    · exact hS hx
    · exact Or.inr hx
  have hkeq : k = Nat.find hex := le_antisymm hk (Nat.find_min' hex (hl.sol.mono le_rfl hS))
  have hm : Min Z0 (mz Z) (tz Z) k t S := ⟨hl, fun q' hq' hs => Nat.find_min hex (by omega) (hs.mono le_rfl hCS)⟩
  have hbd : ∀ x ∈ S, x &&& mz Z = x := by
    intro x hx
    rcases hS hx with ⟨w, _, rfl⟩ | h
    · rw [Nat.and_assoc, Nat.and_self]
    · simp at h; rcases h with rfl | rfl <;> simp
  obtain ⟨h0, h1⟩ := hm.proper hT (nb hp0) (nb hp1) hbd
  have hSW : (S : Set ℕ) ⊆ WZ E Z := by
    intro x hx
    rcases hS hx with h | h
    · exact h
    · simp at h; rcases h with rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
  have hproj : ∀ e ∈ Q, mz e.1 &&& mz Z = mz e.1 ∧ tz e.1 ≠ 0 ∧ tz e.1 ≠ mz e.1 := by
    intro e he
    obtain ⟨⟨a, b⟩, c⟩ := hp2 e he
    exact ⟨Nat.eq_of_beq_eq_true a, nb b, nb c⟩
  have hno : ∀ e ∈ Q, ∀ q < e.2, ¬ Sol Z0 (mz e.1) (tz Z &&& mz e.1) q (C (mz e.1) (Im (mz e.1) S)) := by
    intro e he q hq hs
    have h3 := (hproj e he).1
    rw [tz_sub h3] at hs
    exact hI e he q hq (hs.mono le_rfl (C_mono (Im_WZ h3 hSW)))
  have htk := hm.size.2
  rcases hb with ⟨e, he, hle⟩ | hb
  · have h3 := hproj e he
    obtain ⟨q', hq', hs'⟩ := hm.const h3.1 (by rw [tz_sub h3.1]; exact h3.2.1) (by rw [tz_sub h3.1]; exact h3.2.2)
    exact hno e he q' (by omega) hs'
  have hpw : pwr E Z = 0 ∨ pwr E Z ∈ S := by
    rcases hE with rfl | ⟨e, rfl, _, _, hraw⟩
    · exact Or.inl rfl
    · by_contra hc
      push Not at hc
      refine hraw k (by omega) (hl.sol.mono le_rfl ?_)
      intro x hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      simp only [rawL, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact Or.inl ⟨w, by simp only [rawL, List.map_nil, List.append_nil]; exact hw, rfl⟩
      · have hx : tw e &&& mz Z ∈ S := by simpa using hx
        exact absurd (show pwr [e] Z ∈ S from hx) hc.2
  obtain ⟨M, hMf, hchk⟩ := hb t (by omega)
  obtain ⟨a1, a2⟩ := avl_spec (mz Z) (rawL E)
  set v := ((avl (mz Z) (rawL E)).filter (fun s => decide (s ∈ S))).map (mkW (PZ Q)) with hv
  have hsub : v.Sublist ((avl (mz Z) (rawL E)).map (mkW (PZ Q))) := List.filter_sublist.map _
  have hvs : v.map W.s = (avl (mz Z) (rawL E)).filter (fun s => decide (s ∈ S)) := by
    rw [hv, List.map_map]; exact List.map_id _
  have hnd : (v.map W.s).Nodup := by
    rw [hvs]
    exact (a1.sublist List.filter_sublist).imp fun h => Nat.ne_of_gt h
  have hrep : Rep v S := by
    refine ⟨hnd, Finset.ext fun x => ?_⟩
    rw [List.mem_toFinset, hvs, List.mem_filter, a2]
    constructor
    · rintro ⟨_, hx⟩; simpa using hx
    · intro hx
      obtain ⟨w, hw, rfl⟩ := hSW hx
      exact ⟨⟨fun e => h0 (e ▸ hx), fun e => h1 (e ▸ hx), w, hw, rfl⟩, by simpa using hx⟩
  have hvm : ∀ w ∈ v, ∃ x ∈ rawL E, w = mkW (PZ Q) (x &&& mz Z) := by
    intro w hw
    rw [hv, List.mem_map] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    obtain ⟨_, _, x, hx, rfl⟩ := (a2 s).1 (List.mem_of_mem_filter hs)
    exact ⟨x, hx, rfl⟩
  have hwok : ∀ w ∈ v, WOk (PZ Q) w := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := hvm w hw; exact mkW_ok _ _
  have hcod : ∀ w ∈ v, w.r = RZ E Z w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hvm w hw
    have : x &&& mz Z ∈ WZ E Z := ⟨x, hx, rfl⟩
    change 3 = RZ E Z (x &&& mz Z)
    rw [RZ, if_pos this]
  have hgood : ∀ w ∈ v, Good (lz Z) w.s := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hvm w hw; exact wire_good hx Z
  have hd0 : ∀ w ∈ v, w.d = 0 := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hvm w hw; rfl
  have hPlen : (PZ Q).length = Q.length := by simp [PZ]
  have hPget : ∀ j < (PZ Q).length, (PZ Q).getD j 0 = mz (Q.getD j (0, K)).1 ∧ Q.getD j (0, K) ∈ Q := by
    intro j hj
    rw [hPlen] at hj
    simp [PZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
  have X : Ctx (PZ Q) (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (npOf (PZ Q)) (tz Z) := by
    refine ⟨fun i hi => lz_lg Z i hi, fun j hj => ?_, ?_, ⟨fun j => (PZ Q).getD j 0, fun j _ => PZ_lt Q j, npOf_eq _, fun j _ _ => Nat.and_self _⟩⟩
    · obtain ⟨e1, e2⟩ := hPget j hj
      have h3 := hproj _ e2
      rw [e1, tz_sub h3.1]; exact h3
    · rw [pL_pk, List.length_map, hPlen]
      refine pk_congr fun j hj => ?_
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
  have hA : ∀ j < (PZ Q).length, Acc ((PZ Q).getD j 0) (tz Z) K (K - (Q.getD j (0, K)).2) (fun _ => 0) S := by
    intro j hj
    obtain ⟨e1, e2⟩ := hPget j hj
    rw [e1]
    exact Acc.start (L := (Q.getD j (0, K)).2) (hno _ e2) subset_rfl (by omega)
  have hle := cnt_le X (D := fun _ _ => 0) hrep hwok hA hm (by omega)
  have hz : pL (Q.map fun e => 16 + (K - e.2)) - sumc v = pk (PZ Q).length (fun j => 16 + (K - (Q.getD j (0, K)).2) - cnt v j) := by
    rw [sumc_eq hwok, pk16, pk_sub]
    intro j hj; have := hle j hj; omega
  have hst : StOk (PZ Q) (tz Z) (lz Z) K (pL (Q.map fun e => 16 + (K - e.2)) - sumc v) v S := by
    rw [hz]
    exact StOk.start hrep hwok hgood (by omega) (fun j hj => by have h15 := hK2 _ (hPget j hj).2; omega) hd0 hA
  have hcov : ∀ i, (lz Z).testBit i = true → (0 : ℕ).testBit i = true ∨ (cov (pos t) (lz Z) v).testBit i = true := by
    intro i hli
    right
    rw [cov_bit]
    obtain ⟨⟨m1, m2, t1, t2⟩, _⟩ := lz_lg Z i hli
    obtain ⟨w, hw, hs⟩ := hl.cov m1 m2 t1 t2
    obtain ⟨w', hw', rfl⟩ := hrep.mem.1 hw
    exact ⟨w', hw', by rw [sp_bit, hli, show pos t = pos' t by cases t <;> simp [pos, pos'], hs]; rfl⟩
  have hsz := hm.size.1
  have hcard := hrep.card
  have hble : Nat.ble (lnW v) (Nat.sub (Nat.succ K) t) = true := Nat.ble_eq_true_of_le (by
    rw [lnW_eq]; change v.length ≤ K + 1 - t; omega)
  have hhas : hasP (pwr E Z) v = true := hasP_ok (hpw.imp id fun h => hrep.mem.1 h)
  have all : ∀ p ∈ M, top (lz Z) (mz Z) (pL (Q.map fun _ => 16)) (npOf (PZ Q)) fb.1 fb.2 K p.1 p.2 K t (pL (Q.map fun e => 16 + (K - e.2)) - sumc v) v = false := by
    intro p hpM
    have h2 := hchk p hpM
    simp only [chkG, st_eq, pre_eq] at h2
    have h3 := anySub_false (by simp) h2 v hsub hcov
    simp only [startG, bR, hhas, hble, Bool.cond_true] at h3
    exact child_sound X (f := fun z r => top (lz Z) (mz Z) _ (npOf (PZ Q)) fb.1 fb.2 K p.1 p.2 K t z r) (fun h => rfl) rfl hst hm (by omega) h3
  have hW : {x | RZ E Z x ≠ 0} ∪ (S : Set ℕ) = WZ E Z := by rw [RZ_set]; exact Set.union_eq_self_of_subset_right hSW
  refine htop X (RZ_RR E Z) (RZ_R2 E Z) (Fs := {s | ∃ f ∈ F, s = tw f &&& mz Z ∧ Z = 0}) hMf all hst hcod (by omega) hl ?_ ?_ ?_ ?_
  · intro q hq hs
    rw [hW] at hs
    exact Nat.find_min hex (show q < Nat.find hex by omega) hs
  · intro d x y hxy hx hy hbit
    rcases hfb with rfl | ⟨rfl, hfb⟩
    · rw [fbit_triv] at hbit; simp at hbit
    · obtain ⟨f, hf, e⟩ := fbOk_spec hfb (RZ_mem hx) (RZ_mem hy) hxy hbit
      exact ⟨f, hf, e, rfl⟩
  · rintro s ⟨f, hf, rfl, rfl⟩ q hq hs
    rw [hW] at hs
    exact forb_ok hE1 (hF f hf) q (by omega) hs
  · intro x hx
    have h := hSW hx
    rw [← RZ_set] at h
    exact h
lemma Live.W {m T k t : ℕ} {S : Finset ℕ} {Q : Set ℕ} (hl : Live R m T k t S) (hQ : (S : Set ℕ) ⊆ Q) : Sol Z0 m T k Q := hl.sol.mono le_rfl hQ
lemma front {m T : ℕ} (hR : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {k t : ℕ} {S : Finset ℕ} (hl : Live Z0 m T k t S)
    (hm : ∀ q < k, ¬ Sol Z0 m T q (C m ({x | R x ≠ 0} ∪ (S : Set ℕ)))) :
    Live R m T k t S ∨ ∃ k0 d a b S1, k = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 := by
  induction hl with
  | stop => exact Or.inl .stop
  | @un k t a U hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hfr : a ^^^ m ∉ C m (Q ∪ ((insert a U : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : a ^^^ m ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (a ^^^ m) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (a ^^^ m) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.un (a := a) (Or.inl (Or.inr (by simp))) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal⟩, hl1⟩
    · exact Or.inl (.un h)
    · have nx : x ≠ a ^^^ m := fun e => hx (e ▸ hfR)
      have ny : y ≠ a ^^^ m := fun e => hy (e ▸ hfR)
      have hmV : a ^^^ m ∈ V := by
        have : a ^^^ m ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase (a ^^^ m))) := by
        ext z
        by_cases hz : z = a ^^^ m
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert (a ^^^ m) U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert (op d x y) (V.erase (a ^^^ m))), rfl, hx, hy,
        ⟨hxy, insert a (V.erase (a ^^^ m)), ?_, ?_, hal⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]; grind
      · ext z; simp only [Finset.mem_insert]; grind
      · refine .un ?_
        have : insert (a ^^^ m) (insert (op d x y) (V.erase (a ^^^ m))) = insert (op d x y) V := by
          rw [Finset.insert_comm, Finset.insert_erase hmV]
        rw [this]; exact hl1
  | @bi k t d0 a b U hab hal0 hl ih =>
    set Q : Set ℕ := {x | R x ≠ 0} with hQ
    have hb0 : Bi Z0 d0 a b (insert a (insert b U)) (insert (op d0 a b) U) := ⟨hab, U, rfl, rfl, hal0⟩
    by_cases hW : R a ≠ 0 ∧ R b ≠ 0
    · exact Or.inr ⟨k, d0, a, b, _, rfl, hW.1, hW.2, hb0, hl⟩
    have hal : Al R d0 a b := hR _ _ _ (by
      by_contra hc; push Not at hc; exact hW hc)
    have hfr : op d0 a b ∉ C m (Q ∪ ((insert a (insert b U) : Finset ℕ) : Set ℕ)) := by
      intro hg
      apply hm k (by omega)
      refine hl.sol.mono le_rfl fun x hx => ?_
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hx
      · exact hg
      · exact Or.inl (Or.inr (by simp [hx]))
    have hfU : op d0 a b ∉ U := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfa : op d0 a b ≠ a := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfb : op d0 a b ≠ b := fun h => hfr (Or.inl (Or.inr (by simp [h])))
    have hfR : R (op d0 a b) = 0 := by
      by_contra h; exact hfr (Or.inl (Or.inl h))
    have hm' : ∀ q < k, ¬ Sol Z0 m T q (C m (Q ∪ ((insert (op d0 a b) U : Finset ℕ) : Set ℕ))) := by
      intro q hq hs
      refine hm (q + 1) (by omega) (.bi (d := d0) (a := a) (b := b) (Or.inl (Or.inr (by simp))) (Or.inl (Or.inr (by simp))) (al0 _ _ _) (hs.mono le_rfl ?_))
      rintro x ((hx | hx) | hx)
      · exact Or.inr (Or.inl (Or.inl hx))
      · simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr (by simp [hx])))
      · exact Or.inr (Or.inr hx)
    rcases ih hm' with h | ⟨k0, d, x, y, S1, rfl, hx, hy, ⟨hxy, V, e1, rfl, hal'⟩, hl1⟩
    · exact Or.inl (.bi hab hal h)
    · set o := op d0 a b with ho
      have nx : x ≠ o := fun e => hx (e ▸ hfR)
      have ny : y ≠ o := fun e => hy (e ▸ hfR)
      have hmV : o ∈ V := by
        have : o ∈ insert x (insert y V) := by rw [← e1]; simp
        simp at this
        rcases this with h | h | h
        · exact absurd h.symm nx
        · exact absurd h.symm ny
        · exact h
      have eU : U = insert x (insert y (V.erase o)) := by
        ext z
        by_cases hz : z = o
        · subst hz
          simp [hfU, Ne.symm nx, Ne.symm ny]
        · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
          simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
          exact this
      refine Or.inr ⟨k0 + 1, d, x, y, insert a (insert b (insert (op d x y) (V.erase o))), rfl, hx, hy,
        ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
      · rw [eU]; ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
      · ext z; simp only [Finset.mem_insert]
        constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
      · refine .bi hab hal0 ?_
        have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
          rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
        rw [this]; exact hl1
lemma MW.min {m T k t : ℕ} {S : Finset ℕ} (h : MW R m T k S) (hl : Live Z0 m T k t S) : Min Z0 m T k t S :=
  ⟨hl, fun q hq hs => h q hq (hs.mono le_rfl (C_mono Set.subset_union_right))⟩
lemma step_sub {m : ℕ} {A : Set ℕ} {S S1 : Finset ℕ} {g : ℕ} (h : S1 ⊆ insert g S) :
    C m (A ∪ (S1 : Set ℕ)) ⊆ insert g (C m (A ∪ (S : Set ℕ))) := by
  rintro x ((hx | hx) | hx)
  · exact Or.inr (Or.inl (Or.inl hx))
  · have hx' := h hx
    simp only [Finset.mem_insert] at hx'
    rcases hx' with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (Or.inr hx'))
  · exact Or.inr (Or.inr hx)
lemma MW.bi {m T k a b : ℕ} {d : Bool} {S S1 : Finset ℕ} (h : MW R m T (k + 1) S) (hb : Bi Z0 d a b S S1) : MW R m T k S1 := by
  intro q hq hs
  exact h (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr hb.sub.1)) (Or.inl (Or.inr hb.sub.2.1)) (al0 _ _ _) (hs.mono le_rfl (step_sub hb.sub.2.2)))
lemma MF.bi {m T k a b : ℕ} {Fs : Set ℕ} {d : Bool} {S S1 : Finset ℕ} (h : MF R m T (k + 1) Fs S) (hb : Bi Z0 d a b S S1) : MF R m T k Fs S1 := by
  intro s hsF q hq hs
  refine h s hsF (q + 1) (by omega) (.bi (d := d) (a := a) (b := b) (Or.inl (Or.inr (Or.inr hb.sub.1))) (Or.inl (Or.inr (Or.inr hb.sub.2.1))) (al0 _ _ _) (hs.mono le_rfl ?_))
  rw [← Set.insert_union, ← Set.insert_union]
  exact step_sub hb.sub.2.2
lemma MF.gate {m T k t a b : ℕ} {Fs : Set ℕ} {d : Bool} {S S1 : Finset ℕ} (h : MF R m T (k + 1) Fs S) (hb : Bi Z0 d a b S S1) (hl : Live Z0 m T k t S1)
    (hg : op d a b ∈ Fs) : False := by
  refine h _ hg k (by omega) (hl.sol.mono le_rfl fun x hx => ?_)
  have hx' := hb.sub.2.2 hx
  simp only [Finset.mem_insert] at hx'
  rcases hx' with rfl | hx'
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inr hx'))
lemma exch {m T k t : ℕ} {d0 d : Bool} {a b x y : ℕ} {S S1 S2 : Finset ℕ} (hb : Bi Z0 d0 a b S S1) (hoS : op d0 a b ∉ S) (hoR : R (op d0 a b) = 0)
    (hx : R x ≠ 0) (hy : R y ≠ 0) (hb2 : Bi Z0 d x y S1 S2) (hl : Live Z0 m T k t S2) : ∃ S3, Bi Z0 d x y S S3 ∧ Live Z0 m T (k + 1) t S3 := by
  obtain ⟨hab, U, rfl, rfl, hal0⟩ := hb
  obtain ⟨hxy, V, e1, rfl, hal'⟩ := hb2
  have hfU : op d0 a b ∉ U := fun h => hoS (by simp [h])
  set o := op d0 a b with ho
  have nx : x ≠ o := fun e => hx (e ▸ hoR)
  have ny : y ≠ o := fun e => hy (e ▸ hoR)
  have hmV : o ∈ V := by
    have : o ∈ insert x (insert y V) := by rw [← e1]; simp
    simp at this
    rcases this with h | h | h
    · exact absurd h.symm nx
    · exact absurd h.symm ny
    · exact h
  have eU : U = insert x (insert y (V.erase o)) := by
    ext z
    by_cases hz : z = o
    · subst hz
      simp [hfU, Ne.symm nx, Ne.symm ny]
    · have : z ∈ insert o U ↔ z ∈ insert x (insert y V) := by rw [e1]
      simp only [Finset.mem_insert, hz, false_or, Finset.mem_erase, ne_eq, not_false_eq_true, true_and] at this ⊢
      exact this
  refine ⟨insert a (insert b (insert (op d x y) (V.erase o))), ⟨hxy, insert a (insert b (V.erase o)), ?_, ?_, hal'⟩, ?_⟩
  · rw [eU]; ext z; simp only [Finset.mem_insert]
    constructor <;> (rintro (h | h | h | h | h) <;> simp only [h, true_or, or_true])
  · ext z; simp only [Finset.mem_insert]
    constructor <;> (rintro (h | h | h | h) <;> simp only [h, true_or, or_true])
  · refine .bi hab hal0 ?_
    have : insert (op d0 a b) (insert (op d x y) (V.erase o)) = insert (op d x y) V := by
      rw [Finset.insert_comm, ← ho, Finset.insert_erase hmV]
    rw [this]; exact hl
theorem phase_step (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {P : List ℕ} {m T l k k' t : ℕ} {f : ℕ → List W → Bool} {v : List W} {S : Finset ℕ} {fm fh : ℕ} {Fs : Set ℕ}
    (hrep : Rep v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : MW R m T k' S) (hFb : MF R m T k' Fs S)
    (hfb : ∀ d x y, x ≠ y → R x ≠ 0 → R y ≠ 0 → fbit fm fh (op d x y) = true → op d x y ∈ Fs)
    (hO : Ord R m T k' t S) (hA : ¬ Min R m T k' t S)
    (hB : ∀ (d : Bool) (a c : W) (S1 : Finset ℕ) (k0 : ℕ), a ∈ v → c ∈ v → a.s ≠ c.s → a.r ≠ 0 → c.r ≠ 0 → k' = k0 + 1 → Bi Z0 d a.s c.s S S1 → Live Z0 m T k0 t S1 →
      fbit fm fh (op d a.s c.s) = false → (∀ w ∈ S, R w = 0 → w < op d a.s c.s) → ∃ z' r, f z' r = false ∧ StOk P T l (k - 1) z' r S1 ∧ ∀ w ∈ r, (w.s = op d a.s c.s ∧ w.r = 0) ∨ ∃ w' ∈ v, w'.s = w.s ∧ w'.r = w.r)
    (hF : ∀ (z' : ℕ) (r : List W) (S1 : Finset ℕ), f z' r = false → StOk P T l (k - 1) z' r S1 → (∀ w ∈ r, w.r = R w.s) → ∀ k0 ≤ k - 1, Live Z0 m T k0 t S1 →
      MW R m T k0 S1 → MF R m T k0 Fs S1 → Ord R m T k0 t S1 → False) : False := by
  rcases front hR2 hl hmW with hlR | hfront
  · exact hA ⟨hlR, (hmW.min hl).2⟩
  · classical
    have hex : ∃ s, ∃ k0 d a b S1, k' = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 ∧ op d a b = s := by
      obtain ⟨k0, d, a, b, S1, h1, h2, h3, h4, h5⟩ := hfront
      exact ⟨_, k0, d, a, b, S1, h1, h2, h3, h4, h5, rfl⟩
    have hmn : ∀ s, (∃ k0 d a b S1, k' = k0 + 1 ∧ R a ≠ 0 ∧ R b ≠ 0 ∧ Bi Z0 d a b S S1 ∧ Live Z0 m T k0 t S1 ∧ op d a b = s) → Nat.find hex ≤ s :=
      fun s h => Nat.find_min' hex h
    obtain ⟨k0, d, a, b, S1, hk0, ha, hb', hb, hl1, hmv⟩ := Nat.find_spec hex
    rw [← hmv] at hmn
    subst hk0
    obtain ⟨wa, hwa, rfl⟩ := hrep.mem.1 hb.sub.1
    obtain ⟨wb, hwb, rfl⟩ := hrep.mem.1 hb.sub.2.1
    have hnf : fbit fm fh (op d wa.s wb.s) = false := by
      by_contra hc
      exact hFb.gate hb hl1 (hfb d wa.s wb.s hb.1 ha hb' (by simpa using hc))
    obtain ⟨z', r, hf, hst, hmem⟩ := hB d wa wb S1 k0 hwa hwb hb.1 (by rw [hcod wa hwa]; exact ha) (by rw [hcod wb hwb]; exact hb') rfl hb hl1 hnf (hO k0 d _ _ S1 rfl ha hb' hb hl1)
    have hfr : R (op d wa.s wb.s) = 0 := by
      by_contra hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inl hne)
      · exact Or.inl (Or.inr hx')
    have hoS : op d wa.s wb.s ∉ S := by
      intro hne
      refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
      have hx' := hb.sub.2.2 hx
      simp only [Finset.mem_insert] at hx'
      rcases hx' with rfl | hx'
      · exact Or.inl (Or.inr hne)
      · exact Or.inl (Or.inr hx')
    have hoS1 : op d wa.s wb.s ∈ S1 := by
      obtain ⟨_, U, _, rfl, _⟩ := hb
      simp
    have hO1 : Ord R m T k0 t S1 := by
      intro k1 d' x y S2 hk1 hx hy hb2 hl2 w hw hwR
      subst hk1
      obtain ⟨S3, hb3, hl3⟩ := exch hb hoS hfr hx hy hb2 hl2
      have hle := hmn _ ⟨_, d', x, y, S3, rfl, hx, hy, hb3, hl3, rfl⟩
      have hne : op d wa.s wb.s ≠ op d' x y := by
        intro e
        refine hmW.bi hb k1 (by omega) (hl2.sol.mono le_rfl fun u hu => ?_)
        have hu' := hb2.sub.2.2 hu
        simp only [Finset.mem_insert] at hu'
        rcases hu' with rfl | hu'
        · rw [← e]; exact Or.inl (Or.inr hoS1)
        · exact Or.inl (Or.inr hu')
      have hlt : op d wa.s wb.s < op d' x y := lt_of_le_of_ne hle hne
      have hw' := hb.sub.2.2 hw
      simp only [Finset.mem_insert] at hw'
      rcases hw' with rfl | hw'
      · exact hlt
      · exact lt_trans (hO _ d _ _ S1 rfl ha hb' hb hl1 w hw' hwR) hlt
    refine hF z' r S1 hf hst ?_ k0 (by omega) hl1 (hmW.bi hb) (hFb.bi hb) hO1
    intro w hw
    rcases hmem w hw with ⟨e1, e2⟩ | ⟨w', hw', e1, e2⟩
    · rw [e1, e2, hfr]
    · rw [← e1, ← e2]; exact hcod w' hw'
noncomputable section
end
lemma pairsC_false {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) :
    xs.Pairwise (fun a b => hb H (a.s + b.s) = true → h a b = false) := by
  induction xs with
  | nil => simp
  | cons a r ih =>
    change (Bool.rec (motive := fun _ => Bool) (pairsC H h r) true
      (scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r) : Bool) = false at hp
    rw [bR] at hp
    rw [List.pairwise_cons]
    constructor
    · intro b hbm hi
      have h1 : scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r = false := by
        revert hp
        cases scan (fun x => Bool.rec (motive := fun _ => Bool) false (h a x) (hb H (Nat.add a.s x.s))) r <;> simp
      have h2 := scan_false h1 b hbm
      beta_reduce at h2
      rw [bR] at h2
      have h3 : hb H (Nat.add a.s b.s) = true := hi
      rwa [h3, Bool.cond_true] at h2
    · apply ih; revert hp; cases pairsC H h r <;> simp
lemma pairsC_any {H : ℕ} {h : X → X → Bool} {xs : List X} (hp : pairsC H h xs = false) {a c : X} (ha : a ∈ xs) (hc : c ∈ xs) (hne : a ≠ c) (hb' : hb H (a.s + c.s) = true) :
    h a c = false ∨ h c a = false := by
  have : Std.Symm (fun a b : X => hb H (a.s + b.s) = true → (h a b = false ∨ h b a = false)) :=
    ⟨fun a b h e => (h (by rw [Nat.add_comm]; exact e)).symm⟩
  exact ((pairsC_false hp).imp (S := fun a b => hb H (a.s + b.s) = true → (h a b = false ∨ h b a = false)) fun h e => Or.inl (h e)).forall ha hc hne hb'
lemma or_f {a b : Bool} (h : (Bool.rec (motive := fun _ => Bool) b true a : Bool) = false) : a = false ∧ b = false := by
  cases a <;> simp_all
lemma KP.toR {m T k' t : ℕ} {S : Finset ℕ} {v : List W} {κ : ℕ → Bool} {κ2 : ℕ → ℕ → Bool} (h : KP Z0 m T k' t S v κ κ2) : KP R m T k' t S v κ κ2 :=
  ⟨fun e hb hl ha hb' => h.g1 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b) ha hb',
    fun e hb hl ha hb' => h.g2 e (hb.rel fun d a b _ => al0 d a b) (hl.rel fun d a b _ => al0 d a b) ha hb'⟩
lemma lof_spec (v : List W) : lof v = 0 ∨ ∃ w ∈ v, w.r = 0 ∧ w.s = lof v := by
  induction v with
  | nil => exact Or.inl rfl
  | cons w v ih =>
    have e : lof (w :: v) = bif Nat.beq w.r 0 then w.s else lof v := by
      change (Bool.rec (motive := fun _ => Nat) (lof v) w.s (Nat.beq w.r 0) : Nat) = _
      cases Nat.beq w.r 0 <;> rfl
    cases h : Nat.beq w.r 0 with
    | true => exact Or.inr ⟨w, by simp, Nat.eq_of_beq_eq_true h, by rw [e, h]; rfl⟩
    | false =>
      rw [e, h, cond_false]
      rcases ih with h | ⟨w', h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨w', by simp [h1], h2, h3⟩
lemma mid1_false {lo fm fh : ℕ} {h : W → W → Bool → Bool → Bool → Bool → Bool → Nat → Nat → Nat → Bool} {a c : W} {oa oc ka kc kb : Bool} {s x y : ℕ}
    (hf : fbit fm fh s = false) (hlo : lo < s) (hh : mid1 lo fm fh h a c oa oc ka kc kb s x y = false) : h a c oa oc ka kc kb s x y = false := by
  have e : forb fm fh s = fbit fm fh s := rfl
  have e2 : Nat.ble s lo = false := by
    cases h : Nat.ble s lo with
    | false => rfl
    | true => exact absurd (Nat.le_of_ble_eq_true h) (by omega)
  simp only [mid1, e, hf, e2] at hh
  exact hh
section sound
variable {P : List ℕ} {l m g np T : ℕ} (X : Ctx P l m g np T)
include X
lemma one_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {fm fh fu : ℕ} {Fs : Set ℕ} {f : ℕ → ℕ → ℕ → List W → Bool}
    (hfb : ∀ d x y, x ≠ y → R x ≠ 0 → R y ≠ 0 → fbit fm fh (op d x y) = true → op d x y ∈ Fs)
    (hF : P1 R P l m T Fs f) {k t z : ℕ} {v : List W} {S : Finset ℕ} {κ : ℕ → Bool} {κ2 : ℕ → ℕ → Bool} (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s) (hlen : 2 ≤ v.length)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : MW R m T k' S) (hFb : MF R m T k' Fs S) (hO : Ord R m T k' t S) {lo : ℕ} (hlo : lo = 0 ∨ ∃ w ∈ v, w.r = 0 ∧ w.s = lo) (hKP : KP Z0 m T k' t S v κ κ2)
    (h2 : mv (look l m g np fu) l m g np k t z v κ κ2 = false)
    (h1 : ∀ x y, x ∈ S → y ∈ S → x ≠ y → R x ≠ 0 → R y ≠ 0 → ∃ go : (L_meta_136266.X → L_meta_136266.X → Bool) → List L_meta_136266.X → Bool,
      node1 (f (k - 1) t) (pos' t) l m g np fm fh lo (k - t) v.length z v κ κ2 go = false ∧
      ∀ h xs, go h xs = false → ∀ a c : L_meta_136266.X, a ∈ xs → c ∈ xs → a.w.r ≠ 0 → c.w.r ≠ 0 → a.s = x → c.s = y → h a c = false ∨ h c a = false) : False := by
  refine phase_step hR2 (P := P) (l := l) (f := f (k - 1) t) (fm := fm) (fh := fh) (Fs := Fs) hs.rep hcod hk hl hmW hFb hfb hO ?_ ?_ ?_
  · intro hm
    exact mv_sound X hR (look_sound X hR fu) hs (fun w hw => Or.inr (hcod w hw)) hlen h2 k' hk hm hKP.toR
  · intro d a c S1 k0 ha hc hne har hcr e hb hl1 hnf hlt
    subst e
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hm := hmW.min hl
    obtain ⟨go, hg1, hg2⟩ := h1 a.s c.s (hs.rep.mem.2 ⟨a, ha, rfl⟩) (hs.rep.mem.2 ⟨c, hc, rfl⟩) hne (by rw [← hcod a ha]; exact har) (by rw [← hcod c hc]; exact hcr)
    have hsz := (hb.min hl1 hm.2).size
    refine nodeH_bi X hs hm (by omega) rfl rfl (by omega) hb hl1 hKP ?_ ?_ hg1
    · intro a' c' oa oc ka kc kb x1 y1 e hh
      rw [e] at hh ⊢
      refine mid1_false hnf ?_ hh
      rcases hlo with rfl | ⟨w, hw, hw0, rfl⟩
      · rcases Nat.eq_zero_or_pos (op d a.s c.s) with h0 | h0
        · exfalso
          refine hmW k0 (by omega) (hl1.sol.mono le_rfl fun x hx => ?_)
          have hx' := hb.sub.2.2 hx
          simp only [Finset.mem_insert] at hx'
          rcases hx' with rfl | hx'
          · rw [h0]; exact Or.inr (by simp)
          · exact Or.inl (Or.inr hx')
        · exact h0
      · exact hlt w.s (hs.rep.mem.2 ⟨w, hw, rfl⟩) (by rw [← hcod w hw]; exact hw0)
    · intro h xs hgo hxs a' c' ha' hc' hav hcv ea ec eax ecy
      refine hg2 h xs hgo a' c' ha' hc' ?_ ?_ eax ecy
      · have : a'.w = a := hs.rep.inj hav ha (by rw [← ea, eax])
        rw [this]; exact har
      · have : c'.w = c := hs.rep.inj hcv hc (by rw [← ec, ecy])
        rw [this]; exact hcr
  · intro z' r S1 hf hst hcod' k0 hk0 hl1 hmW1 hFb1 hO1
    exact hF _ _ _ _ _ hf hst hcod' k0 hk0 hl1 hmW1 hFb1 hO1
theorem look1_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {fm fh K : ℕ} {Fs : Set ℕ}
    (hfb : ∀ d x y, x ≠ y → R x ≠ 0 → R y ≠ 0 → fbit fm fh (op d x y) = true → op d x y ∈ Fs) : ∀ fuel : ℕ, P1 R P l m T Fs (look1 l m g np fm fh K fuel) := by
  intro fuel
  induction fuel with
  | zero => intro k t z v S h; simp [look1] at h
  | succ fuel ih =>
    intro k t z v S h hs hcod k' hk hl hmW hFb hO
    change (Bool.rec (motive := fun _ => Bool) (tsn (pos t) l (k + 1 - t) v (fun κ κ2 => Bool.rec (motive := fun _ => Bool) (mv (look l m g np k) l m g np k t z v κ κ2) true
        (st (k - 1) fun k1 => st (lof v) fun lo => node1 (look1 l m g np fm fh K fuel k1 t) (pos t) l m g np fm fh lo (k - t) (len v) z v κ κ2 pairsS))) true (Nat.ble (len v) 1) : Bool) = false at h
    rw [bR, pos_eq, len_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      have hlen : 2 ≤ v.length := by
        by_contra hc
        rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
      have hmin := hmW.min hl
      obtain ⟨κ, κ2, hFy, hKP⟩ := tsn_sound X hs hmin hk
      have hy := (hFy _).symm.trans h
      beta_reduce at hy
      obtain ⟨hy1, hy2⟩ := or_f hy
      rw [st_eq, st_eq] at hy1
      refine one_sound X hR hR2 hfb ih hs hcod hlen hk hl hmW hFb hO (lof_spec v) hKP hy2 fun x y hx hy hne hxr hyr => ⟨pairsS, hy1, fun h xs hp a c ha hc har hcr ea ec => ?_⟩
      exact pairs_any hp (fs_mem ha har) (fs_mem hc hcr) (fun e => hne (by rw [← ea, ← ec, e]))
theorem topC_sound (hR : RR R) (hR2 : ∀ d a b, (R a = 0 ∨ R b = 0) → Al R d a b) {fm fh K k t z : ℕ} {v : List W} {S : Finset ℕ} {M : List (ℕ × ℕ)} {Fs : Set ℕ}
    (hM : mFull M = true) (h : ∀ p ∈ M, topC l m g np fm fh K p.1 p.2 k t z v = false) (hs : StOk P T l k z v S) (hcod : ∀ w ∈ v, w.r = R w.s)
    {k' : ℕ} (hk : k' ≤ k) (hl : Live Z0 m T k' t S) (hmW : MW R m T k' S)
    (hfb : ∀ d x y, x ≠ y → R x ≠ 0 → R y ≠ 0 → fbit fm fh (op d x y) = true → op d x y ∈ Fs) (hFb : MF R m T k' Fs S) (hO : Ord R m T k' t S) : False := by
  simp only [mFull, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hM
  obtain ⟨hM1, p0, hp0, hp1⟩ := hM
  have hmin := hmW.min hl
  obtain ⟨κ, κ2, hFy, hKP⟩ := tsn_sound X hs hmin hk
  have un : ∀ p ∈ M, 2 ≤ v.length ∧ (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g np k) l m g np k t z v κ κ2) (Nat.beq p.2 1)) true
      (st (k - 1) fun k1 => node1 (look1 l m g np fm fh K K k1 t) (pos' t) l m g np fm fh 0 (k - t) v.length z v κ κ2 (fun h xs => pairsC p.1 h (fs xs))) : Bool) = false := by
    intro p hp
    have h := h p hp
    change (Bool.rec (motive := fun _ => Bool) (tsn (pos t) l (k + 1 - t) v (fun κ κ2 =>
      Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false (mv (look l m g np k) l m g np k t z v κ κ2) (Nat.beq p.2 1)) true
      (st (k - 1) fun k1 => node1 (look1 l m g np fm fh K K k1 t) (pos t) l m g np fm fh 0 (k - t) (len v) z v κ κ2 (fun h xs => pairsC p.1 h (fs xs))))) true (Nat.ble (len v) 1) : Bool) = false at h
    rw [bR, pos_eq, len_eq] at h
    cases h0 : Nat.ble v.length 1 with
    | true => rw [h0] at h; simp at h
    | false =>
      rw [h0, cond_false] at h
      refine ⟨?_, (hFy _).symm.trans h⟩
      by_contra hc
      rw [Nat.ble_eq_true_of_le (by omega)] at h0; simp at h0
  refine one_sound X hR hR2 hfb (look1_sound X hR hR2 (K := K) hfb K) hs hcod (un p0 hp0).1 hk hl hmW hFb hO (Or.inl rfl) hKP (fu := k) ?_ ?_
  · have := (or_f (un p0 hp0).2).2
    rw [bR, hp1, cond_true] at this; exact this
  · intro x y hx hy hne hxr hyr
    obtain ⟨p, hpM, hpb⟩ := hM1 ((x + y) % MM) (Nat.mod_lt _ (by decide))
    rw [← hb_mod] at hpb
    have h3 := (or_f (un p hpM).2).1
    rw [st_eq] at h3
    refine ⟨_, h3, fun h xs hp a c ha hc har hcr ea ec => ?_⟩
    exact pairsC_any hp (fs_mem ha har) (fs_mem hc hcr) (fun e => hne (by rw [← ea, ← ec, e])) (by rw [ea, ec]; exact hpb)
end sound
theorem topC_ok : TopOk topC := by
  intro P l m g np T X R hR hR2 fm fh K k t z v S M Fs hM h hs hcod k' hk hl hmW hfb hFb hraw
  exact topC_sound X hR hR2 hM h hs hcod hk hl hmW hfb hFb (fun _ _ _ _ _ _ _ _ _ _ w hw h0 => absurd h0 (hraw w hw))
lemma pick_sub {T : List (ℕ × ℕ)} {cs : List ℕ} : ∀ x ∈ pick T cs, x ∈ T := by
  intro x hx
  simp only [pick, List.mem_filterMap] at hx
  obtain ⟨c, _, h⟩ := hx
  exact List.mem_of_find?_eq_some h
section
variable {top : TopT} (htop : TopOk top)
include htop
lemma okR_imp {E : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {x : ℕ × ℕ} (hE : E = [] ∨ ∃ e, E = [e] ∧ e.2.1 < 10 ∧ e.2.2 < 10 ∧ Imp [] x.1 x.2)
    (h : okR top E Q x = true) (hI : ∀ y ∈ Q, Imp E y.1 y.2) : Imp E x.1 x.2 := by
  simp only [okR, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
  have hx15 := Nat.le_of_ble_eq_true h.1.2
  refine imp_FK htop (F := []) (fb := (1, 0)) (K := x.2 - 1) (by omega) (by omega) (fun _ _ => by omega) hE h.1.1 hI (Or.inl rfl) (by simp) (h.2.imp (fun ⟨y, hy, hy2⟩ => ⟨y, hy, Nat.le_of_ble_eq_true hy2⟩) fun h t ht =>
    ⟨[(FF, 1)], ffull, fun p hp => ?_⟩)
  simp only [List.mem_singleton] at hp; subst hp
  exact chkT_chk h t (List.mem_range.2 ht)
lemma okAll {T U : List (ℕ × ℕ)} (h : U.all (fun x => okR top [] (pr T x.1) x) = true) (hT : ∀ x ∈ T, Imp [] x.1 x.2) : ∀ x ∈ U, Imp [] x.1 x.2 := fun x hx =>
  okR_imp htop (Or.inl rfl) (List.all_eq_true.1 h x hx) (fun y hy => hT y (List.mem_of_mem_filter hy))
lemma ownAll {e : Bool × ℕ × ℕ} (he : e.2.1 < 10 ∧ e.2.2 < 10) {raw : List (ℕ × ℕ)} (hr : ∀ x ∈ raw, Imp [] x.1 x.2) {own cs : List ℕ}
    (ho : ∀ x ∈ raw, x.1 ∈ own → Imp [e] x.1 x.2)
    (h : (raw.filter (inC cs)).all (fun x => okR top [e] (pr (tabE e own raw) x.1) x) = true) : ∀ x ∈ raw, x.1 ∈ cs ++ own → Imp [e] x.1 x.2 := by
  intro x hx hc
  rcases List.mem_append.1 hc with hc | hc
  · have hx' : x ∈ raw.filter (inC cs) := by
      rw [List.mem_filter]
      exact ⟨hx, by simp only [inC, List.any_eq_true]; exact ⟨x.1, hc, Nat.beq_refl _⟩⟩
    exact okR_imp htop (Or.inr ⟨e, rfl, he.1, he.2, hr x hx⟩) (List.all_eq_true.1 h x hx') (fun y hy => tabE_ok hr ho y (List.mem_of_mem_filter hy))
  · exact ho x hx hc
lemma okAllP {T : List (ℕ × ℕ)} {rs : List ((ℕ × ℕ) × List ℕ)} (h : rs.all (okU top T) = true) (hT : ∀ x ∈ T, Imp [] x.1 x.2) : ∀ x ∈ rs.map Prod.fst, Imp [] x.1 x.2 := by
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  exact okR_imp htop (Or.inl rfl) (List.all_eq_true.1 h r hr) (fun y hy => hT y (pick_sub y hy))
lemma ownAllP {e : Bool × ℕ × ℕ} (he : e.2.1 < 10 ∧ e.2.2 < 10) {raw : List (ℕ × ℕ)} (hr : ∀ x ∈ raw, Imp [] x.1 x.2) {own : List ℕ}
    (ho : ∀ x ∈ raw, x.1 ∈ own → Imp [e] x.1 x.2) {rs : List ((ℕ × ℕ) × List ℕ)} (h : rs.all (okO top e own raw) = true) :
    ∀ x ∈ raw, x.1 ∈ rs.map (fun r => r.1.1) ++ own → Imp [e] x.1 x.2 := by
  intro x hx hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨r, hr', e1⟩ := List.mem_map.1 hc
    have h := List.all_eq_true.1 h r hr'
    simp only [okO, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    have e2 : x.2 = r.1.2 := by
      rcases h.1 x hx with h | h
      · rw [e1, Nat.beq_refl] at h; simp at h
      · exact Nat.eq_of_beq_eq_true h
    have e3 : x = r.1 := Prod.ext e1.symm e2
    subst e3
    exact okR_imp htop (Or.inr ⟨e, rfl, he.1, he.2, hr _ hx⟩) h.2 (tabE_ok (fun y hy => hr y (pick_sub y hy)) (fun y hy => ho y (pick_sub y hy)))
  · exact ho x hx hc
lemma cov_t {E : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {fb : ℕ × ℕ} {K : ℕ} {Ms : List (ℕ × List (ℕ × ℕ))} {tt : List (List ℕ)}
    (hMs : ∀ x ∈ Ms, mFull x.2 = true ∧ ∀ p ∈ x.2, chkG top E Q fb 0 K x.1 p.1 p.2 = false) (hts : ∀ ts ∈ tt, chkT top E Q fb 0 K ts FF 1 = false)
    (hcov : (List.range (K + 1)).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)) || Ms.any (fun x => Nat.beq t x.1)) = true) :
    ∀ t < K + 1, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkG top E Q fb 0 K t p.1 p.2 = false := by
  clear htop
  intro t ht
  have h := List.all_eq_true.1 hcov t (List.mem_range.2 ht)
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨ts, hs, s, hs', h⟩ | ⟨x, hx, h⟩
  · obtain rfl := Nat.eq_of_beq_eq_true h
    exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chkT_chk (hts ts hs) t hs'⟩
  · obtain rfl := Nat.eq_of_beq_eq_true h
    exact ⟨x.2, hMs x hx⟩
lemma rootT {e : Bool × ℕ × ℕ} {F : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {fb : ℕ × ℕ} {L K : ℕ} (hLK : L ≤ K + 1) (hK : K ≤ 20) (hK2 : ∀ e ∈ Q, K ≤ e.2 + 15) (he : e.2.1 < 10 ∧ e.2.2 < 10) (h0 : Imp [] 0 L)
    (hI : ∀ y ∈ Q, Imp [e] y.1 y.2) (hp : pOk 0 Q = true) (hfb : fbOk [e] F fb = true) (hF : ∀ f ∈ F, Imp [f] 0 L)
    {Ms : List (ℕ × List (ℕ × ℕ))} {tt : List (List ℕ)} (hMs : ∀ x ∈ Ms, mFull x.2 = true ∧ ∀ p ∈ x.2, chkG top [e] Q fb 0 K x.1 p.1 p.2 = false)
    (hts : ∀ ts ∈ tt, chkT top [e] Q fb 0 K ts FF 1 = false)
    (hcov : (List.range (K + 1)).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)) || Ms.any (fun x => Nat.beq t x.1)) = true) : Imp [e] 0 L := by
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · intro q hq; exact absurd hq (Nat.not_lt_zero _)
  · have hc := cov_t htop hMs hts hcov
    refine imp_FK htop hLK hK hK2 (Or.inr ⟨e, rfl, he.1, he.2, h0⟩) hp hI (Or.inr ⟨rfl, hfb⟩) (fun f hf => ?_) (Or.inr fun t ht => hc t (by omega))
    have e1 : L - 1 + [e].length = L := by simp only [List.length_cons, List.length_nil]; omega
    rw [e1]; exact hF f hf
lemma rootL {F : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {fb : ℕ × ℕ} {L K : ℕ} (hLK : L ≤ K) (hK : K ≤ 20) (hK2 : ∀ e ∈ Q, K ≤ e.2 + 15)
    (hI : ∀ y ∈ Q, Imp [] y.1 y.2) (hp : pOk 0 Q = true) (hfb : fbOk [] F fb = true) (hF : ∀ f ∈ F, Imp [f] 0 L)
    {Ms : List (ℕ × List (ℕ × ℕ))} {tt : List (List ℕ)} (hMs : ∀ x ∈ Ms, mFull x.2 = true ∧ ∀ p ∈ x.2, chkG top [] Q fb 0 K x.1 p.1 p.2 = false)
    (hts : ∀ ts ∈ tt, chkT top [] Q fb 0 K ts FF 1 = false)
    (hcov : (List.range (K + 1)).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)) || Ms.any (fun x => Nat.beq t x.1)) = true) : Imp [] 0 (L + 1) := by
  have hc := cov_t htop hMs hts hcov
  exact imp_FK htop (by omega) hK hK2 (Or.inl rfl) hp hI (Or.inr ⟨rfl, hfb⟩) (fun f hf => hF f hf) (Or.inr fun t ht => hc t (by omega))
end
lemma apI {E : List (Bool × ℕ × ℕ)} {A B : List (ℕ × ℕ)} (ha : ∀ x ∈ A, Imp E x.1 x.2) (hb : ∀ x ∈ B, Imp E x.1 x.2) : ∀ x ∈ A ++ B, Imp E x.1 x.2 := fun x hx =>
  (List.mem_append.1 hx).elim (ha x) (hb x)
lemma own0 {e : Bool × ℕ × ℕ} {raw : List (ℕ × ℕ)} : ∀ x ∈ raw, x.1 ∈ ([] : List ℕ) → Imp [e] x.1 x.2 := fun _ _ h => by simp at h
lemma rootQ {e : Bool × ℕ × ℕ} {own : List ℕ} {raw : List (ℕ × ℕ)} {cs : List ℕ} (hr : ∀ x ∈ raw, Imp [] x.1 x.2) (ho : ∀ x ∈ raw, x.1 ∈ own → Imp [e] x.1 x.2) :
    ∀ y ∈ tabE e own (pick raw cs), Imp [e] y.1 y.2 := tabE_ok (fun y hy => hr y (pick_sub y hy)) (fun y hy => ho y (pick_sub y hy))
lemma pickI {E : List (Bool × ℕ × ℕ)} {T : List (ℕ × ℕ)} {cs : List ℕ} (h : ∀ x ∈ T, Imp E x.1 x.2) : ∀ x ∈ pick T cs, Imp E x.1 x.2 := fun x hx => h x (pick_sub x hx)
lemma ownOne {e : Bool × ℕ × ℕ} {raw : List (ℕ × ℕ)} {own : List ℕ} {c L : ℕ} (h : Imp [e] c L) (hu : raw.all (fun x => !Nat.beq x.1 c || Nat.beq x.2 L) = true)
    (ho : ∀ x ∈ raw, x.1 ∈ own → Imp [e] x.1 x.2) : ∀ x ∈ raw, x.1 ∈ c :: own → Imp [e] x.1 x.2 := by
  intro x hx hc
  rcases List.mem_cons.1 hc with hc | hc
  · have hu := List.all_eq_true.1 hu x hx
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hu
    rcases hu with hu | hu
    · rw [hc, Nat.beq_refl] at hu; simp at hu
    · rw [hc, Nat.eq_of_beq_eq_true hu]; exact h
  · exact ho x hx hc
lemma subI {E : List (Bool × ℕ × ℕ)} {A : List (ℕ × ℕ)} {p : ℕ × ℕ → Bool} (ha : ∀ x ∈ A, Imp E x.1 x.2) : ∀ x ∈ A.filter p, Imp E x.1 x.2 := fun x hx =>
  ha x (List.mem_of_mem_filter hx)
lemma rho_cons (a : ℕ) (p : List ℕ) (w : ℕ) : rho (a :: p) w = 2 * rho p w + (w.testBit a).toNat := rfl
lemma rho_bit (p : List ℕ) (w i : ℕ) : (rho p w).testBit i = (decide (i < p.length) && w.testBit (p.getD i 0)) := by
  induction p generalizing i with
  | nil => simp [rho]
  | cons a p ih =>
    rw [rho_cons]
    have hb : (w.testBit a).toNat ≤ 1 := by cases w.testBit a <;> simp
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 * rho p w + (w.testBit a).toNat) % 2 = (w.testBit a).toNat := by omega
      rw [this]
      cases hh : w.testBit a <;> simp [hh]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * rho p w + (w.testBit a).toNat) / 2 = rho p w := by omega
      rw [this, ih]
      simp
lemma rho_zero (p : List ℕ) : rho p 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [rho_bit]; simp
lemma rho_or (p : List ℕ) (a b : ℕ) : rho p (a ||| b) = rho p a ||| rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, rho_bit, rho_bit, rho_bit, Nat.testBit_or]
  cases decide (i < p.length) <;> simp
lemma rho_and (p : List ℕ) (a b : ℕ) : rho p (a &&& b) = rho p a &&& rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, rho_bit, rho_bit, rho_bit, Nat.testBit_and]
  cases decide (i < p.length) <;> simp
lemma rho_xor (p : List ℕ) (a b : ℕ) : rho p (a ^^^ b) = rho p a ^^^ rho p b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, rho_bit, rho_bit, rho_bit, Nat.testBit_xor]
  cases decide (i < p.length) <;> simp
lemma rho_op (p : List ℕ) (d : Bool) (a b : ℕ) : rho p (op d a b) = op d (rho p a) (rho p b) := by
  cases d <;> simp [op, rho_or, rho_and]
lemma rho2_eq (p : List ℕ) (w : ℕ) : rho2 p w = rho p w := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change 2 * rho2 p w + ((w >>> a) &&& 1) = 2 * rho p w + (w.testBit a).toNat
    rw [ih, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
lemma rawP_l9 : rawP.length = 10 := rfl
lemma mem_rawP {w : ℕ} (hw : w ∈ rawP) : ∃ v < 10, w = rawP.getD v 0 := by
  obtain ⟨v, hv, h⟩ := List.getElem_of_mem hw
  refine ⟨v, by simpa [rawP_l9] using hv, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv]
  simpa using h.symm
theorem sol_rho2 {p : List ℕ} {m T q : ℕ} {S : Set ℕ} (h : Sol Z0 m T q S) : Sol Z0 (rho p m) (rho p T) q (rho p '' S) := by
  induction h with
  | done h => exact .done (Set.mem_image_of_mem _ h)
  | un h _ ih =>
    rw [Set.image_insert_eq, rho_xor] at ih
    exact .un (Set.mem_image_of_mem _ h) ih
  | bi h1 h2 ha _ ih =>
    rw [Set.image_insert_eq, rho_op] at ih
    exact .bi (Set.mem_image_of_mem _ h1) (Set.mem_image_of_mem _ h2) (al0 _ _ _) ih
theorem imp_symZ {p : List ℕ} {g : ℕ → ℕ} {E E' : List (Bool × ℕ × ℕ)} {Z Z' L : ℕ} (hs : symOk p Z Z' = true)
    (hr : ∀ v < 10, rho p (rawP.getD v 0) = rawP.getD (g v) 0)
    (hE : ∀ e ∈ E, e.2.1 < 10 ∧ e.2.2 < 10 ∧ ∃ e' ∈ E', tw e' = tw (gimg g e)) (h : Imp E' Z' L) : Imp E Z L := by
  simp only [symOk, Bool.and_eq_true] at hs
  have hm : rho p (mz Z) = mz Z' := (rho2_eq _ _).symm.trans (Nat.eq_of_beq_eq_true hs.1)
  have hT : rho p (tz Z) = tz Z' := (rho2_eq _ _).symm.trans (Nat.eq_of_beq_eq_true hs.2)
  intro q hq hsol
  have h2 := sol_rho2 (p := p) hsol
  rw [hm, hT] at h2
  refine h q hq (h2.mono le_rfl ?_)
  rintro x ⟨y, hy, rfl⟩
  rcases hy with ⟨w, hw, rfl⟩ | hy
  · rw [rho_and, hm]
    simp only [rawL, List.mem_append, List.mem_map] at hw
    rcases hw with hw | ⟨e, he, rfl⟩
    · obtain ⟨v, hv8, rfl⟩ := mem_rawP hw
      rw [hr v hv8]
      exact raw_avail E' (g v) Z'
    · obtain ⟨h1, h2, e', he', htw⟩ := hE e he
      have : rho p (tw e) = tw e' := by
        rw [htw]
        simp only [tw, gimg]
        rw [rho_op, hr _ h1, hr _ h2]
      rw [this]
      exact Or.inl ⟨tw e', by simp only [rawL, List.mem_append, List.mem_map]; exact Or.inr ⟨e', he', rfl⟩, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with h0 | h0
    · rw [h0, rho_zero]; exact Or.inr (Set.mem_insert _ _)
    · rw [h0, hm]; exact Or.inr (Set.mem_insert_of_mem _ rfl)
lemma symE0 {g : ℕ → ℕ} {E' : List (Bool × ℕ × ℕ)} : ∀ e ∈ ([] : List (Bool × ℕ × ℕ)), e.2.1 < 10 ∧ e.2.2 < 10 ∧ ∃ e' ∈ E', tw e' = tw (gimg g e) := fun e he => by simp at he
lemma symE1 {g : ℕ → ℕ} {e e' : Bool × ℕ × ℕ} (h8 : e.2.1 < 10 ∧ e.2.2 < 10) (h : Nat.beq (tw e') (tw (gimg g e)) = true) :
    ∀ x ∈ [e], x.2.1 < 10 ∧ x.2.2 < 10 ∧ ∃ x' ∈ [e'], tw x' = tw (gimg g x) := fun x hx => by
  simp only [List.mem_singleton] at hx; subst hx
  exact ⟨h8.1, h8.2, e', by simp, Nat.eq_of_beq_eq_true h⟩
lemma imp_run {T : List (ℕ × ℕ)} {Z L : ℕ} (tt : List (List ℕ)) (hT : ∀ e ∈ T, Imp [] e.1 e.2)
    (hp : (pOk Z (pr T Z) && Nat.ble L 16 && (List.range L).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)))) = true)
    (h : ∀ ts ∈ tt, chkT topC [] (pr T Z) (1, 0) Z (L - 1) ts FF 1 = false) : Imp [] Z L := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true] at hp
  have h16 := Nat.le_of_ble_eq_true hp.1.2
  refine imp_FK topC_ok (F := []) (fb := (1, 0)) (K := L - 1) (by omega) (by omega) (fun _ _ => by omega) (Or.inl rfl) hp.1.1 (fun e he => hT e (List.mem_of_mem_filter he)) (Or.inl rfl) (by simp) (Or.inr fun t ht => ?_)
  obtain ⟨ts, hts, s, hs, e⟩ := hp.2 t ht
  obtain rfl := Nat.eq_of_beq_eq_true e
  exact ⟨[(FF, 1)], ffull, fun p hq => by simp only [List.mem_singleton] at hq; subst hq; exact chkT_chk (h ts hts) t hs⟩
lemma ctn {T : List (ℕ × ℕ)} {Z K : ℕ} : ∀ ts ∈ ([] : List (List ℕ)), chkT topC [] (pr T Z) (1, 0) Z K ts FF 1 = false := by simp
lemma ctc {T : List (ℕ × ℕ)} {Z K : ℕ} {a : List ℕ} {tt : List (List ℕ)} (h : chkT topC [] (pr T Z) (1, 0) Z K a FF 1 = false)
    (hh : ∀ ts ∈ tt, chkT topC [] (pr T Z) (1, 0) Z K ts FF 1 = false) : ∀ ts ∈ a :: tt, chkT topC [] (pr T Z) (1, 0) Z K ts FF 1 = false := by
  intro ts hts
  rcases List.mem_cons.1 hts with rfl | hts
  · exact h
  · exact hh ts hts
lemma ty_imp {gs : List Gt} {raw : List (ℕ × ℕ)} {K i : ℕ} {e : Gt} {own cs : List ℕ} {fb : ℕ × ℕ} {tt : List (List ℕ)}
    (hr : ∀ x ∈ raw, Imp [] x.1 x.2) (ho : ∀ x ∈ raw, x.1 ∈ own → Imp [e] x.1 x.2) (h1 : okTy gs raw K i e own cs fb tt = true)
    (h2 : tt.all (okTs raw K e own cs fb) = true) {L : ℕ} (hL : L ≤ K + 1) (h0 : Imp [] 0 L) (hF : ∀ f ∈ gs.take i, Imp [f] 0 L) : Imp [e] 0 L := by
  simp only [okTy, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := h1
  refine rootT topC_ok (Ms := []) (tt := tt) (K := K) hL (Nat.le_of_ble_eq_true a3.1) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 a3.2 x hx)) ⟨Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2⟩ h0 (rootQ hr ho) a4 a5 hF (by simp) (fun ts hts => ?_) ?_
  · have := List.all_eq_true.1 h2 ts hts
    simpa only [okTs, Bool.not_eq_true'] using this
  · rw [List.all_eq_true] at a6 ⊢
    intro t ht
    simp only [a6 t ht, Bool.true_or]
lemma chainT {gs : List Gt} {L : ℕ} (H : ∀ i (hi : i < gs.length), (∀ f ∈ gs.take i, Imp [f] 0 L) → Imp [gs[i]] 0 L) : ∀ f ∈ gs, Imp [f] 0 L := by
  have P : ∀ n, ∀ i (hi : i < gs.length), i < n → Imp [gs[i]] 0 L := by
    intro n
    induction n with
    | zero => intro i _ h; omega
    | succ n ih =>
      intro i hi _
      refine H i hi fun f hf => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hf
      exact ih j (by omega) (by omega)
  intro f hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hf
  exact P (i + 1) i hi (by omega)
theorem iroot_min {N : ℕ} (H : ∀ L ≤ N, Imp [] 0 L → Imp [] 0 (L + 1)) : Imp [] 0 (N + 1) := by
  intro q hq hs
  classical
  have hex : ∃ q, Sol Z0 (mz 0) (tz 0) q (C (mz 0) (WZ [] 0)) := ⟨q, hs⟩
  have h1 : Nat.find hex ≤ q := Nat.find_min' hex hs
  exact H (Nat.find hex) (by omega) (fun q' hq' hs' => Nat.find_min hex hq' hs') _ (Nat.lt_succ_self _) (Nat.find_spec hex)
lemma last_imp {gs : List Gt} {raw : List (ℕ × ℕ)} {K : ℕ} {cs : List ℕ} {fb : ℕ × ℕ} {tt : List (List ℕ)} (hr : ∀ x ∈ raw, Imp [] x.1 x.2)
    (h1 : ((Nat.ble K 20 && (pick raw cs).all (fun x => Nat.ble K (x.2 + 15))) && pOk 0 (pick raw cs) && fbOk [] gs fb && (List.range (K + 1)).all (fun t => tt.any (fun ts => ts.any (Nat.beq t)))) = true)
    (h2 : tt.all (okLs (pick raw cs) K fb) = true) {L : ℕ} (hL : L ≤ K) (hF : ∀ f ∈ gs, Imp [f] 0 L) : Imp [] 0 (L + 1) := by
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨⟨a3, a4⟩, a5⟩, a6⟩ := h1
  refine rootL topC_ok (Ms := []) (tt := tt) hL (Nat.le_of_ble_eq_true a3.1) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 a3.2 x hx)) (pickI hr) a4 a5 hF (by simp) (fun ts hts => ?_) ?_
  · have := List.all_eq_true.1 h2 ts hts
    simpa only [okLs, Bool.not_eq_true'] using this
  · rw [List.all_eq_true] at a6 ⊢
    intro t ht
    simp only [a6 t ht, Bool.true_or]
lemma one1 {Z L : ℕ} (h : Imp [] Z L) : ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := fun e he => by
  simp only [List.mem_singleton] at he; subst he; exact h
lemma fn0 {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun x hx => by simp at hx
lemma fc0 {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a) (t : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := fun x hx =>
  (List.mem_cons.1 hx).elim (fun e => e ▸ h) (t x)
lemma cv_t {E : List (Bool × ℕ × ℕ)} {Q : List (ℕ × ℕ)} {fb : ℕ × ℕ} {Z K N : ℕ} {Ms : MsT} {tt : List (List ℕ)} (hc : cvT N Ms tt = true)
    (hMs : ∀ x ∈ Ms, ∀ p ∈ x.2, chkG topC E Q fb Z K x.1 p.1 p.2 = false) (hts : ∀ ts ∈ tt, chkT topC E Q fb Z K ts FF 1 = false) :
    ∀ t < N, ∃ M : List (ℕ × ℕ), mFull M = true ∧ ∀ p ∈ M, chkG topC E Q fb Z K t p.1 p.2 = false := by
  intro t ht
  simp only [cvT, Bool.and_eq_true] at hc
  have h := List.all_eq_true.1 hc.2 t (List.mem_range.2 ht)
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨ts, hs, s, hs', h⟩ | ⟨x, hx, h⟩
  · obtain rfl := Nat.eq_of_beq_eq_true h
    exact ⟨[(FF, 1)], ffull, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact chkT_chk (hts ts hs) t hs'⟩
  · obtain rfl := Nat.eq_of_beq_eq_true h
    exact ⟨x.2, List.all_eq_true.1 hc.1 x hx, hMs x hx⟩
lemma rowS {Q : List (ℕ × ℕ)} {Z L : ℕ} {Ms : MsT} {tt : List (List ℕ)} (hI : ∀ y ∈ Q, Imp [] y.1 y.2) (hp : (pOk Z Q && Nat.ble L 16 && cvT L Ms tt) = true)
    (hts : ∀ ts ∈ tt, chkT topC [] Q (1, 0) Z (L - 1) ts FF 1 = false) (hMs : ∀ x ∈ Ms, ∀ p ∈ x.2, chkG topC [] Q (1, 0) Z (L - 1) x.1 p.1 p.2 = false) :
    ∀ e ∈ [(Z, L)], Imp [] e.1 e.2 := by
  simp only [Bool.and_eq_true] at hp
  have h16 := Nat.le_of_ble_eq_true hp.1.2
  exact one1 (imp_FK topC_ok (F := []) (fb := (1, 0)) (K := L - 1) (by omega) (by omega) (fun _ _ => by omega) (Or.inl rfl) hp.1.1 hI (Or.inl rfl) (by simp) (Or.inr (cv_t hp.2 hMs hts)))
lemma tyS {gs : List Gt} {raw : List (ℕ × ℕ)} {K i : ℕ} {e : Gt} {cs : List ℕ} {fb : ℕ × ℕ} {Ms : MsT} {tt : List (List ℕ)} (hr : ∀ x ∈ raw, Imp [] x.1 x.2)
    (h1 : tyC gs (tabE e [] (pick raw cs)) K i e fb Ms tt = true) (hts : ∀ ts ∈ tt, chkT topC [e] (tabE e [] (pick raw cs)) fb 0 K ts FF 1 = false)
    (hMs : ∀ x ∈ Ms, ∀ p ∈ x.2, chkG topC [e] (tabE e [] (pick raw cs)) fb 0 K x.1 p.1 p.2 = false) {L : ℕ} (hL : L ≤ K + 1) (h0 : Imp [] 0 L) (hF : ∀ f ∈ gs.take i, Imp [f] 0 L) : Imp [e] 0 L := by
  simp only [tyC, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  have hc := cv_t a7 hMs hts
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · intro q hq; exact absurd hq (Nat.not_lt_zero _)
  refine imp_FK topC_ok hL (Nat.le_of_ble_eq_true a3) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 a4 x hx)) (Or.inr ⟨e, rfl, Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, h0⟩) a5 (rootQ hr own0)
    (Or.inr ⟨rfl, a6⟩) (fun f hf => ?_) (Or.inr fun t ht => hc t (by omega))
  have e1 : L - 1 + [e].length = L := by simp only [List.length_cons, List.length_nil]; omega
  rw [e1]; exact hF f hf
lemma trS {gs : List Gt} {raw : List (ℕ × ℕ)} {K : ℕ} {xs : List (ℕ × Gt × ℕ)} (hr : ∀ x ∈ raw, Imp [] x.1 x.2) (h : xs.all (triv1 gs raw K) = true) {L : ℕ} (hL : L ≤ K + 1) (h0 : Imp [] 0 L)
    (i : ℕ) (e : Gt) (c : ℕ) (hx : (i, e, c) ∈ xs) (hF : ∀ f ∈ gs.take i, Imp [f] 0 L) : Imp [e] 0 L := by
  have h1 := List.all_eq_true.1 h _ hx
  simp only [triv1, Bool.and_eq_true, Bool.not_eq_true'] at h1
  exact tyS hr h1.1 (fc0 h1.2 fn0) fn0 hL h0 hF
lemma subT_ok {T Q : List (ℕ × ℕ)} (h : subT T Q = true) (hT : ∀ x ∈ T, Imp [] x.1 x.2) : ∀ x ∈ Q, Imp [] x.1 x.2 := by
  intro y hy
  have h1 := List.all_eq_true.1 h y hy
  simp only [List.any_eq_true, Bool.and_eq_true] at h1
  obtain ⟨x, hx, a, b⟩ := h1
  have := hT x hx
  rwa [Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b] at this
lemma tyQ {gs : List Gt} {Q : List (ℕ × ℕ)} {K i : ℕ} {e : Gt} {fb : ℕ × ℕ} {Ms : MsT} {tt : List (List ℕ)} (hQ : ∀ x ∈ Q, Imp [] x.1 x.2)
    (h1 : tyC gs (tabE e [] Q) K i e fb Ms tt = true) (hts : ∀ ts ∈ tt, chkT topC [e] (tabE e [] Q) fb 0 K ts FF 1 = false)
    (hMs : ∀ x ∈ Ms, ∀ p ∈ x.2, chkG topC [e] (tabE e [] Q) fb 0 K x.1 p.1 p.2 = false) {L : ℕ} (hL : L ≤ K + 1) (h0 : Imp [] 0 L) (hF : ∀ f ∈ gs.take i, Imp [f] 0 L) : Imp [e] 0 L := by
  simp only [tyC, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  have hc := cv_t a7 hMs hts
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · intro q hq; exact absurd hq (Nat.not_lt_zero _)
  refine imp_FK topC_ok hL (Nat.le_of_ble_eq_true a3) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 a4 x hx)) (Or.inr ⟨e, rfl, Nat.le_of_ble_eq_true a1, Nat.le_of_ble_eq_true a2, h0⟩) a5 (tabE_ok hQ own0)
    (Or.inr ⟨rfl, a6⟩) (fun f hf => ?_) (Or.inr fun t ht => hc t (by omega))
  have e1 : L - 1 + [e].length = L := by simp only [List.length_cons, List.length_nil]; omega
  rw [e1]; exact hF f hf
lemma laS {gs : List Gt} {Q : List (ℕ × ℕ)} {K : ℕ} {fb : ℕ × ℕ} {Ms : MsT} {tt : List (List ℕ)} (hQ : ∀ x ∈ Q, Imp [] x.1 x.2) (h1 : laC gs Q K fb Ms tt = true)
    (hts : ∀ ts ∈ tt, chkT topC [] Q fb 0 K ts FF 1 = false) (hMs : ∀ x ∈ Ms, ∀ p ∈ x.2, chkG topC [] Q fb 0 K x.1 p.1 p.2 = false) {L : ℕ} (hL : L ≤ K)
    (hF : ∀ f ∈ gs, Imp [f] 0 L) : Imp [] 0 (L + 1) := by
  simp only [laC, Bool.and_eq_true] at h1
  obtain ⟨⟨⟨⟨a3, a4⟩, a5⟩, a6⟩, a7⟩ := h1
  have hc := cv_t a7 hMs hts
  exact imp_FK topC_ok (by omega) (Nat.le_of_ble_eq_true a3) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 a4 x hx)) (Or.inl rfl) a5 hQ (Or.inr ⟨rfl, a6⟩) (fun f hf => hF f hf) (Or.inr fun t ht => hc t (by omega))
lemma hr_ok_0 : ∀ v < 10, rho perm0 (rawP.getD v 0) = rawP.getD (aut0 v) 0 :=
  fun v hv => (rho2_eq _ _).symm.trans (Nat.eq_of_beq_eq_true (List.all_eq_true.1 hr_0 v (List.mem_range.2 hv)))
lemma hr_ok_1 : ∀ v < 10, rho perm1 (rawP.getD v 0) = rawP.getD (aut1 v) 0 :=
  fun v hv => (rho2_eq _ _).symm.trans (Nat.eq_of_beq_eq_true (List.all_eq_true.1 hr_1 v (List.mem_range.2 hv)))
lemma tw_comm (d : Bool) (a b : ℕ) : tw (d, a, b) = tw (d, b, a) := by
  cases d <;> simp [tw, op, Nat.land_comm, Nat.lor_comm]
lemma symE1_eq {g : ℕ → ℕ} {e e' : Gt} (h1 : e.2.1 < 10) (h2 : e.2.2 < 10) (ht : tw e' = tw (gimg g e)) :
    ∀ x ∈ [e], x.2.1 < 10 ∧ x.2.2 < 10 ∧ ∃ x' ∈ [e'], tw x' = tw (gimg g x) := by
  intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨h1, h2, e', by simp, ht⟩
lemma mem_take_get {α : Type} {l : List α} {i j : ℕ} (hji : j < i) (hjl : j < l.length) : l[j] ∈ l.take i :=
  List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩
lemma ai0 : ∀ e ∈ ac0, Imp [] e.1 e.2 := by simp [ac0]
lemma t6 : ∀ e ∈ T6, Imp [] e.1 e.2 := (apI (okAllP topC_ok zk0 ai0) ai0)
lemma t5 : ∀ e ∈ T5, Imp [] e.1 e.2 := (apI (okAllP topC_ok zk1 t6) t6)
lemma t4 : ∀ e ∈ T4, Imp [] e.1 e.2 := (apI (okAllP topC_ok zk2 t5) (apI (okAllP topC_ok zk3 t5) t5))
lemma t3 : ∀ e ∈ T3, Imp [] e.1 e.2 := (apI (okAllP topC_ok zk4 t4) (apI (okAllP topC_ok zk5 t4) (apI (okAllP topC_ok zk6 t4) (apI (okAllP topC_ok zk7 t4) (apI (okAllP topC_ok zk8 t4) (apI (okAllP topC_ok zk9 t4) t4))))))
lemma t2 : ∀ e ∈ T2, Imp [] e.1 e.2 := (apI (okAllP topC_ok zk10 t3) (apI (okAllP topC_ok zk11 t3) (apI (okAllP topC_ok zk12 t3) (apI (okAllP topC_ok zk13 t3) (apI (okAllP topC_ok zk14 t3) t3)))))
lemma t1s : ∀ e ∈ r1_0.map Prod.fst, Imp [] e.1 e.2 := okAllP topC_ok zk15 t2
lemma rw4 : ∀ e ∈ [(4, 14)], Imp [] e.1 e.2 := one1 (imp_symZ symz_4 hr_ok_1 symE0 (t1s (2, 14) (by decide)))
lemma rw4096 : ∀ e ∈ [(4096, 12)], Imp [] e.1 e.2 := one1 (imp_symZ symz_4096 hr_ok_1 symE0 (t1s (2048, 12) (by decide)))
lemma rw16 : ∀ e ∈ [(16, 14)], Imp [] e.1 e.2 := one1 (imp_symZ symz_16 hr_ok_1 symE0 (t1s (8, 14) (by decide)))
lemma rw16384 : ∀ e ∈ [(16384, 12)], Imp [] e.1 e.2 := one1 (imp_symZ symz_16384 hr_ok_1 symE0 (t1s (8192, 12) (by decide)))
lemma rw64 : ∀ e ∈ [(64, 14)], Imp [] e.1 e.2 := one1 (imp_symZ symz_64 hr_ok_0 symE0 (t1s (32, 14) (by decide)))
lemma rw65536 : ∀ e ∈ [(65536, 12)], Imp [] e.1 e.2 := one1 (imp_symZ symz_65536 hr_ok_0 symE0 (t1s (32768, 12) (by decide)))
lemma rw256 : ∀ e ∈ [(256, 13)], Imp [] e.1 e.2 := one1 (imp_symZ symz_256 hr_ok_1 symE0 (t1s (128, 13) (by decide)))
lemma rw262144 : ∀ e ∈ [(262144, 9)], Imp [] e.1 e.2 := one1 (imp_symZ symz_262144 hr_ok_1 symE0 (t1s (131072, 9) (by decide)))
lemma t1 : ∀ e ∈ T1, Imp [] e.1 e.2 := (apI t1s (apI rw4 (apI rw4096 (apI rw16 (apI rw16384 (apI rw64 (apI rw65536 (apI rw256 (apI rw262144 t2)))))))))
lemma allT {L : ℕ} (hL : L ≤ 16) (h0 : Imp [] 0 L) : ∀ f ∈ gtypes, Imp [f] 0 L := chainT (fun i hi => by
  have hi : i < 90 := hi
  interval_cases i
  · exact trS t1 zk16 hL h0 0 (false, 0, 1) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 1 (false, 0, 2) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 2 (false, 0, 3) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 3 (false, 0, 4) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 4 (false, 0, 5) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 5 (false, 0, 6) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 6 (false, 0, 7) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 7 (false, 0, 8) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 8 (false, 0, 9) 1 (by simp [v0])
  · exact trS t1 zk16 hL h0 9 (false, 1, 2) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 10 (false, 1, 3) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 11 (false, 1, 4) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 12 (false, 1, 5) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 13 (false, 1, 6) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 14 (false, 1, 7) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 15 (false, 1, 8) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 16 (false, 1, 9) 2 (by simp [v0])
  · exact trS t1 zk16 hL h0 17 (false, 2, 3) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 18 (false, 2, 4) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 19 (false, 2, 5) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 20 (false, 2, 6) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 21 (false, 2, 7) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 22 (false, 2, 8) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 23 (false, 2, 9) 4 (by simp [v0])
  · exact trS t1 zk16 hL h0 24 (false, 3, 4) 8 (by simp [v0])
  · exact trS t1 zk16 hL h0 25 (false, 3, 5) 8 (by simp [v0])
  · exact trS t1 zk16 hL h0 26 (false, 3, 6) 8 (by simp [v0])
  · exact trS t1 zk16 hL h0 27 (false, 3, 7) 8 (by simp [v0])
  · exact trS t1 zk16 hL h0 28 (false, 3, 8) 8 (by simp [v0])
  · exact trS t1 zk16 hL h0 29 (false, 3, 9) 8 (by simp [v0])
  · exact trS t1 zk17 hL h0 30 (false, 4, 5) 16 (by simp [v1])
  · exact trS t1 zk17 hL h0 31 (false, 4, 6) 16 (by simp [v1])
  · exact trS t1 zk17 hL h0 32 (false, 4, 7) 16 (by simp [v1])
  · exact trS t1 zk17 hL h0 33 (false, 4, 8) 16 (by simp [v1])
  · exact trS t1 zk17 hL h0 34 (false, 4, 9) 16 (by simp [v1])
  · exact trS t1 zk17 hL h0 35 (false, 5, 6) 32 (by simp [v1])
  · exact trS t1 zk17 hL h0 36 (false, 5, 7) 32 (by simp [v1])
  · exact trS t1 zk17 hL h0 37 (false, 5, 8) 32 (by simp [v1])
  · exact trS t1 zk17 hL h0 38 (false, 5, 9) 32 (by simp [v1])
  · exact trS t1 zk17 hL h0 39 (false, 6, 7) 64 (by simp [v1])
  · exact trS t1 zk17 hL h0 40 (false, 6, 8) 64 (by simp [v1])
  · exact trS t1 zk17 hL h0 41 (false, 6, 9) 64 (by simp [v1])
  · exact tyQ (subT_ok zk18 t1) zk19 (fc0 zk20 fn0) fn0 hL h0
  · intro hF; exact imp_symZ sym0_0 hr_ok_0 (symE1_eq (e := (true, 0, 6)) (e' := (true, 0, 5)) (by decide) (by decide) (rfl)) (hF gtypes[42] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk21 t1) zk22 (fc0 zk23 (fc0 zk24 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_0 hr_ok_0 (symE1_eq (e := (true, 1, 6)) (e' := (true, 1, 5)) (by decide) (by decide) (rfl)) (hF gtypes[44] (mem_take_get (by decide) (by decide)))
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 5)) (e' := (true, 1, 5)) (by decide) (by decide) (rfl)) (hF gtypes[44] (mem_take_get (by decide) (by decide)))
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 6)) (e' := (true, 1, 6)) (by decide) (by decide) (rfl)) (hF gtypes[45] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk25 t1) zk26 (fc0 zk27 (fc0 zk28 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_0 hr_ok_0 (symE1_eq (e := (true, 3, 6)) (e' := (true, 3, 5)) (by decide) (by decide) (rfl)) (hF gtypes[48] (mem_take_get (by decide) (by decide)))
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 4, 5)) (e' := (true, 3, 5)) (by decide) (by decide) (rfl)) (hF gtypes[48] (mem_take_get (by decide) (by decide)))
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 4, 6)) (e' := (true, 3, 6)) (by decide) (by decide) (rfl)) (hF gtypes[49] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk29 t1) zk30 (fc0 zk31 fn0) fn0 hL h0
  · exact tyQ (subT_ok zk32 t1) zk33 (fc0 zk34 fn0) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 0, 2)) (e' := (true, 0, 1)) (by decide) (by decide) (rfl)) (hF gtypes[53] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk35 t1) zk36 (fc0 zk37 fn0) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 0, 4)) (e' := (true, 0, 3)) (by decide) (by decide) (rfl)) (hF gtypes[55] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk38 t1) zk39 (fc0 zk40 (fc0 zk41 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (false, 8, 9)) (e' := (false, 7, 9)) (by decide) (by decide) (rfl)) (hF gtypes[57] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk42 t1) zk43 (fc0 zk44 (fc0 zk45 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 3)) (e' := (true, 1, 4)) (by decide) (by decide) (rfl)) (hF gtypes[59] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk46 t1) zk47 (fc0 zk48 (fc0 zk49 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_0 hr_ok_0 (symE1_eq (e := (true, 6, 7)) (e' := (true, 5, 7)) (by decide) (by decide) (rfl)) (hF gtypes[61] (mem_take_get (by decide) (by decide)))
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 5, 8)) (e' := (true, 5, 7)) (by decide) (by decide) (rfl)) (hF gtypes[61] (mem_take_get (by decide) (by decide)))
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 6, 8)) (e' := (true, 6, 7)) (by decide) (by decide) (rfl)) (hF gtypes[62] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk50 t1) zk51 (fc0 zk52 fn0) fn0 hL h0
  · exact tyQ (subT_ok zk53 t1) zk54 (fc0 zk55 (fc0 zk56 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 0, 8)) (e' := (true, 0, 7)) (by decide) (by decide) (rfl)) (hF gtypes[66] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk57 t1) zk58 (fc0 zk59 (fc0 zk60 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 4, 7)) (e' := (true, 3, 8)) (by decide) (by decide) (rfl)) (hF gtypes[68] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk61 t1) zk62 (fc0 zk63 (fc0 zk64 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 7)) (e' := (true, 1, 8)) (by decide) (by decide) (rfl)) (hF gtypes[70] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk65 t1) zk66 (fc0 zk67 (fc0 zk68 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 4, 9)) (e' := (true, 3, 9)) (by decide) (by decide) (rfl)) (hF gtypes[72] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk69 t1) zk70 (fc0 zk71 (fc0 zk72 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 9)) (e' := (true, 1, 9)) (by decide) (by decide) (rfl)) (hF gtypes[74] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk73 t1) zk74 (fc0 zk75 fn0) fn0 hL h0
  · exact tyQ (subT_ok zk76 t1) zk77 (fc0 zk78 (fc0 zk79 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 8)) (e' := (true, 1, 7)) (by decide) (by decide) (rfl)) (hF gtypes[77] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk80 t1) zk81 (fc0 zk82 fn0) fn0 hL h0
  · exact tyQ (subT_ok zk83 t1) zk84 (fc0 zk85 (fc0 zk86 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 2, 4)) (e' := (true, 1, 3)) (by decide) (by decide) (rfl)) (hF gtypes[80] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk87 t1) zk88 (fc0 zk89 (fc0 zk90 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 4, 8)) (e' := (true, 3, 7)) (by decide) (by decide) (rfl)) (hF gtypes[82] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk91 t1) zk92 (fc0 zk93 (fc0 zk94 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_0 hr_ok_0 (symE1_eq (e := (true, 6, 9)) (e' := (true, 5, 9)) (by decide) (by decide) (rfl)) (hF gtypes[84] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk95 t1) zk96 (fc0 zk97 fn0) fn0 hL h0
  · exact tyQ (subT_ok zk98 t1) zk99 (fc0 zk100 (fc0 zk101 fn0)) fn0 hL h0
  · intro hF; exact imp_symZ sym0_1 hr_ok_1 (symE1_eq (e := (true, 8, 9)) (e' := (true, 7, 9)) (by decide) (by decide) (rfl)) (hF gtypes[87] (mem_take_get (by decide) (by decide)))
  · exact tyQ (subT_ok zk102 t1) zk103 (fc0 zk104 (fc0 zk105 fn0)) fn0 hL h0
)
lemma iroot : Imp [] 0 17 := iroot_min (N := 16) fun L hL h0 => last_imp (tt := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]) t1 qA (by simp only [List.all_cons, List.all_nil, qB0, Bool.and_true]) hL (allT hL h0)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section circuit
variable (m : ℕ)
lemma getD_mem {S : Set ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x ∈ S) (h0 : 0 ∈ S) (i : ℕ) : w.getD i 0 ∈ S := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < w.length
  · rw [List.getElem?_eq_getElem h]; exact hw _ (List.getElem_mem h)
  · rw [List.getElem?_eq_none (by omega)]; exact h0
lemma ex_sol {T : ℕ} (gs : List Gate) : ∀ (w : List ℕ) (S : Set ℕ), (∀ x ∈ w, x ∈ S) → 0 ∈ S → m ∈ S →
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (∃ i, (ex m gs w).getD i 0 = T) → Sol Z0 m T gs.length S := by
  induction gs with
  | nil =>
    rintro w S hw h0 _ _ ⟨i, rfl⟩
    exact .done (getD_mem hw h0 i)
  | cons g gs ih =>
    intro w S hw h0 hm hg hT
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    have rd := fun i => getD_mem hw h0 i
    have stay : gv m w g ∈ S → Sol Z0 m T (g :: gs).length S := fun h =>
      (ih (w ++ [gv m w g]) S (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact h) h0 hm hgs hT).mono (by simp) subset_rfl
    have go : Sol Z0 m T gs.length (insert (gv m w g) S) := ih (w ++ [gv m w g]) _ (fun x hx => by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl) (Or.inr h0) (Or.inr hm) hgs hT
    obtain ⟨hop, hlen⟩ := hg g List.mem_cons_self
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    rcases hop with rfl | rfl | rfl
    · match l with
      | [] => exact stay hm
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := false) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay h0
      | [i] => exact stay (rd i)
      | i :: j :: _ => exact .bi (d := true) (rd i) (rd j) (al0 _ _ _) go
    · match l with
      | [] => exact stay hm
      | i :: _ => exact .un (rd i) go
lemma gv_sub {w : List ℕ} (hw : ∀ x ∈ w, x &&& m = x) (g : Gate) : gv m w g &&& m = gv m w g := by
  have rd : ∀ i, w.getD i 0 &&& m = w.getD i 0 := fun i => getD_mem (S := {x | x &&& m = x}) hw (by simp) i
  unfold gv
  split
  · simp
  · exact rd _
  · rw [Nat.and_assoc, rd]
  · simp
  · exact rd _
  · rw [Nat.and_or_distrib_right, rd, rd]
  · simp
  · rw [and_neg (Nat.and_self m), rd]
  · simp
lemma ex_sub {gs : List Gate} : ∀ {w : List ℕ}, (∀ x ∈ w, x &&& m = x) → ∀ x ∈ ex m gs w, x &&& m = x := by
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih (w := w ++ [gv m w g]) fun x hx => ?_
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · exact gv_sub m hw g
lemma getD_map (w : List ℕ) (b i : ℕ) : (w.map (fun x => x.testBit b)).getD i false = (w.getD i 0).testBit b := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp
lemma gv_bit {b : ℕ} (hb : m.testBit b = true) (w : List ℕ) (g : Gate)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (gv m w g).testBit b = g.op.eval (g.inputs.map fun i => (w.map (fun x => x.testBit b)).getD i false) := by
  have e1 : ∀ l, GateOp.and.eval l = l.all id := fun _ => rfl
  have e2 : ∀ l, GateOp.or.eval l = l.any id := fun _ => rfl
  have e3 : ∀ l, GateOp.not.eval l = !(l.headD false) := fun _ => rfl
  obtain ⟨o, l⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [getD_map]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  rcases hop with rfl | rfl | rfl
  · match l, hlen with
    | [], _ => simp [gv, e1, hb]
    | [i], _ => simp [gv, e1]
    | [i, j], _ => simp [gv, e1]
  · match l, hlen with
    | [], _ => simp [gv, e2]
    | [i], _ => simp [gv, e2]
    | [i, j], _ => simp [gv, e2]
  · match l, hlen with
    | [], _ => simp [gv, e3, hb]
    | [i], _ => simp [gv, e3, hb]
    | [i, j], _ => simp [gv, e3, hb]
lemma ex_bit {b : ℕ} (hb : m.testBit b = true) (gs : List Gate) : ∀ (w : List ℕ),
    (∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) →
    (ex m gs w).map (fun x => x.testBit b) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (w.map (fun x => x.testBit b)) := by
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    rw [List.foldl_cons, ← gv_bit m hb w g (hg g List.mem_cons_self)]
    have := ih (w ++ [gv m w g]) (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    rw [List.map_append] at this
    exact this
end circuit
lemma rawP_len : rawP.length = 10 := rfl
lemma row_list (b : ℕ) : List.ofFn (fun v : Fin 10 => (rawP.getD v.val 0).testBit b) = rawP.map (fun x => x.testBit b) := by
  apply List.ext_getElem
  · simp [rawP_len]
  · intro i h1 h2
    have : i < rawP.length := by simpa using h2
    rw [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; rfl
lemma f_bit (k : ℕ) : EF.testBit k = f (fun v : Fin 10 => (rawP.getD v.val 0).testBit k) := by
  simp only [f, EF, Nat.testBit_or, Nat.testBit_and]
  rfl
theorem bridge (D : PEqualNP.CircuitLowerBounds.Circuit) (hD : PEqualNP.MetaComplexity.FanInTwo D)
    (hf : ∀ y : Fin 10 → Bool, D.eval (List.ofFn y) = f y) :
    Sol Z0 (mz 0) (tz 0) D.size (C (mz 0) (WZ [] 0)) := by
  obtain ⟨gates, out⟩ := D
  let row : ℕ → Fin 10 → Bool := fun k v => (rawP.getD v.val 0).testBit k
  let init : List ℕ := rawP.map (· &&& mz 0)
  have hinit_sub : ∀ x ∈ init, x &&& mz 0 = x := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, _, rfl⟩ := hx
    rw [Nat.and_assoc, Nat.and_self]
  have hinit_mem : ∀ x ∈ init, x ∈ C (mz 0) (WZ [] 0) := by
    intro x hx
    simp only [init, List.mem_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact Or.inl ⟨w, by simp [rawL, hw], rfl⟩
  have hinit_bits : ∀ k, (mz 0).testBit k = true → init.map (fun x => x.testBit k) = List.ofFn (row k) := by
    intro k hk
    simp only [init, List.map_map, Function.comp_def, Nat.testBit_and, hk, Bool.and_true]
    rw [row_list]
  have hout : (ex (mz 0) gates init).getD out 0 = tz 0 := by
    rw [← EF_ok]
    have hsub : ∀ x ∈ ex (mz 0) gates init, x &&& mz 0 = x := ex_sub (mz 0) hinit_sub
    have hsub' := getD_mem (S := {x | x &&& mz 0 = x}) hsub (by simp) out
    apply Nat.eq_of_testBit_eq; intro k
    have e1 := congrArg (fun x => x.testBit k) hsub'
    simp only [Nat.testBit_and] at e1
    rw [← e1, Nat.testBit_and]
    cases hk : (mz 0).testBit k with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      rw [← getD_map, ex_bit (mz 0) hk gates init hD, hinit_bits k hk]
      have h := hf (row k)
      change (gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (List.ofFn (row k))).getD out false = f (row k) at h
      rw [h]
      exact (f_bit k).symm
  exact ex_sol (mz 0) gates init (C (mz 0) (WZ [] 0))
    hinit_mem (Or.inr (Set.mem_insert _ _)) (Or.inr (Set.mem_insert_of_mem _ rfl))
    hD ⟨out, hout⟩
theorem final : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 8) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 17 ≤ t := by
  rintro t ⟨D, hD, hs, hf⟩
  by_contra hlt
  have hlt' : t < 17 := by omega
  exact iroot D.size (by omega) (bridge D hD hf)
end PEqualNP.Outside.L_meta_136266

theorem PEqualNP.Outside.L_meta_136266 : (∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 8) || (x 2 && x 7) || (x 3 && x 4) || (x 3 && x 8) || (x 4 && x 7) || (x 5 && x 6) || (x 5 && x 9) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 17 ≤ t) :=
  PEqualNP.Outside.L_meta_136266.final
