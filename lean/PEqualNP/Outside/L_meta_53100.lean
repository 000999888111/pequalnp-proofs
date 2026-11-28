import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53100
noncomputable section
open PEqualNP.CircuitLowerBounds
abbrev z0:=Nat
abbrev r8:=Fin 256
def z6 : z0:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def e5 (r : r8) (w : z0) : Bool:=w.testBit r.val
def z5 {α : Type} (n : Nat) (k : Nat -> α) : α :=
 Nat.rec (k 0) (fun m _ => k (Nat.add m 1)) n
@[simp] theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b:=rfl
@[simp] theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b:=rfl
@[simp] theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b:=rfl
@[simp] theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b:=rfl
@[simp] theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b:=rfl
@[simp] theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b:=rfl
@[simp] theorem nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b:=rfl
@[simp] theorem nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b:=rfl
@[simp] theorem nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b:=rfl
@[simp] theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b:=rfl
theorem g29 (a b : Nat) : Nat.beq a b = (a == b):=rfl
theorem s3 (j k : Nat) : (Nat.shiftLeft 1 j).testBit k = decide (k = j):=by
 rw [nat_shl_eq,Nat.testBit_shiftLeft]
 by_cases hge : k ≥ j
 · by_cases heq : k = j
   · subst heq; simp
   · have hne : k - j ≠ 0:=by omega
     have h0 : (1 : Nat).testBit (k - j) = false:=by
      cases h : (1 : Nat).testBit (k - j)
      · rfl
      · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h; omega
     simp [hge,heq,h0]
 · have hne : k ≠ j:=by omega
   simp [hge,hne]
theorem g0 {α : Type} (n : Nat) (k : Nat -> α) : z5 n k = k n:=by
 cases n with
 | zero => rfl
 | succ m => rfl
inductive g5 (α : Type) where
 | empty : g5 α
 | leaf : α -> g5 α
 | node : g5 α -> g5 α -> g5 α
def w8 {α β : Type} : List α -> (List α -> β) -> β
 | [],k => k []
 | x :: xs,k => w8 xs (fun xs1 => k (x :: xs1))
theorem k2 {α β : Type} (l : List α) (k : List α -> β) : w8 l k = k l:=by
 induction l generalizing k with
 | nil => rfl
 | cons x xs ih => exact ih _
def g6 {α : Type} (defv : α) : Nat -> g5 α -> Nat -> α
 | _, .empty,_ => defv
 | _, .leaf v,_ => v
 | 0, .node _ _,_ => defv
 | d + 1, .node l r,i =>
  match Nat.mod i 2 with
  | 0 => g6 defv d l (Nat.div i 2)
  | _ => g6 defv d r (Nat.div i 2)
def z54 {α : Type} (p : α -> Bool) : g5 α -> Bool
 | .empty => true
 | .leaf v => p v
 | .node l r => match z54 p l with | false => false | true => z54 p r
theorem e12 {α : Type} {p : α -> Bool} {defv : α} (hd : p defv = true) {t : g5 α} (ht : z54 p t = true) (d i : Nat) : p (g6 defv d t i) = true:=by
 induction d generalizing t i with
 | zero =>
  cases t with
  | empty => exact hd
  | leaf v => exact ht
  | node _ _ => exact hd
 | succ d ih =>
  cases t with
  | empty => exact hd
  | leaf v => exact ht
  | node l r =>
   change (match z54 p l with | false => false | true => z54 p r) = true at ht
   cases hl : z54 p l with
   | false => simp [hl] at ht
   | true =>
    rw [hl] at ht
    simp only [g6]
    split
    · exact ih hl _
    · exact ih ht _
def z4 (mask w : z0) : Prop:=Nat.land w mask = w
def r4 (mask w : z0) : Prop:=z4 mask w /\ w ≠ 0 /\ w ≠ mask
def d1 (mask d a b : z0) : z0 :=
 match d with
 | 0 => Nat.land a b
 | 1 => Nat.lor a b
 | 2 => Nat.land a (Nat.xor mask b)
 | _ => Nat.land (Nat.xor mask a) b
def g32 (d : Nat) : Nat :=
 match d with
 | 2 => 3
 | 3 => 2
 | _ => d
theorem x1 {mask : z0} (hm : z4 z6 mask) {k : Nat} (hk : 256 <= k) : mask.testBit k = false:=by
 have h1 : (Nat.land mask z6).testBit k = mask.testBit k:=congrArg (fun x => x.testBit k) hm
 rw [nat_land_eq,Nat.testBit_and] at h1
 have h2 : z6.testBit k = false:=by
  have hlt : z6 < 2 ^ 256:=by decide +kernel
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hk))
 rw [h2,Bool.and_false] at h1
 exact h1.symm
theorem g9 {mask w : z0} (hm : z4 mask w) {k : Nat} (hk : mask.testBit k = false) : w.testBit k = false:=by
 have h1 : (Nat.land w mask).testBit k = w.testBit k:=congrArg (fun x => x.testBit k) hm
 rw [nat_land_eq,Nat.testBit_and,hk,Bool.and_false] at h1
 exact h1.symm
theorem w1 {mask a b : z0} (hm : z4 z6 mask) (ha : z4 mask a) (hb : z4 mask b) (heq : ∀ r : r8,e5 r a = e5 r b) : a = b:=by
 apply Nat.eq_of_testBit_eq
 intro k
 by_cases hk : k < 256
 · exact heq ⟨k,hk⟩
 · have hm0 : mask.testBit k = false:=x1 hm (by omega)
   rw [g9 ha hm0,g9 hb hm0]
theorem m5 {mask a b : z0} (ha : z4 mask a) : z4 mask (Nat.land a b):=by
 apply Nat.eq_of_testBit_eq
 intro k
 have h1 : (Nat.land a mask).testBit k = a.testBit k:=congrArg (fun x => x.testBit k) ha
 simp only [nat_land_eq,Nat.testBit_and] at h1 ⊢
 cases hm : mask.testBit k <;> cases hb : b.testBit k <;> simp_all
theorem k5 {mask a b : z0} (hb : z4 mask b) : z4 mask (Nat.land a b):=by
 rw [nat_land_eq,Nat.and_comm]
 exact m5 hb
theorem z45 {mask a b : z0} (ha : z4 mask a) (hb : z4 mask b) : z4 mask (Nat.lor a b):=by
 apply Nat.eq_of_testBit_eq
 intro k
 have h1 : (Nat.land a mask).testBit k = a.testBit k:=congrArg (fun x => x.testBit k) ha
 have h2 : (Nat.land b mask).testBit k = b.testBit k:=congrArg (fun x => x.testBit k) hb
 simp only [nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or] at h1 h2 ⊢
 cases hm : mask.testBit k <;> simp_all
theorem z43 {mask a : z0} (ha : z4 mask a) : z4 mask (Nat.xor mask a):=by
 apply Nat.eq_of_testBit_eq
 intro k
 have h1 : (Nat.land a mask).testBit k = a.testBit k:=congrArg (fun x => x.testBit k) ha
 simp only [nat_land_eq,Nat.testBit_and,Nat.testBit_xor] at h1 ⊢
 cases hm : mask.testBit k <;> simp_all
theorem s8 (mask : z0) : z4 mask mask:=by
 apply Nat.eq_of_testBit_eq; intro k; simp [nat_land_eq,Nat.testBit_and]
theorem s5 (mask : z0) : z4 mask 0:=by
 apply Nat.eq_of_testBit_eq; intro k; simp [nat_land_eq,Nat.testBit_and]
theorem x5 {mask d a b : z0} (ha : z4 mask a) (hb : z4 mask b) : z4 mask (d1 mask d a b):=by
 unfold d1
 split
 · exact m5 ha
 · exact z45 ha hb
 · exact m5 ha
 · exact k5 hb
theorem s36 {mask a b : z0} (ha : z4 mask a) : d1 mask 2 a b = Nat.xor a (Nat.land a b):=by
 apply Nat.eq_of_testBit_eq
 intro k
 have h1 : (Nat.land a mask).testBit k = a.testBit k:=congrArg (fun x => x.testBit k) ha
 simp only [nat_land_eq,Nat.testBit_and] at h1
 simp only [d1,nat_land_eq,nat_xor_eq,Nat.testBit_and,Nat.testBit_xor]
 cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> cases hm' : mask.testBit k <;> simp_all
theorem s35 {mask a b : z0} (hb : z4 mask b) : d1 mask 3 a b = Nat.xor b (Nat.land a b):=by
 apply Nat.eq_of_testBit_eq
 intro k
 have h1 : (Nat.land b mask).testBit k = b.testBit k:=congrArg (fun x => x.testBit k) hb
 simp only [nat_land_eq,Nat.testBit_and] at h1
 simp only [d1,nat_land_eq,nat_xor_eq,Nat.testBit_and,Nat.testBit_xor]
 cases ha' : a.testBit k <;> cases hb' : b.testBit k <;> cases hm' : mask.testBit k <;> simp_all
theorem t78 {mask a b : z0} {d : Nat} (hd : d < 4) : d1 mask d a b = d1 mask (g32 d) b a:=by
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases h4 with rfl | rfl | rfl | rfl
 · simp [d1,g32,Nat.and_comm]
 · simp [d1,g32,Nat.or_comm]
 · simp [d1,g32,Nat.and_comm]
 · simp [d1,g32,Nat.and_comm]
theorem s34 {d : Nat} (hd : d < 4) : g32 d < 4:=by
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases h4 with rfl | rfl | rfl | rfl <;> decide
theorem d9 {mask a b : z0} {d : Nat} (hd : d < 4) (ha : z4 mask a) (hb : z4 mask b) (k : Nat) : (d1 mask d a b).testBit k = if mask.testBit k then match d with
 | 0 => a.testBit k && b.testBit k
 | 1 => a.testBit k || b.testBit k
 | 2 => a.testBit k && !b.testBit k
 | _ => !a.testBit k && b.testBit k
 else false:=by
 cases hm : mask.testBit k with
 | false =>
  rw [g9 (x5 ha hb) hm]
  simp
 | true =>
  have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
   simp [d1,nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or,Nat.testBit_xor,hm]
def nrm (mask a : z0) : z0:=if a.testBit 0 then Nat.xor mask a else a
theorem z44 {mask a : z0} (ha : z4 mask a) : z4 mask (nrm mask a):=by
 unfold nrm
 split
 · exact z43 ha
 · exact ha
theorem e27 {mask a : z0} (hm0 : mask.testBit 0 = true) : (nrm mask a).testBit 0 = false:=by
 unfold nrm
 cases h : a.testBit 0
 · simp only [Bool.false_eq_true,ite_false,h]
 · simp only [ite_true,nat_xor_eq,Nat.testBit_xor,hm0,h,Bool.xor_self]
theorem t29 {mask a : z0} (h : a.testBit 0 = false) : nrm mask a = a:=by
 simp [nrm,h]
theorem e21 {mask a : z0} (ha : z4 mask a) : Nat.xor mask (Nat.xor mask a) = a:=by
 apply Nat.eq_of_testBit_eq
 intro k
 simp [nat_xor_eq,Nat.testBit_xor]
theorem t79 {mask a : z0} (hm0 : mask.testBit 0 = true) (ha : z4 mask a) : nrm mask (Nat.xor mask a) = nrm mask a:=by
 unfold nrm
 cases h : a.testBit 0
 · simp only [nat_xor_eq,Nat.testBit_xor,hm0,h,Bool.xor_false,Bool.false_eq_true,ite_true,ite_false]
   exact e21 ha
 · simp only [nat_xor_eq,Nat.testBit_xor,hm0,h,Bool.xor_self,Bool.false_eq_true,ite_true,ite_false]
theorem t25 {mask a : z0} (ha : z4 mask a) (h : r4 mask (Nat.xor mask a)) : r4 mask a:=by
 refine ⟨ha, ?_, ?_⟩
 · rintro rfl
   apply h.2.2
   apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_xor]
 · rintro rfl
   apply h.2.1
   apply Nat.eq_of_testBit_eq; intro k; simp [Nat.testBit_xor]
theorem t26 {mask a : z0} (ha : z4 mask a) (h : r4 mask (nrm mask a)) : r4 mask a:=by
 unfold nrm at h
 split at h
 · exact t25 ha h
 · exact h
def u3 (d : Bool) (a b : z0) : z0:=if d then Nat.lor a b else Nat.land a b
theorem n6 {mask : z0} (d : Bool) {a b : z0} (ha : z4 mask a) (hb : z4 mask b) : z4 mask (u3 d a b):=by
 cases d
 · exact m5 ha
 · exact z45 ha hb
theorem t28 {mask : z0} (hm0 : mask.testBit 0 = true) (d : Bool) {a b : z0} (ha : z4 mask a) (hb : z4 mask b) : ∃ e : Nat,e < 4 /\ nrm mask (u3 d a b) = d1 mask e (nrm mask a) (nrm mask b):=by
 let e : Nat:=if d then (if a.testBit 0 then (if b.testBit 0 then 0 else 2) else (if b.testBit 0 then 3 else 1))
  else (if a.testBit 0 then (if b.testBit 0 then 1 else 3) else (if b.testBit 0 then 2 else 0))
 refine ⟨e, ?_, ?_⟩
 · dsimp only [e]; split_ifs <;> omega
 · apply Nat.eq_of_testBit_eq
   intro k
   cases hm : mask.testBit k with
   | false =>
    have h1:=g9 (z44 (n6 d ha hb)) hm
    have h2:=g9 (x5 (d:=e) (z44 ha) (z44 hb)) hm
    rw [h1,h2]
   | true =>
    dsimp only [e]
    cases d <;> cases ha0 : a.testBit 0 <;> cases hb0 : b.testBit 0 <;>
     simp only [nrm,u3,d1,nat_land_eq,nat_lor_eq,nat_xor_eq,
      Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,ha0,hb0,hm0,hm,
      Bool.and_true,Bool.and_false,Bool.or_true,Bool.or_false,
      Bool.true_and,Bool.false_and,Bool.true_or,Bool.false_or,
      Bool.false_eq_true,ite_true,ite_false] <;>
     cases hx : a.testBit k <;> cases hy : b.testBit k <;> rfl
def x7 (mask w65 : z0) : Nat -> Finset z0 -> Prop
 | 0,S => S = {w65} /\ r4 mask w65
 | k + 1,S => ∃ (U : Finset z0) (a b : z0) (d : Nat),
  d < 4 /\ S = insert a (insert b U) /\ r4 mask a /\ r4 mask b /\ a ≠ b ∧
  d1 mask d a b ∉ insert a (insert b U) /\ x7 mask w65 k (insert (d1 mask d a b) U)
theorem x7.stop {mask w65 : z0} (hp : r4 mask w65) : x7 mask w65 0 {w65}:=⟨rfl,hp⟩
theorem x7.binary {mask w65 : z0} {k : Nat} {U : Finset z0} {a b : z0} {d : Nat} (hd : d < 4) (ha : r4 mask a) (hb : r4 mask b) (hab : a ≠ b) (p43 : d1 mask d a b ∉ insert a (insert b U)) (tail : x7 mask w65 k (insert (d1 mask d a b) U)) : x7 mask w65 (k + 1) (insert a (insert b U)) :=
 ⟨U,a,b,d,hd,rfl,ha,hb,hab,p43,tail⟩
theorem x7.ind {mask w65 : z0} {motive : ∀ (k : Nat) (S : Finset z0),x7 mask w65 k S -> Prop} (stop : ∀ (hp : r4 mask w65),motive 0 {w65} (x7.stop hp)) (binary : ∀ {k : Nat} {U : Finset z0} {a b : z0} {d : Nat} (hd : d < 4) (ha : r4 mask a) (hb : r4 mask b) (hab : a ≠ b) (p43 : d1 mask d a b ∉ insert a (insert b U)) (tail : x7 mask w65 k (insert (d1 mask d a b) U)),motive k (insert (d1 mask d a b) U) tail -> motive (k + 1) (insert a (insert b U)) (x7.binary hd ha hb hab p43 tail)) {k : Nat} {S : Finset z0} (h : x7 mask w65 k S) : motive k S h:=by
 induction k generalizing S with
 | zero => obtain ⟨rfl,hp⟩:=h; exact stop hp
 | succ k ih =>
  obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
  exact binary hd ha hb hab hf tail (ih tail)
theorem z99 {mask w65 k S} (h : x7 mask w65 k S) : ∀ a ∈ S,r4 mask a:=by
 induction h using x7.ind with
 | stop hp => simpa using hp
 | binary _ ha hb _ _ _ ih =>
  simp only [Finset.forall_mem_insert]
  exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
theorem g15 {mask w65 k S} (h : x7 mask w65 k S) : S.card <= k + 1:=by
 induction h using x7.ind with
 | stop _ => simp
 | @binary k U a b d _ _ _ _ hf _ ih =>
  have hu : d1 mask d a b ∉ U:=fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  rw [Finset.card_insert_of_notMem hu] at ih
  have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
  have h2:=Finset.card_insert_le (a:=b) (s:=U)
  omega
def y2 (mask : z0) (w : List z0) (v : z0) : Prop:=v ∈ w \/ ¬r4 mask v
def d20 (mask : z0) (w : List z0) (v : z0) : Prop:=y2 mask w (nrm mask v)
def z18 (mask : z0) (w : List z0) (z : z0) : Prop :=
 ∃ d a b,d < 4 /\ a ∈ w /\ b ∈ w /\ r4 mask a /\ r4 mask b /\ a ≠ b /\ z = d1 mask d a b
theorem t18 {mask a : z0} (ha : z4 mask a) : d1 mask 0 a mask = a /\ d1 mask 1 a 0 = a /\ d1 mask 0 a 0 = 0 /\ d1 mask 1 a mask = mask /\ d1 mask 0 a a = a /\ d1 mask 1 a a = a /\ d1 mask 2 a a = 0 /\ d1 mask 3 a a = 0 /\ d1 mask 2 a 0 = a /\ d1 mask 3 0 a = a /\ d1 mask 2 0 a = 0 /\ d1 mask 3 a 0 = 0 /\ d1 mask 0 0 a = 0 /\ d1 mask 1 0 a = a /\ d1 mask 0 mask a = a /\ d1 mask 1 mask a = mask:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  (apply Nat.eq_of_testBit_eq; intro k;
   have h1 : (Nat.land a mask).testBit k = a.testBit k:=congrArg (fun x => x.testBit k) ha;
   simp only [d1,nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit] at h1 ⊢;
   cases hm : mask.testBit k <;> cases hx : a.testBit k <;> simp_all)
theorem f21 {mask w a b} (d : Nat) (hd : d < 4) (ma : z4 mask a) (mb : z4 mask b) (ha : y2 mask w a) (hb : y2 mask w b) (no : a ≠ mask /\ b ≠ mask) : y2 mask w (d1 mask d a b) \/ z18 mask w (d1 mask d a b):=by
 have rz : y2 mask w 0:=Or.inr (fun h => h.2.1 rfl)
 have ro : y2 mask w mask:=Or.inr (fun h => h.2.2 rfl)
 obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=t18 ma
 obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=t18 mb
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 by_cases he : a = b
 · subst b; left
   rcases h4 with rfl | rfl | rfl | rfl
   · exact a5.symm ▸ ha
   · exact a6.symm ▸ ha
   · exact a7.symm ▸ rz
   · exact a8.symm ▸ rz
 by_cases az : a = 0
 · subst a; left
   rcases h4 with rfl | rfl | rfl | rfl
   · exact b13.symm ▸ rz
   · exact b14.symm ▸ hb
   · exact b11.symm ▸ rz
   · exact b10.symm ▸ hb
 by_cases bz : b = 0
 · subst b; left
   rcases h4 with rfl | rfl | rfl | rfl
   · exact a3.symm ▸ rz
   · exact a2.symm ▸ ha
   · exact a9.symm ▸ ha
   · exact a12.symm ▸ rz
 have pa : r4 mask a:=⟨ma,az,no.1⟩
 have pb : r4 mask b:=⟨mb,bz,no.2⟩
 exact Or.inr ⟨d,a,b,hd,ha.resolve_right (fun x => x pa),hb.resolve_right (fun x => x pb),pa,pb,he,rfl⟩
theorem g43 {mask a : z0} (hm0 : mask.testBit 0 = true) : nrm mask a ≠ mask:=by
 intro h
 have:=e27 (a:=a) hm0
 rw [h,hm0] at this
 exact Bool.noConfusion this
theorem d52 {mask w a b} (hm0 : mask.testBit 0 = true) (d : Bool) (ma : z4 mask a) (mb : z4 mask b) (ha : d20 mask w a) (hb : d20 mask w b) : d20 mask w (u3 d a b) \/ z18 mask w (nrm mask (u3 d a b)):=by
 obtain ⟨e,he,eq⟩:=t28 hm0 d ma mb
 unfold d20
 rw [eq]
 exact f21 e he (z44 ma) (z44 mb) ha hb ⟨g43 hm0,g43 hm0⟩
theorem z41 {mask : z0} {w : List z0} {v : z0} (mv : z4 mask v) (h : v = 0 \/ v = mask) : d20 mask w v:=by
 refine Or.inr fun hp => ?_
 have:=t26 mv hp
 rcases h with rfl | rfl
 · exact this.2.1 rfl
 · exact this.2.2 rfl
theorem e16 {mask w65 : z0} {w : List z0} {z : z0} {k S c} (h : x7 mask w65 k S) (hz : y2 mask w z \/ (c = 1 /\ z18 mask w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) : ∃ k' S',k' <= k + c /\ x7 mask w65 k' S' /\ ∀ a ∈ S',a ∈ w:=by
 by_cases hm : z ∈ S
 · by_cases hw : z ∈ w
   · refine ⟨k,S,by omega,h, ?_⟩
     intro a ha
     rcases List.mem_append.mp (sub a ha) with hu | hu
     · exact hu
     · rw [List.mem_singleton.mp hu]; exact hw
   · have hp:=z99 h z hm
     rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
     · exact False.elim ((hr.resolve_left hw) hp)
     · subst z
       let U:=S.erase (d1 mask d a b)
       have ht : x7 mask w65 k (insert (d1 mask d a b) U):=by
        simpa [U,Finset.insert_erase hm] using h
       have hu : ∀ v ∈ U,v ∈ w:=by
        intro v hv
        obtain ⟨hne,hm'⟩:=Finset.mem_erase.mp hv
        simpa [hne] using sub v hm'
       have hf : d1 mask d a b ∉ insert a (insert b U):=by
        intro hh
        rcases Finset.mem_insert.mp hh with eq | u
        · exact hw (eq.symm ▸ ha)
        rcases Finset.mem_insert.mp u with eq | u
        · exact hw (eq.symm ▸ hb)
        · exact hw (hu _ u)
       exact ⟨_,_,Nat.le_refl _,x7.binary hd pa pb hab hf ht,
        by simpa using And.intro ha (And.intro hb hu)⟩
 · refine ⟨k,S,by omega,h, ?_⟩
   intro a ha
   have hn : a ≠ z:=fun hh => hm (hh ▸ ha)
   simpa [hn] using sub a ha
abbrev d5 (R : Type):=R -> Bool
def inv {R} (a : d5 R) : d5 R:=fun r => !(a r)
def e3 {R} (isOr : Bool) (a b : d5 R) : d5 R :=
 if isOr then fun r => a r || b r else fun r => a r && b r
def y7 {R} (d : Nat) (a b : d5 R) : d5 R :=
 if d = 0 then e3 false a b
 else if d = 1 then e3 true a b
 else if d = 2 then e3 false a (inv b)
 else e3 false (inv a) b
def t4 {R} (a : d5 R) : Prop:=∃ b : Bool,a = fun _ => b
def z51 {R} (a : d5 R) : Nat:=by
 classical exact if t4 a then 1 else 0
def d55 {R} (xs : List (d5 R)) : Nat:=(xs.map z51).sum
def g7 {R} (pool : List (d5 R)) (v : d5 R) : Prop :=
 v ∈ pool \/ t4 v \/ inv v ∈ pool
def z67 {R} (pool xs : List (d5 R)) : Prop:=∀ a ∈ xs,g7 pool a
def f6 {R} (roots : List (d5 R)) : Nat -> List (d5 R) -> Prop
 | 0,b => b = roots
 | p + 1,c => ∃ (op : Bool) (bank : List (d5 R)) (a b : d5 R),
  f6 roots p bank /\ g7 bank a /\ g7 bank b /\ c = e3 op a b :: bank
theorem f6.start {R} {roots : List (d5 R)} : f6 roots 0 roots:=rfl
theorem f6.two {R} {roots : List (d5 R)} {p bank a b} (op : Bool) (h : f6 roots p bank) (ha : g7 bank a) (hb : g7 bank b) : f6 roots (p + 1) (e3 op a b :: bank) :=
 ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem f6.ind {R} {roots : List (d5 R)} {motive : ∀ p bank,f6 roots p bank -> Prop} (start : motive 0 roots f6.start) (two : ∀ {p bank a b} (op : Bool) (h : f6 roots p bank) (ha : g7 bank a) (hb : g7 bank b),motive p bank h -> motive (p + 1) (e3 op a b :: bank) (f6.two op h ha hb)) {p bank} (h : f6 roots p bank) : motive p bank h:=by
 induction p generalizing bank with
 | zero => obtain rfl:=h; exact start
 | succ p ih =>
  obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h
  exact two op h ha hb (ih h)
def s4 {α : Type} (save : Bool) (x : α) (xs : List α) : List α:=if save then x :: xs else xs
def Run {R} (goal : d5 R) : Nat -> List (d5 R) -> Prop
 | 0,zs => List.Perm [goal] zs
 | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : d5 R) (rest : List (d5 R)),
  op < 4 /\ (a :: b :: rest).Perm zs /\ Run goal s (y7 op a b :: s4 ka a (s4 kb b rest))
theorem Run.stop {R} {goal : d5 R} : Run goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R} {goal : d5 R} {s : Nat} {xs zs : List (d5 R)} (p : xs.Perm zs) (h : Run goal s xs) : Run goal s zs:=by
 cases s with
 | zero => exact List.Perm.trans h p
 | succ s =>
  obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h
  exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R} {goal : d5 R} {s : Nat} {a b : d5 R} {rest : List (d5 R)} (op : Nat) (hd : op < 4) (ka kb : Bool) (h : Run goal s (y7 op a b :: s4 ka a (s4 kb b rest))) : Run goal (s + 1) (a :: b :: rest) :=
 ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R} {goal : d5 R} {motive : ∀ s ws,Run goal s ws -> Prop} (stop : motive 0 [goal] Run.stop) (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run goal s xs),motive s xs h -> motive s zs (Run.perm p h)) (two : ∀ {s a b rest} (op : Nat) (hd : op < 4) (ka kb : Bool) (h : Run goal s (y7 op a b :: s4 ka a (s4 kb b rest))),motive s _ h -> motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h)) {s ws} (h : Run goal s ws) : motive s ws h:=by
 induction s generalizing ws with
 | zero => exact perm h Run.stop stop
 | succ s ih =>
  obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h
  exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem z74 {R} (a : d5 R) (xs) : d55 (a :: xs) = z51 a + d55 xs:=by simp [d55]
theorem e17 {R} (a : d5 R) (xs) (k : Bool) : d55 xs <= d55 (s4 k a xs):=by
 cases k <;> simp [s4,z74]
theorem z84 {R} {a : d5 R} (h : t4 a) : t4 (inv a):=by
 obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem d45' {R} (a : d5 R) : inv (inv a) = a:=by funext r; simp [inv]
theorem t17 {R} (a : d5 R) : z51 (inv a) = z51 a:=by
 have : t4 (inv a) ↔ t4 a:=⟨fun h => d45' a ▸ z84 h,z84⟩
 by_cases h : t4 a
 · simp only [z51,if_pos h,if_pos (this.mpr h)]
 · simp only [z51,if_neg h,if_neg (fun x => h (this.mp x))]
theorem z40 {R} {bank : List (d5 R)} {a} (h : g7 bank a) : g7 bank (inv a):=by
 rcases h with h | h | h
 · exact Or.inr (Or.inr ((d45' a).symm ▸ h))
 · exact Or.inr (Or.inl (z84 h))
 · exact Or.inl h
theorem e13 {R} {a b : d5 R} (op) (h : t4 a) (g : t4 b) : t4 (e3 op a b):=by
 obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem d99 {R} (op) {a b : d5 R} {bank} (h : t4 a \/ t4 b) (ha : g7 bank a) (hb : g7 bank b) : g7 bank (e3 op a b):=by
 rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
 · cases op <;> cases v
   · exact Or.inr (Or.inl ⟨false,by funext x; simp [e3]⟩)
   · simpa [e3] using hb
   · simpa [e3] using hb
   · exact Or.inr (Or.inl ⟨true,by funext x; simp [e3]⟩)
 · cases op <;> cases v
   · exact Or.inr (Or.inl ⟨false,by funext x; simp [e3]⟩)
   · simpa [e3] using ha
   · simpa [e3] using ha
   · exact Or.inr (Or.inl ⟨true,by funext x; simp [e3]⟩)
theorem z55 {R} {bank v} (w : d5 R) (h : g7 bank v) : g7 (w :: bank) v :=
 h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
theorem t77 {R} (roots : List (d5 R)) {p bank a b} (op) (hp : f6 roots p bank) (ha : g7 bank a) (hb : g7 bank b) : ∃ q next,f6 roots q next /\ g7 next (e3 op a b) /\ (∀ v,g7 bank v -> g7 next v) /\ q + z51 a + z51 b <= p + 1 + z51 (e3 op a b):=by
 classical
 by_cases c : t4 a \/ t4 b
 · refine ⟨p,bank,hp,d99 op c ha hb,fun _ h => h, ?_⟩
   by_cases ca : t4 a <;> by_cases cb : t4 b
   · simp [z51,ca,cb,e13 op ca cb]
   · simp [z51,ca,cb]
   · simp [z51,ca,cb]
   · exact False.elim (c.elim ca cb)
 · have ca : ¬t4 a:=fun h => c (Or.inl h)
   have cb : ¬t4 b:=fun h => c (Or.inr h)
   exact ⟨p + 1,_,f6.two op hp ha hb,Or.inl (by simp),fun _ h => z55 _ h,
    by simp [z51,ca,cb]⟩
theorem g33 {R} {bank : List (d5 R)} {d a b} (hd : d < 4) (ha : g7 bank a) (hb : g7 bank b) : ∃ op x y,y7 d a b = e3 op x y /\ g7 bank x /\ g7 bank y /\ z51 x = z51 a /\ z51 y = z51 b:=by
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases h4 with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,inv b,rfl,ha,z40 hb,rfl,t17 b⟩
 · exact ⟨false,inv a,b,rfl,z40 ha,hb,t17 a,rfl⟩
theorem t15 {R} (roots : List (d5 R)) {p bank a b} (d) (hd : d < 4) (hp : f6 roots p bank) (ha : g7 bank a) (hb : g7 bank b) : ∃ q next,f6 roots q next /\ g7 next (y7 d a b) /\ (∀ v,g7 bank v -> g7 next v) /\ q + z51 a + z51 b <= p + 1 + z51 (y7 d a b):=by
 obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=g33 hd ha hb
 rw [e, ← cx, ← cy]
 exact t77 roots op hp hx hy
theorem r9 {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ s4 k a xs) : x = a \/ x ∈ xs:=by cases k <;> simp_all [s4]
theorem d14 {R} {goal : d5 R} (nc : ¬t4 goal) {s ws} (h : Run goal s ws) (roots : List (d5 R)) {p bank} (hp : f6 roots p bank) (hs : z67 bank ws) : ∃ q next,f6 roots q next /\ g7 next goal /\ q + d55 ws <= p + s:=by
 classical
 induction h using Run.ind generalizing p bank with
 | stop => exact ⟨p,bank,hp,hs _ (by simp),by simp [d55,z51,nc]⟩
 | perm eq _ ih =>
  have w12 : z67 bank _:=fun v hv => hs v (eq.mem_iff.mp hv)
  obtain ⟨q,W,hW,hv,hl⟩:=ih hp w12
  exact ⟨q,W,hW,hv,by simpa only [d55, ← (eq.map z51).sum_eq] using hl⟩
 | @two s a b rest op hd ka kb _ ih =>
  obtain ⟨r,T,hT,hz,inc,le⟩:=t15 roots op hd hp (hs a (by simp)) (hs b (by simp))
  have ht : z67 T (y7 op a b :: s4 ka a (s4 kb b rest)):=by
   intro v h
   rcases List.mem_cons.mp h with rfl | hh
   · exact hz
   · apply inc v; apply hs
     rcases r9 hh with rfl | hh
     · simp
     · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (r9 hh))
  obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
  have w14:=e17 a (s4 kb b rest) ka
  have w14':=e17 b rest kb
  rw [z74] at hl
  refine ⟨q,W,hW,hv, ?_⟩
  rw [z74,z74]
  omega
def z8 {R S : Type} (rows : S -> R) (a : d5 R) : d5 S:=fun r => a (rows r)
theorem d97 {R S : Type} (rows : S -> R) (k : Bool) (a : d5 R) (ws) : (s4 k a ws).map (z8 rows) = s4 k (z8 rows a) (ws.map (z8 rows)):=by
 cases k <;> simp [s4]
theorem z68 {R S : Type} (rows : S -> R) (d) (a b : d5 R) : z8 rows (y7 d a b) = y7 d (z8 rows a) (z8 rows b):=by
 unfold y7; split_ifs <;> rfl
theorem e26 {R S : Type} (rows : S -> R) {goal s ws} (h : Run goal s ws) : Run (z8 rows goal) s (ws.map (z8 rows)):=by
 induction h using Run.ind with
 | stop => exact Run.stop
 | perm p _ ih => exact Run.perm (p.map _) ih
 | two op hd ka kb _ ih =>
  simp only [List.map_cons,d97,z68] at ih ⊢
  exact Run.two op hd ka kb ih
theorem y8 {R S : Type} (rows : S -> R) {goal s ws} (h : Run goal s ws) (nc : ¬t4 (z8 rows goal)) {roots : List (d5 S)} {p bank L} (hp : f6 roots p bank) (hs : z67 bank (ws.map (z8 rows))) (hl : ∀ q bs,f6 roots q bs -> g7 bs (z8 rows goal) -> L <= q) : L + d55 (ws.map (z8 rows)) <= p + s:=by
 obtain ⟨q,bs,hq,ht,hle⟩:=d14 nc (e26 rows h) roots hp hs
 have hqle:=hl q bs hq ht
 omega
abbrev t1 (mask : z0):={ r : r8 // e5 r mask = true }
def r3 (mask : z0) (w : z0) : d5 (t1 mask):=fun r => e5 r.1 w
theorem g28 {mask a b : z0} {d : Nat} (hd : d < 4) (ha : z4 mask a) (hb : z4 mask b) : r3 mask (d1 mask d a b) = y7 d (r3 mask a) (r3 mask b):=by
 funext r
 have h:=d9 hd ha hb r.1.val
 have hm : mask.testBit r.1.val = true:=r.2
 simp only [r3,e5,y7,e3,inv] at h ⊢
 rw [hm] at h
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases h4 with rfl | rfl | rfl | rfl <;> simpa using h
theorem d56 {α β : Type} (f : α -> β) (d : Bool) (a : α) (l : List α) : (s4 d a l).map f = s4 d (f a) (l.map f):=by cases d <;> rfl
theorem z22 {α : Type} (k : Bool) (a : α) (l : List α) (hn : l.Nodup) (ha : a ∉ l) : (s4 k a l).Nodup:=by cases k <;> simp [s4,hn,ha]
theorem d91 (k : Bool) (a : z0) (l : List z0) : (s4 k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by
 cases k <;> simp [s4]
theorem g10 {mask T : z0} {k S} (h : x7 mask T k S) (v : List z0) (hv : v.Nodup) (eqv : v.toFinset = S) : Run (r3 mask T) k (v.map (r3 mask)):=by
 classical
 induction h using x7.ind generalizing v with
 | stop _ =>
  have eq : [T].Perm v:=by
   apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
   simpa [eqv]
  exact Run.perm (eq.map _) Run.stop
 | @binary k U a b d hd ha hb hab fresh _ ih =>
  let rest:=((U.erase a).erase b).toList
  let ka:=decide (a ∈ U)
  let kb:=decide (b ∈ U)
  let mid:=s4 kb b rest
  let tail:=s4 ka a mid
  have er : rest.toFinset = (U.erase a).erase b:=by simp [rest]
  have ar : a ∉ rest:=by simp [rest]
  have br : b ∉ rest:=by simp [rest]
  have hr : rest.Nodup:=Finset.nodup_toList _
  have bm:=z22 kb b rest hr br
  have am : a ∉ mid:=by cases h : kb <;> simp [mid,s4,h,hab,ar]
  have nd:=z22 ka a mid bm am
  have ht : tail.toFinset = U:=by
   change (s4 ka a (s4 kb b rest)).toFinset = U
   rw [d91,d91,er]
   ext j
   by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;>
    by_cases bj : j = b <;> simp_all [ka,kb]
  have hf : d1 mask d a b ∉ tail:=by
   intro hz
   exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
  have progress:=ih (d1 mask d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
  change Run _ _ ((d1 mask d a b :: s4 ka a (s4 kb b rest)).map (r3 mask)) at progress
  rw [List.map_cons,d56,d56,g28 hd ha.1 hb.1] at progress
  have perm : (a :: b :: rest).Perm v:=by
   apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
   ext j
   by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
  exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
def k7 (mask : z0) (f : d5 (t1 mask)) : z0 :=
 (List.finRange 256).foldl (fun acc r =>
  if h : e5 r mask = true then if f ⟨r,h⟩ then Nat.lor acc (Nat.shiftLeft 1 r.val) else acc else acc) 0
theorem g56 (l : List r8) (acc : z0) (p : r8 -> Bool) (r : r8) (hn : l.Nodup) : (l.foldl (fun a x => if p x then Nat.lor a (Nat.shiftLeft 1 x.val) else a) acc).testBit r.val = (acc.testBit r.val || (decide (r ∈ l) && p r)):=by
 induction l generalizing acc with
 | nil => simp
 | cons x xs ih =>
  simp only [List.foldl_cons,List.nodup_cons] at hn ⊢
  rw [ih _ hn.2]
  by_cases hxr : r = x
  · subst hxr
    have hnot : r ∉ xs:=hn.1
    simp only [List.mem_cons,true_or,decide_true,hnot,decide_false,Bool.false_and,Bool.or_false,Bool.true_and]
    cases hp : p r
    · simp
    · simp [nat_lor_eq,Nat.testBit_or,Nat.testBit_shiftLeft]
  · simp only [List.mem_cons,hxr,false_or]
    cases hp : p x
    · rfl
    · have hne : r.val ≠ x.val:=fun e => hxr (Fin.ext e)
      have htb : (Nat.shiftLeft 1 x.val).testBit r.val = false:=by rw [s3]; simp [hne]
      simp only [ite_true,nat_lor_eq,Nat.testBit_or,htb,Bool.or_false]
theorem e1 {mask : z0} (hm : z4 z6 mask) (f : d5 (t1 mask)) : z4 mask (k7 mask f):=by
 have p48 : ∀ (l : List r8) (acc : z0),z4 mask acc →
  z4 mask (l.foldl (fun a x => if h : e5 x mask = true then if f ⟨x,h⟩ then Nat.lor a (Nat.shiftLeft 1 x.val) else a else a) acc):=by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x xs ih =>
   intro acc w82
   apply ih
   dsimp only
   split_ifs with hx hf
   · apply z45 w82
     apply Nat.eq_of_testBit_eq
     intro k
     rw [nat_land_eq,Nat.testBit_and]
     by_cases hkx : k = x.val
     · subst hkx; have : mask.testBit x.val = true:=hx; simp [this]
     · have htb : (Nat.shiftLeft 1 x.val).testBit k = false:=by rw [s3]; simp [hkx]
       rw [htb]; simp
   · exact w82
   · exact w82
 exact p48 _ 0 (s5 mask)
theorem k6 {mask : z0} (f : d5 (t1 mask)) (r : t1 mask) : e5 r.1 (k7 mask f) = f r:=by
 let p : r8 -> Bool:=fun x => if h : e5 x mask = true then f ⟨x,h⟩ else false
 have heq : k7 mask f = (List.finRange 256).foldl (fun a x => if p x then Nat.lor a (Nat.shiftLeft 1 x.val) else a) 0:=by
  unfold k7
  congr 1; funext a x; simp only [p]
  by_cases h : e5 x mask = true
  · simp [h]
  · simp [h]
 rw [e5,heq,g56 _ _ _ r.1 (List.nodup_finRange 256)]
 simp [p,r.2]
theorem g92 {mask : z0} (hm : z4 z6 mask) {w : z0} (hw : z4 mask w) : k7 mask (r3 mask w) = w:=by
 apply w1 hm (e1 hm _) hw
 intro r
 by_cases hr : e5 r mask = true
 · exact k6 (r3 mask w) ⟨r,hr⟩
 · have hfalse : mask.testBit r.val = false:=by simpa [e5] using hr
   rw [e5,g9 (e1 hm _) hfalse,e5,g9 hw hfalse]
theorem t21 {mask : z0} (hm : z4 z6 mask) (f : d5 (t1 mask)) : k7 mask (inv f) = Nat.xor mask (k7 mask f):=by
 apply w1 hm (e1 hm _) (z43 (e1 hm _))
 intro r
 by_cases hr : e5 r mask = true
 · rw [k6 (inv f) ⟨r,hr⟩]
   change inv f ⟨r,hr⟩ = (mask ^^^ k7 mask f).testBit r.val
   rw [Nat.testBit_xor]
   have h1 : mask.testBit r.val = true:=hr
   have h2 : (k7 mask f).testBit r.val = f ⟨r,hr⟩:=k6 f ⟨r,hr⟩
   rw [h1,h2]; simp [inv]
 · have hfalse : mask.testBit r.val = false:=by simpa [e5] using hr
   rw [e5,g9 (e1 hm _) hfalse,e5,
    g9 (z43 (e1 hm _)) hfalse]
theorem d47 {mask : z0} (hm : z4 z6 mask) (d : Bool) (f g : d5 (t1 mask)) : k7 mask (e3 d f g) = u3 d (k7 mask f) (k7 mask g):=by
 apply w1 hm (e1 hm _) (n6 d (e1 hm _) (e1 hm _))
 intro r
 by_cases hr : e5 r mask = true
 · rw [k6 (e3 d f g) ⟨r,hr⟩]
   have hf:=k6 f ⟨r,hr⟩
   have hg:=k6 g ⟨r,hr⟩
   cases d <;> simp [e3,u3,e5,nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or] at hf hg ⊢ <;> rw [hf,hg]
 · have hfalse : mask.testBit r.val = false:=by simpa [e5] using hr
   rw [e5,g9 (e1 hm _) hfalse,e5,
    g9 (n6 d (e1 hm _) (e1 hm _)) hfalse]
theorem z71 {mask : z0} (hm : z4 z6 mask) (hm0 : mask.testBit 0 = true) {bank : List (d5 (t1 mask))} {a : d5 (t1 mask)} (h : g7 bank a) : d20 mask ((bank.map (k7 mask)).map (nrm mask)) (k7 mask a):=by
 rcases h with hmem | ⟨b,rfl⟩ | w70
 · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hmem))
 · apply z41 (e1 hm _)
   cases b
   · left
     apply w1 hm (e1 hm _) (s5 mask)
     intro r
     by_cases hr : e5 r mask = true
     · exact (k6 _ ⟨r,hr⟩).trans (by simp [e5])
     · have hf : mask.testBit r.val = false:=by simpa [e5] using hr
       rw [e5,g9 (e1 hm _) hf]; simp [e5]
   · right
     apply w1 hm (e1 hm _) (s8 mask)
     intro r
     by_cases hr : e5 r mask = true
     · exact (k6 _ ⟨r,hr⟩).trans hr.symm
     · have hf : mask.testBit r.val = false:=by simpa [e5] using hr
       rw [e5,g9 (e1 hm _) hf,e5,hf]
 · have hi:=t21 hm a
   refine Or.inl ?_
   rw [← t79 hm0 (e1 hm a), ← hi]
   exact List.mem_map_of_mem (List.mem_map_of_mem w70)
theorem d50 {mask : z0} (hm : z4 z6 mask) (hm0 : mask.testBit 0 = true) {roots : List (d5 (t1 mask))} {p bank} (h : f6 roots p bank) {T k S} (run : x7 mask T k S) (sub : ∀ a ∈ S,a ∈ (bank.map (k7 mask)).map (nrm mask)) : ∃ l V,l <= p + k /\ x7 mask T l V /\ ∀ a ∈ V,a ∈ (roots.map (k7 mask)).map (nrm mask):=by
 induction h using f6.ind generalizing k S with
 | start => exact ⟨k,S,by omega,run,sub⟩
 | @two p bank a b d h ha hb ih =>
  rw [List.map_cons,List.map_cons,d47 hm] at sub
  have rep:=d52 hm0 d (e1 hm a) (e1 hm b)
   (z71 hm hm0 ha) (z71 hm hm0 hb)
  obtain ⟨k',S',hk,run',sub'⟩:=e16 (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
   (fun w hw => by simpa [or_comm] using sub w hw)
  obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
  exact ⟨l,V,by omega,hr,hs⟩
def r0 (mask a : z0) : Bool:=Nat.beq (Nat.land a mask) a && !a.testBit 0
theorem t80 {mask : z0} {w : List z0} (h : w.all (r0 mask) = true) : w.map (nrm mask) = w:=by
 have e : w.map (nrm mask) = w.map id:=by
  apply List.map_congr_left
  intro a ha
  have hp:=List.all_eq_true.mp h a ha
  simp only [r0,Bool.and_eq_true,Bool.not_eq_true'] at hp
  exact t29 hp.2
 rw [e,List.map_id]
def s0 (mask : z0) (roots : List z0) (T : z0) (L : Nat) : Prop :=
 ∀ p bank,f6 (roots.map (r3 mask)) p bank -> g7 bank (r3 mask T) -> L <= p
def z56 (mask T : z0) (cap : Nat) (S : Finset z0) : Prop :=
 ∀ k,k <= cap -> ¬x7 mask T k S
def d6 (mask T : z0) (roots : List z0) (a : z0) : Prop :=
 ∃ r s : r8,e5 r mask = true /\ e5 s mask = true /\ e5 r T ≠ e5 s T ∧
  ∀ v ∈ roots,v ≠ a -> e5 r v = e5 s v
theorem n3 {mask T k S} (h : x7 mask T k S) {r s : r8} (hr : e5 r mask = true) (hs : e5 s mask = true) (diff : e5 r T ≠ e5 s T) : ∃ a ∈ S,e5 r a ≠ e5 s a:=by
 induction h using x7.ind with
 | stop _ => exact ⟨_,by simp,diff⟩
 | @binary k U a b d hd ha hb _ _ _ ih =>
  obtain ⟨v,hv,hdv⟩:=ih
  rcases Finset.mem_insert.mp hv with rfl | hu
  · by_cases aeq : e5 r a = e5 s a
    · refine ⟨b,by simp, ?_⟩
      intro beq
      apply hdv
      have h1:=d9 hd ha.1 hb.1 r.val
      have h2:=d9 hd ha.1 hb.1 s.val
      simp only [e5] at hr hs aeq beq ⊢
      rw [hr] at h1; rw [hs] at h2
      rw [h1,h2,aeq,beq]
    · exact ⟨a,by simp,aeq⟩
  · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hdv⟩
def u2 (d : Nat) (a b : Bool) : Bool :=
 match d with
 | 0 => a && b
 | 1 => a || b
 | 2 => a && !b
 | _ => !a && b
theorem p9 {mask a b : z0} {d : Nat} {r : r8} (hd : d < 4) (ha : r4 mask a) (hb : r4 mask b) (hr : e5 r mask = true) : e5 r (d1 mask d a b) = u2 d (e5 r a) (e5 r b):=by
 have h:=d9 hd ha.1 hb.1 r.val
 rw [show mask.testBit r.val = true from hr,if_pos rfl] at h
 interval_cases d <;> exact h
theorem e90 {d : Nat} (hd : d < 4) (a a' b : Bool) (h : u2 d a b ≠ u2 d a' b) : u2 d a b = (a ^^ decide (d = 3)):=by
 interval_cases d <;> cases a <;> cases a' <;> cases b <;> simp [u2] at h ⊢
theorem e25 {d : Nat} (hd : d < 4) (a b b' : Bool) (h : u2 d a b ≠ u2 d a b') : u2 d a b = (b ^^ decide (d = 2)):=by
 interval_cases d <;> cases a <;> cases b <;> cases b' <;> simp [u2] at h ⊢
theorem e91 {d : Nat} (hd : d < 4) (a b a' b' : Bool) (hl : u2 d a b ≠ u2 d a' b) (hr : u2 d a b ≠ u2 d a b') : u2 d a b = decide (d ≠ 1):=by
 interval_cases d <;> cases a <;> cases b <;> cases a' <;> cases b' <;> simp [u2] at hl hr ⊢
def r2 (mask T : z0) (S : Finset z0) (a : z0) (r s : r8) : Prop :=
 e5 r mask = true /\ e5 s mask = true /\ e5 r T ≠ e5 s T ∧
  ∀ b ∈ S,b ≠ a -> e5 r b = e5 s b
theorem y0 {mask T S k a r s} (h : x7 mask T k S) (p : r2 mask T S a r s) : e5 r a ≠ e5 s a:=by
 obtain ⟨b,hb,diff⟩:=n3 h p.1 p.2.1 p.2.2.1
 by_cases e : b = a
 · simpa [e] using diff
 · exact False.elim (diff (p.2.2.2 _ hb e))
set_option maxHeartbeats 1200000 in
theorem d54 {mask T k S} (h : x7 mask T k S) (full : S.card = k + 1) : (∀ a ∈ S, ∃ sign : Bool, ∀ r s,r2 mask T S a r s -> (e5 r a ^^ e5 r T) = sign) /\ (∀ a ∈ S, ∀ b ∈ S,a ≠ b -> ∀ r t,e5 r T ≠ e5 t T -> ¬ ((∃ s,r2 mask T S a r s) /\ (∃ s,r2 mask T S b r s) /\ (∃ s,r2 mask T S a t s) /\ (∃ s,r2 mask T S b t s))):=by
 induction h using x7.ind with
 | stop hp =>
  constructor
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact ⟨false,fun _ _ _ => Bool.xor_self _⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    exact (hab (ha.trans hb.symm)).elim
 | @binary k U x y d hd hx hy hxy hf tail ih =>
  let z:=d1 mask d x y
  have zu : z ∉ U:=fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
  have cn:=g15 tail
  rw [show d1 mask d x y = z from rfl,Finset.card_insert_of_notMem zu] at cn
  have cx:=Finset.card_insert_le (a:=x) (s:=insert y U)
  have cy:=Finset.card_insert_le (a:=y) (s:=U)
  have ct : (insert z U).card = k + 1:=by rw [Finset.card_insert_of_notMem zu]; omega
  have xu : x ∉ U:=by
   intro h
   have h' : x ∈ insert y U:=Finset.mem_insert_of_mem h
   rw [Finset.insert_eq_of_mem h'] at full
   omega
  have yu : y ∉ U:=by
   intro h
   rw [Finset.insert_eq_of_mem h] at full cx
   omega
  obtain ⟨phases,rectangles⟩:=ih ct
  let mapInput:=fun a : z0 => if a = x \/ a = y then z else a
  have transfer (a : z0) (r s : r8)
   (p : r2 mask T (insert x (insert y U)) a r s) :
   r2 mask T (insert z U) (mapInput a) r s:=by
   refine ⟨p.1,p.2.1,p.2.2.1, ?_⟩
   intro b hb bne
   rcases Finset.mem_insert.mp hb with rfl | bu
   · have an : ¬ (a = x \/ a = y):=fun ap => bne (by simp [mapInput,ap])
     have xp:=p.2.2.2 x (by simp) (fun h => an (Or.inl h.symm))
     have yp:=p.2.2.2 y (by simp) (fun h => an (Or.inr h.symm))
     dsimp [z]
     rw [p9 hd hx hy p.1,p9 hd hx hy p.2.1,xp,yp]
   · apply p.2.2.2 b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem bu))
     intro e
     subst b
     have an : ¬ (a = x \/ a = y):=fun h => h.elim (fun e => xu (e ▸ bu)) (fun e => yu (e ▸ bu))
     exact bne (by simp [mapInput,an])
  have inChild (a : z0) (ha : a ∈ insert x (insert y U)) : mapInput a ∈ insert z U:=by
   rcases Finset.mem_insert.mp ha with h | h
   · subst a; simp [mapInput]
   rcases Finset.mem_insert.mp h with h' | inU
   · subst a; simp [mapInput]
   · have an : ¬ (a = x \/ a = y):=fun h => h.elim (fun e => xu (e ▸ inU)) (fun e => yu (e ▸ inU))
     simp only [mapInput,if_neg an]
     exact Finset.mem_insert_of_mem inU
  have elemLeft {r s : r8} (p : r2 mask T (insert x (insert y U)) x r s) :
   e5 r z = (e5 r x ^^ decide (d = 3)):=by
   have diff:=y0 tail (transfer x r s p)
   have yp:=p.2.2.2 y (by simp) (Ne.symm hxy)
   simp only [mapInput,true_or,ite_true] at diff
   dsimp [z] at diff ⊢
   rw [p9 hd hx hy p.1,p9 hd hx hy p.2.1, ← yp] at diff
   rw [p9 hd hx hy p.1]
   exact e90 hd _ _ _ diff
  have elemRight {r s : r8} (p : r2 mask T (insert x (insert y U)) y r s) :
   e5 r z = (e5 r y ^^ decide (d = 2)):=by
   have diff:=y0 tail (transfer y r s p)
   have xp:=p.2.2.2 x (by simp) hxy
   simp only [mapInput,eq_self,or_true,ite_true] at diff
   dsimp [z] at diff ⊢
   rw [p9 hd hx hy p.1,p9 hd hx hy p.2.1, ← xp] at diff
   rw [p9 hd hx hy p.1]
   exact e25 hd _ _ _ diff
  have constBoth (r : r8)
   (px : ∃ s,r2 mask T (insert x (insert y U)) x r s)
   (py : ∃ s,r2 mask T (insert x (insert y U)) y r s) :
   e5 r z = decide (d ≠ 1):=by
   obtain ⟨s,px⟩:=px
   obtain ⟨t,py⟩:=py
   have left:=y0 tail (transfer x r s px)
   have right:=y0 tail (transfer y r t py)
   have yp:=px.2.2.2 y (by simp) (Ne.symm hxy)
   have xp:=py.2.2.2 x (by simp) hxy
   simp only [mapInput,eq_self,true_or,or_true,ite_true] at left right
   dsimp [z] at left right ⊢
   rw [p9 hd hx hy px.1,p9 hd hx hy px.2.1, ← yp] at left
   rw [p9 hd hx hy py.1,p9 hd hx hy py.2.1, ← xp] at right
   rw [p9 hd hx hy px.1]
   exact e91 hd _ _ _ _ left right
  constructor
  · intro a ha
    obtain ⟨sign,phase⟩:=phases (mapInput a) (inChild a ha)
    rcases Finset.mem_insert.mp ha with ax | ha'
    · subst a
      refine ⟨sign ^^ decide (d = 3),fun r s p => ?_⟩
      have q:=phase r s (transfer x r s p)
      simp only [mapInput,eq_self,true_or,ite_true] at q
      rw [elemLeft p] at q
      rw [← q]
      generalize e5 r x = b₁
      generalize e5 r T = b₂
      generalize decide (d = 3) = b₃
      cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
    rcases Finset.mem_insert.mp ha' with ay | inU
    · subst a
      refine ⟨sign ^^ decide (d = 2),fun r s p => ?_⟩
      have q:=phase r s (transfer y r s p)
      simp only [mapInput,eq_self,or_true,ite_true] at q
      rw [elemRight p] at q
      rw [← q]
      generalize e5 r y = b₁
      generalize e5 r T = b₂
      generalize decide (d = 2) = b₃
      cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
    · have an : ¬ (a = x \/ a = y):=fun h => h.elim (fun e => xu (e ▸ inU)) (fun e => yu (e ▸ inU))
      exact ⟨sign,fun r s p => by simpa [mapInput,an] using phase r s (transfer a r s p)⟩
  · intro a ha b hb hab r t hrt ⟨ar,br,at',bt⟩
    by_cases diff : mapInput a = mapInput b
    · have ax : a = x \/ a = y:=by
       by_contra hn
       by_cases hn' : b = x \/ b = y
       · have ha':=(Finset.mem_insert.mp ha).resolve_left (fun e => hn (Or.inl e))
         have hu:=(Finset.mem_insert.mp ha').resolve_left (fun e => hn (Or.inr e))
         have e : a = z:=by simpa [mapInput,hn,hn'] using diff
         exact zu (e ▸ hu)
       · exact hab (by simpa [mapInput,hn,hn'] using diff)
      have bx : b = x \/ b = y:=by
       by_contra hn
       have hb':=(Finset.mem_insert.mp hb).resolve_left (fun e => hn (Or.inl e))
       have hu:=(Finset.mem_insert.mp hb').resolve_left (fun e => hn (Or.inr e))
       have e : z = b:=by simpa [mapInput,ax,hn] using diff
       exact zu (e.symm ▸ hu)
      have same : e5 r z = e5 t z:=by
       rcases ax with rfl | rfl <;> rcases bx with rfl | rfl
       · exact (hab rfl).elim
       · rw [constBoth r ar br,constBoth t at' bt]
       · rw [constBoth r br ar,constBoth t bt at']
       · exact (hab rfl).elim
      obtain ⟨sign,phase⟩:=phases (mapInput a) (inChild a ha)
      obtain ⟨r',hrr'⟩:=ar
      obtain ⟨t',htt'⟩:=at'
      have hr:=phase _ _ (transfer a _ _ hrr')
      have ht:=phase _ _ (transfer a _ _ htt')
      simp only [mapInput,ax,ite_true] at hr ht
      rw [same] at hr
      have hp:=hr.trans ht.symm
      cases b0 : e5 t z <;> cases b1 : e5 r T <;> cases b2 : e5 t T <;> simp [b0,b1,b2] at hp hrt
    · exact rectangles _ (inChild a ha) _ (inChild b hb) diff r t hrt
       ⟨ar.imp (fun s => transfer a r s),br.imp (fun s => transfer b r s),
        at'.imp (fun s => transfer a t s),bt.imp (fun s => transfer b t s)⟩
def z88 (code shift : Nat) : r8 :=
 ⟨Nat.mod (Nat.shiftRight code shift) 256,Nat.mod_lt _ (by decide)⟩
def g26 (a : z0) (r s : r8) (ws : List z0) : Bool :=
 List.rec true (fun b _ ih => cond (or (Nat.beq b a) (Bool.beq (e5 r b) (e5 s b))) ih false) ws
theorem g68 {a : z0} {r s : r8} : ∀ (ws : List z0),g26 a r s ws = true -> ∀ b ∈ ws,b ≠ a -> e5 r b = e5 s b:=by
 intro ws
 induction ws with
 | nil => intro _ b hb; cases hb
 | cons w ws ih =>
  intro h b hb hne
  change cond (or (Nat.beq w a) (Bool.beq (e5 r w) (e5 s w))) (g26 a r s ws) false = true at h
  cases hc : or (Nat.beq w a) (Bool.beq (e5 r w) (e5 s w)) with
  | false => rw [hc] at h; cases h
  | true =>
   rw [hc] at h
   rcases List.mem_cons.mp hb with rfl | hb'
   · cases he : Nat.beq b a with
     | true => exact absurd (Nat.beq_eq.mp he) hne
     | false =>
      rw [he] at hc
      exact beq_iff_eq.mp hc
   · exact ih h b hb' hne
def z94 (mask goal : z0) (ws : List z0) (a : z0) (r s : r8) : Bool :=
 cond (e5 r mask) (cond (e5 s mask) (cond (e5 r goal != e5 s goal) (g26 a r s ws) false) false) false
theorem m2 {mask goal ws a r s} (h : z94 mask goal ws a r s = true) : r2 mask goal ws.toFinset a r s:=by
 unfold z94 at h
 cases h1 : e5 r mask with
 | false => rw [h1] at h; cases h
 | true =>
  rw [h1] at h
  cases h2 : e5 s mask with
  | false => rw [h2] at h; cases h
  | true =>
   rw [h2] at h
   cases h3 : (e5 r goal != e5 s goal) with
   | false => rw [h3] at h; cases h
   | true =>
    rw [h3] at h
    exact ⟨h1,h2,bne_iff_ne.mp h3,fun b hb hne => g68 ws h b (List.mem_toFinset.mp hb) hne⟩
def s38 (goal a : z0) (r : r8) : Bool:=e5 r a ^^ e5 r goal
def g67 (z9 : g5 Nat) (mask goal : z0) (cap : Nat) (ws : List z0) (code : Nat) : Bool :=
 z5 (Nat.land (Nat.shiftRight code 1) 15) fun ia =>
 z5 (Nat.land (Nat.shiftRight code 5) 15) fun ib =>
 z5 (g6 0 9 z9 (Nat.land (Nat.shiftRight code 9) 511)) fun rows =>
 z5 (ws.getD ia 0) fun a =>
 z5 (ws.getD ib 0) fun b =>
 Nat.beq ws.length (Nat.add cap 1) && Nat.blt ia ws.length &&
 match code.testBit 0 with
 | false =>
  let r:=z88 rows 0
  let s:=z88 rows 8
  let t:=z88 rows 16
  let u:=z88 rows 24
  z94 mask goal ws a r s && z94 mask goal ws a t u && (s38 goal a r != s38 goal a t)
 | true =>
  let r:=z88 rows 0
  let t:=z88 rows 8
  Nat.blt ib ws.length && !Nat.beq a b && (e5 r goal != e5 t goal) &&
  z94 mask goal ws a r (z88 rows 16) && z94 mask goal ws b r (z88 rows 24) &&
  z94 mask goal ws a t (z88 rows 32) && z94 mask goal ws b t (z88 rows 40)
theorem d49 {z9 : g5 Nat} {mask goal cap ws code} (nd : ws.Nodup) (hw : g67 z9 mask goal cap ws code = true) : ∀ k,k <= cap -> ¬ x7 mask goal k ws.toFinset:=by
 intro k hk run
 let ia:=Nat.land (Nat.shiftRight code 1) 15
 let ib:=Nat.land (Nat.shiftRight code 5) 15
 let a:=ws.getD ia 0
 let b:=ws.getD ib 0
 have readMem {i : Nat} (h : Nat.blt i ws.length = true) : ws.getD i 0 ∈ ws.toFinset:=by
  have bound:=Nat.blt_eq.mp h
  rw [List.mem_toFinset,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  exact List.getElem_mem _
 unfold g67 at hw
 simp only [g0] at hw
 change ((Nat.beq ws.length (Nat.add cap 1) && Nat.blt ia ws.length) && _) = true at hw
 simp only [Bool.and_eq_true] at hw
 obtain ⟨⟨w14,hia⟩,hw⟩:=hw
 have hla:=Nat.beq_eq.mp w14
 have hsz:=g15 run
 have w13 : ws.toFinset.card = k + 1:=by
  rw [List.toFinset_card_of_nodup nd] at hsz ⊢
  simp only [nat_add_eq] at hla
  omega
 obtain ⟨phases,rectangles⟩:=d54 run w13
 have ha : a ∈ ws.toFinset:=readMem hia
 cases htag : code.testBit 0 with
 | false =>
  simp only [htag,Bool.and_eq_true,bne_iff_ne] at hw
  obtain ⟨⟨h1,h2⟩,conflict⟩:=hw
  obtain ⟨sign,phase⟩:=phases a ha
  exact conflict ((phase _ _ (m2 h1)).trans (phase _ _ (m2 h2)).symm)
 | true =>
  simp only [htag,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,bne_iff_ne] at hw
  obtain ⟨⟨⟨⟨⟨⟨hib,distinct⟩,goals⟩,pr⟩,qr⟩,pt⟩,qt⟩:=hw
  have ne : a ≠ b:=fun e => by
   change Nat.beq a b = false at distinct
   rw [Nat.beq_eq.mpr e] at distinct
   cases distinct
  exact rectangles a ha b (readMem hib) ne _ _ goals
   ⟨⟨_,m2 pr⟩,⟨_,m2 qr⟩,⟨_,m2 pt⟩,⟨_,m2 qt⟩⟩
theorem g40 {mask T k S} (h : x7 mask T k S) (roots : List z0) (a : z0) (sub : ∀ v ∈ S,v ∈ roots) (r s : r8) (hr : e5 r mask = true) (hs : e5 s mask = true) (diff : e5 r T ≠ e5 s T) (isolated : ∀ v ∈ roots,v ≠ a -> e5 r v = e5 s v) : a ∈ S:=by
 obtain ⟨v,hv,hd⟩:=n3 h hr hs diff
 by_cases veq : v = a
 · simpa [veq] using hv
 · exact False.elim (hd (isolated v (sub v hv) veq))
theorem d51 {mask : z0} (hm : z4 z6 mask) (hm0 : mask.testBit 0 = true) {roots : List z0} {p bank T} (hp : r4 mask T) (nT : r0 mask T = true) (nR : roots.all (r0 mask) = true) (h : f6 (roots.map (r3 mask)) p bank) (hit : g7 bank (r3 mask T)) : ∃ k S,k <= p /\ x7 mask T k S /\ ∀ a ∈ S,a ∈ roots:=by
 have hm':=z71 hm hm0 hit
 rw [g92 hm hp.1] at hm'
 unfold d20 at hm'
 have nT0 : T.testBit 0 = false:=by
  simp only [r0,Bool.and_eq_true,Bool.not_eq_true'] at nT; exact nT.2
 rw [t29 nT0] at hm'
 have mem:=hm'.resolve_right (fun hn => hn hp)
 obtain ⟨l,V,hl,hr,hs⟩:=d50 hm hm0 h (x7.stop hp) (by simpa using mem)
 refine ⟨l,V,by omega,hr, ?_⟩
 have e : (roots.map (r3 mask)).map (k7 mask) = roots:=by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id roots]
  apply List.map_congr_left
  intro a ha
  have hpa:=List.all_eq_true.mp nR a ha
  simp only [r0,Bool.and_eq_true,Nat.beq_eq] at hpa
  exact g92 hm hpa.1
 rw [e,t80 nR] at hs
 exact hs
theorem g89 {mask : z0} (hm : z4 z6 mask) (hm0 : mask.testBit 0 = true) {roots : List z0} {T L} (hp : r4 mask T) (nT : r0 mask T = true) (nR : roots.all (r0 mask) = true) (essential : ∀ a ∈ roots,d6 mask T roots a) (noRun : z56 mask T L roots.toFinset) : s0 mask roots T (L + 1):=by
 intro p bank h ha
 obtain ⟨k,S,hk,run,hs⟩:=d51 hm hm0 hp nT nR h ha
 have he : roots.toFinset = S:=by
  ext a
  rw [List.mem_toFinset]
  refine ⟨fun hm' => ?_,hs a⟩
  obtain ⟨r,s,hr,hs',hd,iso⟩:=essential _ hm'
  exact g40 run roots a hs r s hr hs' hd iso
 by_contra! small
 exact noRun k (by omega) (he.symm ▸ run)
theorem z95 {mask v : z0} (hm : z4 z6 mask) (hv : r4 mask v) : ¬t4 (r3 mask v):=by
 rintro ⟨b,h⟩
 cases b
 · apply hv.2.1
   apply w1 hm hv.1 (s5 mask)
   intro r
   by_cases hr : e5 r mask = true
   · exact (congrFun h ⟨r,hr⟩).trans (by simp [e5])
   · have hf : mask.testBit r.val = false:=by simpa [e5] using hr
     rw [e5,g9 hv.1 hf]; simp [e5]
 · apply hv.2.2
   apply w1 hm hv.1 (s8 mask)
   intro r
   by_cases hr : e5 r mask = true
   · exact (congrFun h ⟨r,hr⟩).trans hr.symm
   · have hf : mask.testBit r.val = false:=by simpa [e5] using hr
     rw [e5,g9 hv.1 hf,e5,hf]
def r34 (mask : z0) (raw : List z0) (T dom : z0) (L : Nat) : Prop :=
 ∃ (c39 : z0) (f : t1 c39 -> t1 mask) (roots : List z0),
  (∀ r,e5 (f r).1 dom = true) ∧
  (∀ a ∈ raw,g7 (roots.map (r3 c39)) (z8 f (r3 mask a))) ∧
  ¬t4 (z8 f (r3 mask T)) ∧
  ∀ p bank,f6 (roots.map (r3 c39)) p bank →
   g7 bank (z8 f (r3 mask T)) -> L <= p
def k1 {α : Type} : List z0 -> (List z0 -> α) -> α
 | [],k => k []
 | x :: xs,k => z5 x fun x => k1 xs fun xs => k (x :: xs)
theorem z76 {α : Type} (xs : List z0) (k : List z0 -> α) : k1 xs k = k xs:=by
 induction xs generalizing k with
 | nil => rfl
 | cons x xs ih => simp only [k1,g0,ih]
def r7 (f : r8 -> r8) (c39 : z0) : (n : Nat) -> n <= 256 -> List (Nat × Nat) -> List (Nat × Nat)
 | 0,_,acc => acc
 | n + 1,hn,acc =>
  cond (c39.testBit n)
   (z5 (f ⟨n,by omega⟩).val fun fv => r7 f c39 n (by omega) ((n,fv) :: acc))
   (r7 f c39 n (by omega) acc)
theorem g35 (f : r8 -> r8) (c39 : z0) : ∀ (n : Nat) (hn : n <= 256) (acc : List (Nat × Nat)),(∀ p ∈ acc, ∃ h : p.1 < 256,p.2 = (f ⟨p.1,h⟩).val) -> (∀ p ∈ r7 f c39 n hn acc, ∃ h : p.1 < 256,p.2 = (f ⟨p.1,h⟩).val) /\ (∀ x ∈ acc,x ∈ r7 f c39 n hn acc) /\ (∀ r : t1 c39,r.1.val < n -> (r.1.val,(f r.1).val) ∈ r7 f c39 n hn acc):=by
 intro n
 induction n with
 | zero =>
  intro hn acc w82
  exact ⟨w82,fun _ hx => hx,fun r hr => by omega⟩
 | succ n ih =>
  intro hn acc w82
  unfold r7
  cases hb : c39.testBit n with
  | false =>
   simp only [cond_false]
   obtain ⟨h1,h2,h3⟩:=ih (by omega) acc w82
   refine ⟨h1,h2,fun r hr => ?_⟩
   by_cases he : r.1.val = n
   · have hr2 : c39.testBit n = true:=he ▸ r.2
     rw [hr2] at hb; cases hb
   · exact h3 r (by omega)
  | true =>
   simp only [cond_true,g0]
   have w82' : ∀ p ∈ (n,(f ⟨n,by omega⟩).val) :: acc, ∃ h : p.1 < 256,p.2 = (f ⟨p.1,h⟩).val:=by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨by omega,rfl⟩
    · exact w82 p hp'
   obtain ⟨h1,h2,h3⟩:=ih (by omega) _ w82'
   refine ⟨h1,fun x hx => h2 x (List.mem_cons_of_mem _ hx),fun r hr => ?_⟩
   by_cases he : r.1.val = n
   · have hrf : r.1 = ⟨n,by omega⟩:=Fin.ext he
     have hpair : (r.1.val,(f r.1).val) = (n,(f ⟨n,by omega⟩).val):=by rw [hrf]
     rw [hpair]; exact h2 _ List.mem_cons_self
   · exact h3 r (by omega)
def z66 (mask T dom p19 : z0) (ps : List (Nat × Nat)) : Bool :=
 List.rec true (fun p _ ih =>
  cond (mask.testBit p.2)
   (cond (dom.testBit p.2)
    (cond (Bool.beq (T.testBit p.2) (p19.testBit p.1)) ih false)
    false)
   false) ps
theorem g62 (mask T dom p19 : z0) (ps : List (Nat × Nat)) (h : z66 mask T dom p19 ps = true) : ∀ p ∈ ps,mask.testBit p.2 = true /\ dom.testBit p.2 = true /\ T.testBit p.2 = p19.testBit p.1:=by
 induction ps with
 | nil => intro p hp; cases hp
 | cons q qs ih =>
  intro p hp
  change cond (mask.testBit q.2) (cond (dom.testBit q.2) (cond (Bool.beq (T.testBit q.2) (p19.testBit q.1)) (z66 mask T dom p19 qs) false) false) false = true at h
  cases hm : mask.testBit q.2 with
  | false => rw [hm] at h; cases h
  | true =>
   cases hd : dom.testBit q.2 with
   | false => rw [hm,hd] at h; cases h
   | true =>
    cases ht : Bool.beq (T.testBit q.2) (p19.testBit q.1) with
    | false => rw [hm,hd,ht] at h; cases h
    | true =>
     rw [hm,hd,ht] at h; simp only [cond_true] at h
     rcases List.mem_cons.mp hp with rfl | hp'
     · exact ⟨hm,hd,eq_of_beq ht⟩
     · exact ih h p hp'
def f7 (a : z0) (ps : List (Nat × Nat)) : z0 -> z0 :=
 List.rec (fun acc => acc)
  (fun p _ ih acc =>
   cond (a.testBit p.2)
    (z5 (Nat.lor acc (Nat.shiftLeft 1 p.1)) ih)
    (ih acc))
  ps
theorem g70 (a : z0) (ps : List (Nat × Nat)) (k : Nat) : ∀ acc : z0,(acc.testBit k = true \/ ∃ p ∈ ps,p.1 = k /\ a.testBit p.2 = true) -> (f7 a ps acc).testBit k = true:=by
 induction ps with
 | nil =>
  intro acc h
  rcases h with ha | ⟨_,hp,_⟩
  · exact ha
  · cases hp
 | cons q qs ih =>
  intro acc h
  change (cond (a.testBit q.2) (z5 (Nat.lor acc (Nat.shiftLeft 1 q.1)) (f7 a qs)) (f7 a qs acc)).testBit k = true
  cases hq : a.testBit q.2 with
  | true =>
   simp only [cond_true,g0]
   apply ih
   rcases h with ha | ⟨p,hp,hpk,hpa⟩
   · left; rw [nat_lor_eq,Nat.testBit_or,ha]; rfl
   · rcases List.mem_cons.mp hp with rfl | hp'
     · left; rw [nat_lor_eq,Nat.testBit_or,hpk,s3]; simp
     · right; exact ⟨p,hp',hpk,hpa⟩
  | false =>
   simp only [cond_false]
   apply ih
   rcases h with ha | ⟨p,hp,hpk,hpa⟩
   · exact Or.inl ha
   · rcases List.mem_cons.mp hp with rfl | hp'
     · rw [hq] at hpa; cases hpa
     · exact Or.inr ⟨p,hp',hpk,hpa⟩
theorem g41 (a : z0) (ps : List (Nat × Nat)) (k : Nat) : ∀ acc : z0,acc.testBit k = false -> (∀ p ∈ ps,p.1 = k -> a.testBit p.2 = false) -> (f7 a ps acc).testBit k = false:=by
 induction ps with
 | nil => intro acc ha _; exact ha
 | cons q qs ih =>
  intro acc ha w15
  change (cond (a.testBit q.2) (z5 (Nat.lor acc (Nat.shiftLeft 1 q.1)) (f7 a qs)) (f7 a qs acc)).testBit k = false
  cases hq : a.testBit q.2 with
  | false =>
   simp only [cond_false]
   exact ih acc ha (fun p hp => w15 p (List.mem_cons_of_mem _ hp))
  | true =>
   simp only [cond_true,g0]
   have hne : k ≠ q.1:=by
    intro he
    have:=w15 q List.mem_cons_self he.symm
    rw [hq] at this; cases this
   apply ih
   · rw [nat_lor_eq,Nat.testBit_or,ha,s3]; simp [hne]
   · exact fun p hp => w15 p (List.mem_cons_of_mem _ hp)
def u7 (z : z0) (ws : List z0) : Bool :=
 List.rec false (fun w _ ih => cond (Nat.beq w z) true ih) ws
theorem d17 (z : z0) (ws : List z0) : u7 z ws = true ↔ z ∈ ws:=by
 induction ws with
 | nil => simp [u7]
 | cons w ws ih =>
  change cond (Nat.beq w z) true (u7 z ws) = true ↔ _
  cases h : Nat.beq w z
  · have hne : z ≠ w:=fun e => by rw [Nat.beq_eq.mpr e.symm] at h; exact Bool.noConfusion h
    simp [ih,hne]
  · simp [Nat.beq_eq.mp h]
def z35 (dom : z0) (ps : List (Nat × Nat)) (roots : List z0) (raw : List z0) : Bool :=
 List.rec true (fun a _ ih =>
  cond (Nat.beq (Nat.land a dom) 0) ih
   (cond (Nat.beq (Nat.land a dom) dom) ih
    (z5 (f7 a ps 0) fun pa =>
     cond (u7 pa roots) ih false))) raw
theorem g61 (dom : z0) (ps : List (Nat × Nat)) (roots : List z0) (raw : List z0) (h : z35 dom ps roots raw = true) : ∀ a ∈ raw,Nat.land a dom = 0 \/ Nat.land a dom = dom \/ f7 a ps 0 ∈ roots:=by
 induction raw with
 | nil => intro a ha; cases ha
 | cons a as ih =>
  intro x hx
  change cond (Nat.beq (Nat.land a dom) 0) (z35 dom ps roots as)
   (cond (Nat.beq (Nat.land a dom) dom) (z35 dom ps roots as)
    (z5 (f7 a ps 0) fun pa => cond (u7 pa roots) (z35 dom ps roots as) false)) = true at h
  cases h0 : Nat.beq (Nat.land a dom) 0 with
  | true =>
   rw [h0] at h; simp only [cond_true] at h
   rcases List.mem_cons.mp hx with rfl | hx'
   · exact Or.inl (Nat.beq_eq.mp h0)
   · exact ih h x hx'
  | false =>
   rw [h0] at h; simp only [cond_false] at h
   cases h1 : Nat.beq (Nat.land a dom) dom with
   | true =>
    rw [h1] at h; simp only [cond_true] at h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inr (Or.inl (Nat.beq_eq.mp h1))
    · exact ih h x hx'
   | false =>
    rw [h1] at h; simp only [cond_false,g0] at h
    cases hm : u7 (f7 a ps 0) roots with
    | false => rw [hm] at h; cases h
    | true =>
     rw [hm] at h; simp only [cond_true] at h
     rcases List.mem_cons.mp hx with rfl | hx'
     · exact Or.inr (Or.inr ((d17 _ _).mp hm))
     · exact ih h x hx'
def z85 (f : r8 -> r8) (mask : z0) (raw : List z0) (T dom : z0) (c39 : z0) (roots : List z0) (p19 : z0) : Bool :=
 z5 mask fun mask =>
 z5 T fun T =>
 z5 dom fun dom =>
 z5 c39 fun c39 =>
 z5 p19 fun p19 =>
 k1 raw fun raw =>
 k1 roots fun roots =>
 w8 (r7 f c39 256 (Nat.le_refl 256) []) fun ps =>
  cond (z66 mask T dom p19 ps) (z35 dom ps roots raw) false
theorem z78 {f : r8 -> r8} {mask : z0} {raw : List z0} {T dom c39 : z0} {roots : List z0} {p19 : z0} {L : Nat} (p98 : z4 z6 c39) (p99 : r4 c39 p19) (hL : s0 c39 roots p19 L) (hc : z85 f mask raw T dom c39 roots p19 = true) : r34 mask raw T dom L:=by
 unfold z85 at hc
 simp only [g0,z76,k2] at hc
 cases hpr : z66 mask T dom p19 (r7 f c39 256 (Nat.le_refl 256) []) with
 | false => rw [hpr] at hc; cases hc
 | true =>
  rw [hpr] at hc; simp only [cond_true] at hc
  have w84:=g62 mask T dom p19 _ hpr
  have w11:=g61 dom _ roots raw hc
  obtain ⟨w85,_,w86⟩:=g35 f c39 256 (Nat.le_refl 256) [] (fun _ h => by cases h)
  have hmem (r : t1 c39) : (r.1.val,(f r.1).val) ∈ r7 f c39 256 (Nat.le_refl 256) [] :=
   w86 r r.1.isLt
  have hfM : ∀ r : t1 c39,e5 (f r.1) mask = true:=fun r => (w84 _ (hmem r)).1
  let g : t1 c39 -> t1 mask:=fun r => ⟨f r.1,hfM r⟩
  have w66 : ∀ r : t1 c39,e5 (g r).1 dom = true:=fun r => (w84 _ (hmem r)).2.1
  have w10 : z8 g (r3 mask T) = r3 c39 p19 :=
   funext fun r => (w84 _ (hmem r)).2.2
  refine ⟨c39,g,roots,w66, ?_,w10 ▸ z95 p98 p99,w10 ▸ hL⟩
  intro a ha
  rcases w11 a ha with hz | ho | hpb
  · exact Or.inr (Or.inl ⟨false,funext fun r => by
     have h1 : (Nat.land a dom).testBit (g r).1.val = false:=by rw [hz]; exact Nat.zero_testBit _
     have h2 : dom.testBit (g r).1.val = true:=w66 r
     rw [nat_land_eq,Nat.testBit_and,h2,Bool.and_true] at h1
     exact h1⟩)
  · exact Or.inr (Or.inl ⟨true,funext fun r => by
     have h1 : (Nat.land a dom).testBit (g r).1.val = true:=by rw [ho]; exact w66 r
     have h2 : dom.testBit (g r).1.val = true:=w66 r
     rw [nat_land_eq,Nat.testBit_and,h2,Bool.and_true] at h1
     exact h1⟩)
  · refine Or.inl (List.mem_map.mpr ⟨f7 a (r7 f c39 256 (Nat.le_refl 256) []) 0,hpb,funext fun r => ?_⟩)
    change (f7 a (r7 f c39 256 (Nat.le_refl 256) []) 0).testBit r.1.val = a.testBit (f r.1).val
    cases hbit : a.testBit (f r.1).val with
    | true =>
     exact g70 a _ r.1.val 0 (Or.inr ⟨(r.1.val,(f r.1).val),hmem r,rfl,hbit⟩)
    | false =>
     apply g41 a _ r.1.val 0 (Nat.zero_testBit _)
     intro p hp hp1
     obtain ⟨hlt,hp2⟩:=w85 p hp
     have c45 : (⟨p.1,hlt⟩ : r8) = r.1:=Fin.ext hp1
     rw [hp2,c45]; exact hbit
def z52 (mask T : z0) (roots : List z0) (a : z0) (r s : r8) : Bool :=
 e5 r mask && e5 s mask && (e5 r T != e5 s T) &&
  roots.all (fun w => Nat.beq w a || (e5 r w == e5 s w))
theorem g13 {mask T : z0} {roots : List z0} {a : z0} {r s : r8} (h : z52 mask T roots a r s = true) : d6 mask T roots a:=by
 simp only [z52,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,
  Nat.beq_eq,beq_iff_eq] at h
 exact ⟨r,s,h.1.1.1,h.1.1.2,h.1.2,fun w hw hne => (h.2 w hw).resolve_left hne⟩
def d15 (mask T : z0) (roots : List z0) (ps : List Nat) : Bool :=
 (List.zip roots ps).length == roots.length &&
 (List.zip roots ps).all (fun (a,x) =>
  z52 mask T roots a
   ⟨Nat.mod (Nat.div x 256) 256,Nat.mod_lt _ (by decide)⟩
   ⟨Nat.mod x 256,Nat.mod_lt _ (by decide)⟩)
theorem g4 {mask T : z0} {roots : List z0} {ps : List Nat} (h : d15 mask T roots ps = true) : ∀ a ∈ roots,d6 mask T roots a:=by
 simp only [d15,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
 obtain ⟨w14,w15⟩:=h
 intro a ha
 obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem ha
 have hi' : i < (List.zip roots ps).length:=by omega
 have hmem : (List.zip roots ps)[i] ∈ List.zip roots ps:=List.getElem_mem hi'
 have he:=w15 _ hmem
 simp only [List.getElem_zip] at he
 exact g13 he
def e4 (dom a : z0) : Bool :=
 z5 (Nat.land a dom) fun m =>
  match Nat.beq m 0 with | true => true | false => Nat.beq m dom
theorem z50 (dom a : z0) : e4 dom a = (Nat.beq (Nat.land a dom) 0 || Nat.beq (Nat.land a dom) dom):=by
 unfold e4
 rw [g0]
 cases Nat.beq (Nat.land a dom) 0 <;> rfl
theorem z42 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom a : z0} (w66 : ∀ r,e5 (f r).1 dom = true) (hz : Nat.land a dom = 0) : z8 f (r3 mask a) = fun _ => false:=by
 funext r
 have h1:=congrArg (fun x => x.testBit (f r).1.val) hz
 simp only [nat_land_eq,Nat.testBit_and,Nat.zero_testBit] at h1
 have hd : dom.testBit (f r).1.val = true:=w66 r
 rw [hd,Bool.and_true] at h1
 exact h1
theorem z69 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom a : z0} (w66 : ∀ r,e5 (f r).1 dom = true) (ho : Nat.land a dom = dom) : z8 f (r3 mask a) = fun _ => true:=by
 funext r
 have h1:=congrArg (fun x => x.testBit (f r).1.val) ho
 simp only [nat_land_eq,Nat.testBit_and] at h1
 have hd : dom.testBit (f r).1.val = true:=w66 r
 rw [hd,Bool.and_true] at h1
 exact h1
theorem g45 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom a b : z0} (w66 : ∀ r,e5 (f r).1 dom = true) (heq : Nat.land a dom = Nat.land b dom) : z8 f (r3 mask a) = z8 f (r3 mask b):=by
 funext r
 have h1:=congrArg (fun x => x.testBit (f r).1.val) heq
 simp only [nat_land_eq,Nat.testBit_and] at h1
 have hd : dom.testBit (f r).1.val = true:=w66 r
 rw [hd,Bool.and_true,Bool.and_true] at h1
 exact h1
theorem d98 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom a b : z0} (w66 : ∀ r,e5 (f r).1 dom = true) (heq : Nat.xor (Nat.land a dom) dom = Nat.land b dom) : inv (z8 f (r3 mask a)) = z8 f (r3 mask b):=by
 funext r
 have h1:=congrArg (fun x => x.testBit (f r).1.val) heq
 simp only [nat_xor_eq,nat_land_eq,Nat.testBit_xor,Nat.testBit_and] at h1
 have hd : dom.testBit (f r).1.val = true:=w66 r
 rw [hd,Bool.and_true,Bool.and_true] at h1
 simpa [inv,z8,r3,e5] using h1
theorem u1 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom : z0} (w66 : ∀ r,e5 (f r).1 dom = true) (ws : List z0) : ws.countP (e4 dom) <= d55 ((ws.map (r3 mask)).map (z8 f)):=by
 classical
 induction ws with
 | nil => simp [d55]
 | cons a ws ih =>
  simp only [List.countP_cons,List.map_cons,z74]
  cases hc : e4 dom a
  · simpa using ih.trans (Nat.le_add_left _ _)
  · rw [z50,Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at hc
    have hcon : t4 (z8 f (r3 mask a)):=by
     rcases hc with hz | ho
     · exact ⟨false,z42 w66 hz⟩
     · exact ⟨true,z69 w66 ho⟩
    simpa [z51,hcon,Nat.add_comm] using Nat.succ_le_succ ih
theorem t23 {mask : z0} (hm : z4 z6 mask) (hm0 : mask.testBit 0 = true) {raw : List z0} {T dom : z0} {L : Nat} (hp : r4 mask T) (nT : r0 mask T = true) (nR : raw.all (r0 mask) = true) (nd : raw.Nodup) (ess : ∀ a ∈ raw,d6 mask T raw a) (hsl : r34 mask raw T dom L) : s0 mask raw T (L + raw.countP (e4 dom)):=by
 intro p bank hr hit
 obtain ⟨k,S,hk,run,sub⟩:=d51 hm hm0 hp nT nR hr hit
 have he : raw.toFinset = S:=by
  ext a
  rw [List.mem_toFinset]
  refine ⟨fun h => ?_,sub a⟩
  obtain ⟨r,s,hrm,hsm,hd,iso⟩:=ess a h
  exact g40 run raw a sub r s hrm hsm hd iso
 obtain ⟨c39,f,roots,w66,w67,hnc,hlo⟩:=hsl
 have rrun:=g10 run raw nd he
 have psup : z67 (roots.map (r3 c39)) ((raw.map (r3 mask)).map (z8 f)):=by
  intro v hv
  obtain ⟨_,h1,rfl⟩:=List.mem_map.mp hv
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h1
  exact w67 a ha
 have pb:=y8 f rrun hnc f6.start psup hlo
 have cc:=u1 w66 raw
 omega
def g1 (z : z0) (ws : List z0) : Bool :=
 List.rec false (fun w _ ih => cond (Nat.beq w z) true ih) ws
theorem w9 (z : z0) (ws : List z0) : g1 z ws = true ↔ z ∈ ws:=by
 induction ws with
 | nil => simp [g1]
 | cons w ws ih =>
  change cond (Nat.beq w z) true (g1 z ws) = true ↔ _
  cases h : Nat.beq w z
  · have hne : z ≠ w:=fun e => by rw [Nat.beq_eq.mpr e.symm] at h; exact Bool.noConfusion h
    simp [ih,hne]
  · simp [Nat.beq_eq.mp h]
def w4 (dom : z0) (bank : List z0) (a : z0) : Bool :=
 z5 (Nat.land a dom) fun m =>
  match Nat.beq m 0 with
  | true => true
  | false =>
   match Nat.beq m dom with
   | true => true
   | false =>
    match g1 m bank with
    | true => true
    | false =>
     match Nat.beq (Nat.land dom 1) 1 with
     | true => false
     | false => z5 (Nat.xor m dom) fun mn => g1 mn bank
def t27 {mask c39 : z0} (f : t1 c39 -> t1 mask) (bank : List (d5 (t1 c39))) (ws : List z0) : Prop :=
 ∀ a ∈ ws,g7 bank (z8 f (r3 mask a))
theorem n1 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom a : z0} {bank : List (d5 (t1 c39))} {pool : List z0} (w66 : ∀ r,e5 (f r).1 dom = true) (p41 : ∀ v ∈ pool,z4 dom v /\ g7 bank (z8 f (r3 mask v))) (hc : w4 dom pool a = true) : g7 bank (z8 f (r3 mask a)):=by
 unfold w4 at hc
 rw [g0] at hc
 cases h0 : Nat.beq (Nat.land a dom) 0 with
 | true =>
  exact Or.inr (Or.inl ⟨false,z42 w66 (Nat.beq_eq.mp h0)⟩)
 | false =>
  rw [h0] at hc
  cases h1 : Nat.beq (Nat.land a dom) dom with
  | true =>
   exact Or.inr (Or.inl ⟨true,z69 w66 (Nat.beq_eq.mp h1)⟩)
  | false =>
   rw [h1] at hc
   cases h2 : g1 (Nat.land a dom) pool with
   | true =>
    have hm:=(w9 _ _).mp h2
    obtain ⟨md,av⟩:=p41 _ hm
    have heq : Nat.land a dom = Nat.land (Nat.land a dom) dom:=(md).symm
    exact g45 w66 heq ▸ av
   | false =>
    rw [h2] at hc
    cases hd0 : Nat.beq (Nat.land dom 1) 1 with
    | true => rw [hd0] at hc; cases hc
    | false =>
     rw [hd0,g0] at hc
     have hm:=(w9 _ _).mp hc
     obtain ⟨md,av⟩:=p41 _ hm
     have heq : Nat.xor (Nat.land a dom) dom = Nat.land (Nat.xor (Nat.land a dom) dom) dom:=md.symm
     have w70:=d98 w66 heq
     have hav:=z40 (w70 ▸ av)
     rwa [d45'] at hav
structure e6 where
 dom : z0
 bound : Nat
 stock : List z0
def t8 (mask : z0) (raw : List z0) (T : z0) (c : e6) : Prop :=
 r34 mask raw T c.dom c.bound ∧
 ∀ v ∈ c.stock,z4 c.dom v /\ ∃ a ∈ raw,Nat.land a c.dom = v
def f72 (raw : List z0) (dom : z0) (bound : Nat) : e6 :=
 ⟨dom,bound,(raw.map (fun a => Nat.land a dom)).filter (fun v => !Nat.beq v 0 && !Nat.beq v dom)⟩
structure n2 where
 dom : z0
 bound : Nat
 paid : Nat
 bank : List z0
 wsConstMask : Nat
 wsConstCnt : Nat
def z79 (mask : z0) (raw : List z0) (T : z0) (ws : List z0) (p : n2) : Prop :=
 ∃ (c39 : z0) (f : t1 c39 -> t1 mask) (roots : List z0)
  (bank : List (d5 (t1 c39))),
  (∀ r,e5 (f r).1 p.dom = true) ∧
  ¬t4 (z8 f (r3 mask T)) ∧
  (∀ q bs,f6 (roots.map (r3 c39)) q bs -> g7 bs (z8 f (r3 mask T)) -> p.bound <= q) ∧
  f6 (roots.map (r3 c39)) p.paid bank ∧
  (∀ v ∈ p.bank,z4 p.dom v /\ g7 bank (z8 f (r3 mask v))) ∧
  t27 f bank ws ∧
  (∀ i < ws.length,(Nat.mod (Nat.div p.wsConstMask (Nat.shiftLeft 1 i)) 2 == 1) = e4 p.dom (ws.getD i 0)) ∧
  p.wsConstCnt = ws.countP (e4 p.dom)
def z60 (dom : z0) (bank : List z0) (w a b : z0) : Bool :=
 match w4 dom bank a with
 | false => false
 | true =>
  match w4 dom bank b with
  | false => false
  | true =>
   z5 (Nat.land w dom) fun mw =>
    z5 (Nat.land a dom) fun ma =>
     z5 (Nat.land b dom) fun mb =>
      match Nat.beq mw (Nat.land ma mb) with
      | true => true
      | false =>
       match Nat.beq mw (Nat.lor ma mb) with
       | true => true
       | false =>
        match Nat.beq mw (Nat.land ma (Nat.xor dom mb)) with
        | true => true
        | false =>
         match Nat.beq mw (Nat.land (Nat.xor dom ma) mb) with
         | true => true
         | false =>
          match Nat.beq (Nat.xor mw dom) (Nat.land ma mb) with
          | true => true
          | false =>
           match Nat.beq (Nat.xor mw dom) (Nat.lor ma mb) with
           | true => true
           | false =>
            match Nat.beq (Nat.xor mw dom) (Nat.land ma (Nat.xor dom mb)) with
            | true => true
            | false =>
             Nat.beq (Nat.xor mw dom) (Nat.land (Nat.xor dom ma) mb)
theorem g39 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom w a b : z0} {roots : List (d5 (t1 c39))} {p : Nat} {bank : List (d5 (t1 c39))} {pool : List z0} (w66 : ∀ r,e5 (f r).1 dom = true) (hr : f6 roots p bank) (p41 : ∀ v ∈ pool,z4 dom v /\ g7 bank (z8 f (r3 mask v))) (hg : z60 dom pool w a b = true) : ∃ next,f6 roots (p + 1) next /\ ∀ v ∈ (Nat.land w dom) :: pool,z4 dom v /\ g7 next (z8 f (r3 mask v)):=by
 unfold z60 at hg
 cases ha : w4 dom pool a with
 | false => simp [ha] at hg
 | true =>
  rw [ha] at hg
  cases hb : w4 dom pool b with
  | false => simp [hb] at hg
  | true =>
   rw [hb,g0,g0,g0] at hg
   have hva:=n1 w66 p41 ha
   have hvb:=n1 w66 p41 hb
   have mkGate (d : Nat) (hd : d < 4) (flip : Bool)
    (heq : (if flip then Nat.xor (Nat.land w dom) dom else Nat.land w dom) = d1 dom d (Nat.land a dom) (Nat.land b dom)) :
    ∃ next,f6 roots (p + 1) next ∧
     ∀ v ∈ (Nat.land w dom) :: pool,z4 dom v /\ g7 next (z8 f (r3 mask v)):=by
    obtain ⟨op,x,y,e,hx,hy,_,_⟩:=g33 hd hva hvb
    refine ⟨e3 op x y :: bank,f6.two op hr hx hy, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hmem
    · refine ⟨k5 (s8 dom), ?_⟩
      have hfn : (if flip then inv (z8 f (r3 mask (Nat.land w dom))) else z8 f (r3 mask (Nat.land w dom))) =
       y7 d (z8 f (r3 mask a)) (z8 f (r3 mask b)):=by
       funext r
       have hbit:=congrArg (fun t => t.testBit (f r).1.val) heq
       have hdr : dom.testBit (f r).1.val = true:=w66 r
       have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
       cases flip <;> rcases h4 with rfl | rfl | rfl | rfl <;>
        simp only [ite_true,ite_false,Bool.false_eq_true,d1,y7,e3,inv,z8,r3,e5,
         nat_land_eq,nat_lor_eq,nat_xor_eq,
         Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,hdr,Bool.and_true,
         show (1 = 0) = False by decide,show (2 = 0) = False by decide,show (3 = 0) = False by decide,
         show (2 = 1) = False by decide,show (3 = 1) = False by decide,show (3 = 2) = False by decide] at hbit ⊢ <;>
        cases hw : w.testBit (f r).1.val <;> cases ha' : a.testBit (f r).1.val <;> cases hb' : b.testBit (f r).1.val <;>
        simp only [hw,ha',hb',Bool.and_true,Bool.and_false,Bool.true_and,Bool.false_and,
         Bool.or_true,Bool.or_false,Bool.true_or,Bool.false_or,Bool.xor_true,Bool.xor_false,
         Bool.not_true,Bool.not_false] at hbit ⊢ <;> exact hbit
      rw [e] at hfn
      cases flip
      · simp only [Bool.false_eq_true,ite_false] at hfn
        rw [hfn]; exact Or.inl (by simp)
      · simp only [ite_true] at hfn
        have h1 : g7 (e3 op x y :: bank) (inv (z8 f (r3 mask (Nat.land w dom)))):=by
         rw [hfn]; exact Or.inl (by simp)
        have h2:=z40 h1
        rwa [d45'] at h2
    · obtain ⟨md,av⟩:=p41 v hmem
      exact ⟨md,z55 _ av⟩
   cases h0 : Nat.beq (Nat.land w dom) (Nat.land (Nat.land a dom) (Nat.land b dom))
   · rw [h0] at hg
     cases h1 : Nat.beq (Nat.land w dom) (Nat.lor (Nat.land a dom) (Nat.land b dom))
     · rw [h1] at hg
       cases h2 : Nat.beq (Nat.land w dom) (Nat.land (Nat.land a dom) (Nat.xor dom (Nat.land b dom)))
       · rw [h2] at hg
         cases h3 : Nat.beq (Nat.land w dom) (Nat.land (Nat.xor dom (Nat.land a dom)) (Nat.land b dom))
         · rw [h3] at hg
           cases h4 : Nat.beq (Nat.xor (Nat.land w dom) dom) (Nat.land (Nat.land a dom) (Nat.land b dom))
           · rw [h4] at hg
             cases h5 : Nat.beq (Nat.xor (Nat.land w dom) dom) (Nat.lor (Nat.land a dom) (Nat.land b dom))
             · rw [h5] at hg
               cases h6 : Nat.beq (Nat.xor (Nat.land w dom) dom) (Nat.land (Nat.land a dom) (Nat.xor dom (Nat.land b dom)))
               · rw [h6] at hg
                 exact mkGate 3 (by omega) true (Nat.beq_eq.mp hg)
               · exact mkGate 2 (by omega) true (Nat.beq_eq.mp h6)
             · exact mkGate 1 (by omega) true (Nat.beq_eq.mp h5)
           · exact mkGate 0 (by omega) true (Nat.beq_eq.mp h4)
         · exact mkGate 3 (by omega) false (Nat.beq_eq.mp h3)
       · exact mkGate 2 (by omega) false (Nat.beq_eq.mp h2)
     · exact mkGate 1 (by omega) false (Nat.beq_eq.mp h1)
   · exact mkGate 0 (by omega) false (Nat.beq_eq.mp h0)
abbrev c7:=z0 × z0 × z0
def g63 (dom : z0) (stock w32 : List z0) (w : z0) : List z0 :=
 z5 (Nat.land w dom) fun m =>
  match Nat.beq m 0 with
  | true => w32
  | false =>
   match Nat.beq m dom with
   | true => w32
   | false =>
    match g1 m stock with
    | true => w32
    | false =>
     match g1 m w32 with
     | true => w32
     | false =>
      match Nat.beq (Nat.land dom 1) 1 with
      | true => m :: w32
      | false =>
       z5 (Nat.xor m dom) fun mn =>
        match g1 mn stock with
        | true => w32
        | false =>
         match g1 mn w32 with
         | true => w32
         | false => m :: w32
def g73 (dom : z0) (stock : List z0) : List z0 -> List z0 -> List z0
 | [],acc => acc
 | w :: ws,acc => g73 dom stock ws (g63 dom stock acc w)
def g74 (dom : z0) (stock : List z0) : List c7 -> List z0 -> List z0
 | [],acc => acc
 | (w,a,b) :: hs,acc =>
  z5 (Nat.land w dom) fun m =>
   let acc':=match g1 m acc with
    | true => g63 dom stock (g63 dom stock acc a) b
    | false =>
     match Nat.beq (Nat.land dom 1) 1 with
     | true => acc
     | false =>
      z5 (Nat.xor m dom) fun mn =>
       match g1 mn acc with
       | true => g63 dom stock (g63 dom stock acc a) b
       | false => acc
   g74 dom stock hs acc'
def y4 (dom : z0) (w32 : List z0) : List c7 -> Nat -> List z0 -> Nat × List z0
 | [],paid,bank => (paid,bank)
 | (w,a,b) :: hs,paid,bank =>
  z5 (Nat.land w dom) fun m =>
   let want:=match g1 m w32 with
    | true => true
    | false =>
     match Nat.beq (Nat.land dom 1) 1 with
     | true => false
     | false => z5 (Nat.xor m dom) fun mn => g1 mn w32
   match want with
   | false => y4 dom w32 hs paid bank
   | true =>
    match w4 dom bank w with
    | true => y4 dom w32 hs paid bank
    | false =>
     match z60 dom bank w a b with
     | false => y4 dom w32 hs paid bank
     | true => z5 (Nat.add paid 1) fun p' => y4 dom w32 hs p' (m :: bank)
theorem g69 {mask c39 : z0} {f : t1 c39 -> t1 mask} {dom : z0} {w32 : List z0} {roots : List (d5 (t1 c39))} (w66 : ∀ r,e5 (f r).1 dom = true) (hs : List c7) : ∀ {paid0 : Nat} {bank0 : List (d5 (t1 c39))} {pool0 : List z0},f6 roots paid0 bank0 -> (∀ v ∈ pool0,z4 dom v /\ g7 bank0 (z8 f (r3 mask v))) -> ∃ p59,f6 roots (y4 dom w32 hs paid0 pool0).1 p59 /\ ∀ v ∈ (y4 dom w32 hs paid0 pool0).2,z4 dom v /\ g7 p59 (z8 f (r3 mask v)):=by
 induction hs with
 | nil => intro paid0 bank0 pool0 hr hp; exact ⟨bank0,hr,hp⟩
 | cons st hs ih =>
  obtain ⟨w,a,b⟩:=st
  intro paid0 bank0 pool0 hr hp
  simp only [y4,g0]
  split
  · exact ih hr hp
  · split
    · exact ih hr hp
    · cases hg : z60 dom pool0 w a b with
      | false => exact ih hr hp
      | true =>
       obtain ⟨next,hr',hp'⟩:=g39 w66 hr hp hg
       exact ih hr' hp'
def w7 (dom : z0) : List z0 -> Nat -> Nat -> Nat -> Nat × Nat
 | [],_,cm,cnt => (cm,cnt)
 | w :: ws,idx,cm,cnt =>
  match e4 dom w with
  | false => w7 dom ws (Nat.add idx 1) cm cnt
  | true =>
   z5 (Nat.lor cm (Nat.shiftLeft 1 idx)) fun cm' =>
    z5 (Nat.add cnt 1) fun cnt' =>
     w7 dom ws (Nat.add idx 1) cm' cnt'
theorem z53 (dom : z0) : ∀ (l : List z0) (i0 c0 n0 k : Nat),k < i0 -> ((w7 dom l i0 c0 n0).1).testBit k = c0.testBit k:=by
 intro l
 induction l with
 | nil => intro i0 c0 n0 k _; rfl
 | cons u us ihu =>
  intro i0 c0 n0 k hk
  simp only [w7]
  cases e4 dom u
  · exact ihu (i0 + 1) c0 n0 k (by omega)
  · simp only [g0,nat_add_eq]
    rw [ihu (i0 + 1) _ _ k (by omega)]
    have hne : k ≠ i0:=by omega
    have htb : (Nat.shiftLeft 1 i0).testBit k = false:=by rw [s3]; simp [hne]
    rw [nat_lor_eq,Nat.testBit_or,htb,Bool.or_false]
theorem r1 (x k : Nat) : (Nat.mod (Nat.div x (Nat.shiftLeft 1 k)) 2 == 1) = x.testBit k:=by
 simp only [nat_mod_eq,nat_div_eq,nat_shl_eq]
 rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_eq_decide_div_mod_eq]
 cases h : x / 2 ^ k % 2 == 1 <;> simp_all
theorem g19 (dom : z0) (ws : List z0) : ∀ (idx cm cnt : Nat),(∀ j ≥ idx,Nat.mod (Nat.div cm (Nat.shiftLeft 1 j)) 2 = 0) -> (let res:=w7 dom ws idx cm cnt
 (∀ j < ws.length,(Nat.mod (Nat.div res.1 (Nat.shiftLeft 1 (idx + j))) 2 == 1) = e4 dom (ws.getD j 0)) ∧
 res.2 = cnt + ws.countP (e4 dom)):=by
 induction ws with
 | nil =>
  intro idx cm cnt _
  exact ⟨fun j hj => by simp at hj,by simp [w7]⟩
 | cons w ws ih =>
  intro idx cm cnt hhi
  simp only [w7]
  cases hc : e4 dom w with
  | false =>
   have hhi' : ∀ j ≥ idx + 1,Nat.mod (Nat.div cm (Nat.shiftLeft 1 j)) 2 = 0:=fun j hj => hhi j (by omega)
   obtain ⟨p94,p95⟩:=ih (idx + 1) cm cnt hhi'
   refine ⟨fun j hj => ?_, ?_⟩
   · cases j with
     | zero =>
      simp only [Nat.add_zero,List.getD_cons_zero,hc,nat_add_eq]
      rw [r1,z53 dom ws (idx + 1) cm cnt idx (by omega)]
      have h0:=hhi idx (Nat.le_refl _)
      have hmt:=r1 cm idx
      rw [h0] at hmt
      exact hmt.symm
     | succ j' =>
      have p48 : idx + (j' + 1) = (idx + 1) + j':=by omega
      rw [p48]
      exact p94 j' (by simp at hj; omega)
   · simp only [List.countP_cons,hc,Bool.false_eq_true,ite_false,nat_add_eq]
     exact p95
  | true =>
   simp only [g0]
   let cm':=Nat.lor cm (Nat.shiftLeft 1 idx)
   have p96' : ∀ k,cm'.testBit k = (cm.testBit k || decide (k = idx)):=by
    intro k
    rw [show cm' = Nat.lor cm (Nat.shiftLeft 1 idx) from rfl,nat_lor_eq,Nat.testBit_or,s3]
   have hhi' : ∀ j ≥ idx + 1,Nat.mod (Nat.div cm' (Nat.shiftLeft 1 j)) 2 = 0:=by
    intro j hj
    have h0:=hhi j (by omega)
    have ht0 : cm.testBit j = false:=by
     have:=r1 cm j; rw [h0] at this; exact this.symm
    have ht1 : cm'.testBit j = false:=by
     rw [p96',ht0]; simp [show j ≠ idx by omega]
    have hmt:=r1 cm' j
    rw [ht1] at hmt
    simp only [nat_mod_eq,nat_div_eq,nat_shl_eq] at hmt ⊢
    have hlt : cm' / (1 <<< j) % 2 < 2:=Nat.mod_lt _ (by omega)
    have hne : cm' / (1 <<< j) % 2 ≠ 1:=by
     intro he; rw [he] at hmt; exact Bool.noConfusion hmt
    omega
   obtain ⟨p94,p95⟩:=ih (idx + 1) cm' (cnt + 1) hhi'
   refine ⟨fun j hj => ?_, ?_⟩
   · cases j with
     | zero =>
      simp only [Nat.add_zero,List.getD_cons_zero,hc,nat_add_eq]
      rw [r1,z53 dom ws (idx + 1) cm' (cnt + 1) idx (by omega),p96']
      simp
     | succ j' =>
      have p48 : idx + (j' + 1) = (idx + 1) + j':=by omega
      rw [p48]
      exact p94 j' (by simp at hj; omega)
   · simp only [List.countP_cons,hc,ite_true,nat_add_eq]
     rw [p95]; omega
def u9 (c : e6) (ws : List z0) (w36 : List c7) : Option n2 :=
 let w32:=g74 c.dom c.stock w36 (g73 c.dom c.stock ws [])
 let (paid,bank):=y4 c.dom w32 w36.reverse 0 c.stock
 match ws.all (w4 c.dom bank) with
 | false => none
 | true =>
  let (cm,cnt):=w7 c.dom ws 0 0 0
  some ⟨c.dom,c.bound,paid,bank,cm,cnt⟩
theorem z97 {mask : z0} {raw : List z0} {T : z0} {c : e6} (hc : t8 mask raw T c) {ws : List z0} {w36 : List c7} {mp : n2} (hm : u9 c ws w36 = some mp) : z79 mask raw T ws mp:=by
 obtain ⟨⟨c39,f,roots,w66,w67,hnc,hlo⟩,p39⟩:=hc
 have p93 : ∀ v ∈ c.stock,z4 c.dom v /\ g7 (roots.map (r3 c39)) (z8 f (r3 mask v)):=by
  intro v hv
  obtain ⟨md,a,ha,rfl⟩:=p39 v hv
  refine ⟨md, ?_⟩
  have heq : Nat.land (Nat.land a c.dom) c.dom = Nat.land a c.dom:=md
  exact g45 w66 heq ▸ w67 a ha
 unfold u9 at hm
 dsimp only at hm
 cases w15 : ws.all (w4 c.dom (y4 c.dom (g74 c.dom c.stock w36 (g73 c.dom c.stock ws [])) w36.reverse 0 c.stock).2) with
 | false => simp [w15] at hm
 | true =>
  rw [w15] at hm
  injection hm with hmp
  subst hmp
  obtain ⟨p59,p38,p40⟩:=g69 w66 w36.reverse f6.start p93
  obtain ⟨p94,p95⟩:=g19 c.dom ws 0 0 0 (fun j _ => by simp [nat_mod_eq,nat_div_eq])
  refine ⟨c39,f,roots,p59,w66,hnc,hlo,p38,p40, ?_, ?_, ?_⟩
  · intro w hw
    exact n1 w66 p40 (List.all_eq_true.mp w15 w hw)
  · intro i hi
    simpa using p94 i hi
  · simpa using p95
def n5 (p : n2) (z90 : Nat) (w38 w39 : Nat) (ka kb : Bool) (z : z0) : Bool :=
 z5 (Nat.land z p.dom) fun mz =>
  let flatZ:=match Nat.beq mz 0 with | true => true | false => Nat.beq mz p.dom
  let extra:=match flatZ with
   | true => 0
   | false =>
    match g1 mz p.bank with
    | true => 0
    | false =>
     match Nat.beq (Nat.land p.dom 1) 1 with
     | true => 1
     | false =>
      match g1 (Nat.xor mz p.dom) p.bank with
      | true => 0
      | false => 1
  let dropA:=match ka with
   | true => 0
   | false => Nat.mod (Nat.div p.wsConstMask (Nat.shiftLeft 1 w38)) 2
  let dropB:=match kb with
   | true => 0
   | false => Nat.mod (Nat.div p.wsConstMask (Nat.shiftLeft 1 w39)) 2
  let addZ:=match flatZ with | true => 1 | false => 0
  Nat.blt (Nat.add (Nat.add z90 p.paid) extra)
   (Nat.add p.bound (Nat.add (Nat.sub (Nat.sub p.wsConstCnt dropA) dropB) addZ))
theorem z77 {α : Type} [DecidableEq α] (p : α -> Bool) (ws : List α) (hnd : ws.Nodup) (a b : α) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) (ka kb : Bool) : (s4 ka a (s4 kb b ((ws.erase a).erase b))).countP p = ws.countP p - (if ka then 0 else if p a then 1 else 0) - (if kb then 0 else if p b then 1 else 0):=by
 have hb' : b ∈ ws.erase a:=(List.mem_erase_of_ne hab.symm).mpr hb
 have h1 : ws.countP p = (if p a then 1 else 0) + (ws.erase a).countP p:=by
  have hp:=List.perm_cons_erase ha
  rw [hp.countP_eq,List.countP_cons]
  cases p a <;> omega
 have h2 : (ws.erase a).countP p = (if p b then 1 else 0) + ((ws.erase a).erase b).countP p:=by
  have hp:=List.perm_cons_erase hb'
  rw [hp.countP_eq,List.countP_cons]
  cases p b <;> omega
 cases ka <;> cases kb <;> cases hpa : p a <;> cases hpb : p b <;>
  simp only [s4,List.countP_cons,hpa,hpb,ite_true,ite_false,Bool.false_eq_true] at h1 h2 ⊢ <;> omega
theorem g38 {mask : z0} {raw : List z0} {T : z0} {ws : List z0} {p : n2} (vp : z79 mask raw T ws p) {w35 : Nat} (hnd : ws.Nodup) (hcut : Nat.blt (Nat.add w35 p.paid) (Nat.add p.bound p.wsConstCnt) = true) : z56 mask T w35 ws.toFinset:=by
 intro k hk run
 obtain ⟨c39,f,roots,bank,w66,hnc,hlo,p38,_,w67,_,p95⟩:=vp
 have rrun:=g10 run ws hnd rfl
 have psup : z67 bank ((ws.map (r3 mask)).map (z8 f)):=by
  intro v hv
  obtain ⟨_,h1,rfl⟩:=List.mem_map.mp hv
  obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h1
  exact w67 w hw
 have pb:=y8 f rrun hnc p38 psup hlo
 have cc:=u1 w66 ws
 have hlt : w35 + p.paid < p.bound + p.wsConstCnt:=by
  simpa [nat_add_eq] using Nat.blt_eq.mp hcut
 omega
theorem g17 {mask : z0} {raw : List z0} {T : z0} {ws : List z0} {p : n2} (vp : z79 mask raw T ws p) {z90 w38 w39 d : Nat} {ka kb : Bool} (hnd : ws.Nodup) (ha : w38 < ws.length) (hb : w39 < ws.length) (hab : w38 < w39) (hd : d < 4) (p42 : ∀ w ∈ ws,z4 mask w) (p43 : d1 mask d (ws.getD w38 0) (ws.getD w39 0) ∉ ws) (hcut : n5 p z90 w38 w39 ka kb (d1 mask d (ws.getD w38 0) (ws.getD w39 0)) = true) : let a:=ws.getD w38 0
 let b:=ws.getD w39 0
 let z:=d1 mask d a b
 let child:=z :: s4 ka a (s4 kb b ((ws.erase a).erase b))
 z56 mask T z90 child.toFinset:=by
 intro a b z child k hk run
 obtain ⟨c39,f,roots,bank,w66,hnc,hlo,p38,p40,w67,hcm,p95⟩:=vp
 have ham : a ∈ ws:=by
  have : ws.getD w38 0 = ws[w38]:=by simp [List.getD_eq_getElem?_getD,ha]
  rw [show a = ws[w38] from this]; exact List.getElem_mem ha
 have hbm : b ∈ ws:=by
  have : ws.getD w39 0 = ws[w39]:=by simp [List.getD_eq_getElem?_getD,hb]
  rw [show b = ws[w39] from this]; exact List.getElem_mem hb
 have hne : a ≠ b:=by
  have ea : a = ws[w38]:=by simp [a,List.getD_eq_getElem?_getD,ha]
  have eb : b = ws[w39]:=by simp [b,List.getD_eq_getElem?_getD,hb]
  rw [ea,eb]
  intro eq
  exact Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hnd).mp eq)
 have w87 : child.Nodup:=by
  let rest:=(ws.erase a).erase b
  have hrnd : rest.Nodup:=(hnd.erase a).erase b
  have har : a ∉ rest:=fun h => hnd.not_mem_erase (List.mem_of_mem_erase h)
  have hbr : b ∉ rest:=(hnd.erase a).not_mem_erase
  have hamid : a ∉ s4 kb b rest:=by cases kb <;> simp [s4,har,hne]
  have p43' : z ∉ ws:=p43
  refine List.nodup_cons.mpr ⟨?_,z22 ka a _ (z22 kb b _ hrnd hbr) hamid⟩
  intro hm
  rcases r9 hm with hza | hm
  · exact p43' (by rw [hza]; exact ham)
  rcases r9 hm with hzb | hm
  · exact p43' (by rw [hzb]; exact hbm)
  · exact p43' (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
 have w88 : child.countP (e4 p.dom) =
  ws.countP (e4 p.dom) -
   (if ka then 0 else if e4 p.dom a then 1 else 0) -
   (if kb then 0 else if e4 p.dom b then 1 else 0) +
   (if e4 p.dom z then 1 else 0):=by
  simp only [child,List.countP_cons,z77 (e4 p.dom) ws hnd a b ham hbm hne ka kb]
 have hbitA : Nat.mod (Nat.div p.wsConstMask (Nat.shiftLeft 1 w38)) 2 = if e4 p.dom a then 1 else 0:=by
  have h:=hcm w38 ha
  simp only [nat_mod_eq,nat_div_eq,nat_shl_eq] at h ⊢
  have hlt : p.wsConstMask / (1 <<< w38) % 2 < 2:=Nat.mod_lt _ (by omega)
  cases hca : e4 p.dom a
  · rw [hca] at h; simp only [beq_eq_false_iff_ne] at h; simp; omega
  · rw [hca] at h; simp [beq_iff_eq.mp h]
 have hbitB : Nat.mod (Nat.div p.wsConstMask (Nat.shiftLeft 1 w39)) 2 = if e4 p.dom b then 1 else 0:=by
  have h:=hcm w39 hb
  simp only [nat_mod_eq,nat_div_eq,nat_shl_eq] at h ⊢
  have hlt : p.wsConstMask / (1 <<< w39) % 2 < 2:=Nat.mod_lt _ (by omega)
  cases hcb : e4 p.dom b
  · rw [hcb] at h; simp only [beq_eq_false_iff_ne] at h; simp; omega
  · rw [hcb] at h; simp [beq_iff_eq.mp h]
 have hflatZ_eq : (match Nat.beq (Nat.land z p.dom) 0 with | true => true | false => Nat.beq (Nat.land z p.dom) p.dom) = e4 p.dom z:=by
  rw [z50]; cases Nat.beq (Nat.land z p.dom) 0 <;> rfl
 have hextra_eq : (match (match Nat.beq (Nat.land z p.dom) 0 with | true => true | false => Nat.beq (Nat.land z p.dom) p.dom) with
  | true => 0
  | false => match g1 (Nat.land z p.dom) p.bank with
   | true => 0
   | false => match Nat.beq (Nat.land p.dom 1) 1 with
    | true => 1
    | false => match g1 (Nat.xor (Nat.land z p.dom) p.dom) p.bank with | true => 0 | false => 1) =
  if w4 p.dom p.bank z then 0 else 1:=by
  unfold w4; simp only [g0]
  cases Nat.beq (Nat.land z p.dom) 0 <;> cases Nat.beq (Nat.land z p.dom) p.dom <;>
   cases g1 (Nat.land z p.dom) p.bank <;> cases Nat.beq (Nat.land p.dom 1) 1 <;>
   cases g1 (Nat.xor (Nat.land z p.dom) p.dom) p.bank <;> rfl
 unfold n5 at hcut
 dsimp only at hcut
 rw [g0] at hcut
 change Nat.blt (Nat.add (Nat.add z90 p.paid) _) _ = true at hcut
 rw [hextra_eq,hflatZ_eq,hbitA,hbitB,p95] at hcut
 have hlt_cut : z90 + p.paid + (if w4 p.dom p.bank z then 0 else 1) < p.bound + child.countP (e4 p.dom):=by
  have h1:=Nat.blt_eq.mp hcut
  rw [w88]
  cases ka <;> cases kb <;> cases hz : e4 p.dom z <;> simp only [hz,ite_true,ite_false,Bool.false_eq_true,nat_add_eq,nat_sub_eq] at h1 ⊢ <;> omega
 have w93 : ∀ w ∈ s4 ka a (s4 kb b ((ws.erase a).erase b)),w ∈ ws:=by
  intro w hw
  rcases r9 hw with rfl | hw
  · exact ham
  rcases r9 hw with rfl | hw
  · exact hbm
  · exact List.mem_of_mem_erase (List.mem_of_mem_erase hw)
 have rrun:=g10 run child w87 rfl
 have hcc:=u1 w66 child
 cases w95 : w4 p.dom p.bank z with
 | true =>
  simp only [w95,ite_true] at hlt_cut
  have w96 : z67 bank ((child.map (r3 mask)).map (z8 f)):=by
   intro v hv
   obtain ⟨_,h1,rfl⟩:=List.mem_map.mp hv
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h1
   rcases List.mem_cons.mp hw with rfl | hw'
   · exact n1 w66 p40 w95
   · exact w67 w (w93 w hw')
  have pb:=y8 f rrun hnc p38 w96 hlo
  omega
 | false =>
  simp only [w95,Bool.false_eq_true,ite_false] at hlt_cut
  obtain ⟨op,x,y,e,hx,hy,_,_⟩:=g33 hd (w67 a ham) (w67 b hbm)
  let bank':=e3 op x y :: bank
  have p38' : f6 (roots.map (r3 c39)) (p.paid + 1) bank':=f6.two op p38 hx hy
  have w96 : z67 bank' ((child.map (r3 mask)).map (z8 f)):=by
   intro v hv
   obtain ⟨_,h1,rfl⟩:=List.mem_map.mp hv
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h1
   rcases List.mem_cons.mp hw with rfl | hw'
   · change g7 bank' (z8 f (r3 mask (d1 mask d a b)))
     rw [g28 hd (p42 a ham) (p42 b hbm),z68,e]
     exact Or.inl (by simp [bank'])
   · exact z55 _ (w67 w (w93 w hw'))
  have pb:=y8 f rrun hnc p38' w96 hlo
  omega
structure g3 where
 val : z0
 pos : Nat
 neg : Nat
 sep : Nat
def u8 (idx : Nat) : List r8 -> z0 -> Nat -> Nat
 | [],_,acc => acc
 | r :: rs,w,acc =>
  z5 (if e5 r w then Nat.lor acc (Nat.shiftLeft 1 idx) else acc) fun acc' =>
   u8 (idx + 1) rs w acc'
def g42 (rows : List r8) (w : z0) : Nat:=u8 0 rows w 0
def m3 (mask T : z0) (p : r8 × r8) : Bool :=
 e5 p.1 mask && e5 p.2 mask && e5 p.1 T && !e5 p.2 T
def m1 (pairs : List (r8 × r8)) (w : g3) : Bool :=
 Nat.beq w.pos (g42 (pairs.map Prod.fst) w.val) &&
 Nat.beq w.neg (g42 (pairs.map Prod.snd) w.val) &&
 Nat.beq w.sep (Nat.xor w.pos w.neg)
def k0 (pairs : List (r8 × r8)) (w : g3) : Prop :=
 (∀ i < pairs.length,w.pos.testBit i = e5 (pairs.getD i (0,0)).1 w.val) ∧
 (∀ i < pairs.length,w.neg.testBit i = e5 (pairs.getD i (0,0)).2 w.val) ∧
 (∀ i ≥ pairs.length,w.pos.testBit i = false /\ w.neg.testBit i = false) ∧
 w.sep = Nat.xor w.pos w.neg
theorem m4 (rows : List r8) (w : z0) (i : Nat) : (g42 rows w).testBit i = if h : i < rows.length then e5 rows[i] w else false:=by
 have hgen : ∀ (l : List r8) (base acc : Nat),
  (∀ k ≥ base,acc.testBit k = false) →
  (u8 base l w acc).testBit i =
   if i < base then acc.testBit i
   else if h : i - base < l.length then e5 l[i - base] w else false:=by
  intro l
  induction l with
  | nil =>
   intro base acc w82
   simp only [u8,List.length_nil]
   by_cases hi : i < base
   · simp [hi]
   · simp [hi,w82 i (by omega)]
  | cons r rs ih =>
   intro base acc w82
   simp only [u8,g0]
   have w82' : ∀ k ≥ base + 1,(if e5 r w then Nat.lor acc (Nat.shiftLeft 1 base) else acc).testBit k = false:=by
    intro k hk
    cases e5 r w
    · exact w82 k (by omega)
    · have hne : k ≠ base:=by omega
      have htb : (Nat.shiftLeft 1 base).testBit k = false:=by rw [s3]; simp [hne]
      simp only [ite_true,nat_lor_eq,Nat.testBit_or,w82 k (by omega),htb,Bool.or_false]
   rw [ih (base + 1) _ w82']
   by_cases hlt : i < base
   · have hlt1 : i < base + 1:=by omega
     simp only [hlt,hlt1,ite_true]
     cases e5 r w
     · rfl
     · have hne : i ≠ base:=by omega
       have htb : (Nat.shiftLeft 1 base).testBit i = false:=by rw [s3]; simp [hne]
       simp only [ite_true,nat_lor_eq,Nat.testBit_or,htb,Bool.or_false]
   · by_cases heq : i = base
     · subst heq
       have hlt1 : i < i + 1:=by omega
       simp only [hlt,hlt1,ite_true,ite_false,Nat.sub_self,List.length_cons,Nat.zero_lt_succ,
        List.getElem_cons_zero]
       cases hb : e5 r w
       · simp [w82 i (Nat.le_refl _)]
       · simp [nat_lor_eq,Nat.testBit_or,s3]
     · have hng1 : ¬ (i < base + 1):=by omega
       simp only [hlt,hng1,ite_false]
       have w12 : i - base = (i - (base + 1)) + 1:=by omega
       rw [w12]
       by_cases hs : i - (base + 1) < rs.length
       · simp [hs]
       · simp [hs]
 have h0:=hgen rows 0 0 (fun _ _ => by simp)
 simpa [g42] using h0
theorem z80 {pairs : List (r8 × r8)} {w : g3} (h : m1 pairs w = true) : k0 pairs w:=by
 simp only [m1,Bool.and_eq_true,Nat.beq_eq] at h
 obtain ⟨⟨hpos,hneg⟩,hsep⟩:=h
 refine ⟨?_, ?_, ?_,hsep⟩
 · intro i hi
   rw [hpos,m4]
   have hi' : i < (pairs.map Prod.fst).length:=by simpa using hi
   simp [hi',List.getD_eq_getElem?_getD,hi]
 · intro i hi
   rw [hneg,m4]
   have hi' : i < (pairs.map Prod.snd).length:=by simpa using hi
   simp [hi',List.getD_eq_getElem?_getD,hi]
 · intro i hi
   rw [hpos,hneg,m4,m4]
   have h1 : ¬ (i < (pairs.map Prod.fst).length):=by rw [List.length_map]; omega
   have h2 : ¬ (i < (pairs.map Prod.snd).length):=by rw [List.length_map]; omega
   simp only [dif_neg h1,dif_neg h2,and_self]
theorem e85 {mask : z0} {pairs : List (r8 × r8)} (p33 : ∀ p ∈ pairs,m3 mask T p = true) {a b : g3} (ha : k0 pairs a) (hb : k0 pairs b) (hma : z4 mask a.val) (hmb : z4 mask b.val) (d : Nat) (hd : d < 4) : let p0:=Nat.land a.pos b.pos
 let n0:=Nat.land a.neg b.neg
 let w45:=Nat.xor p0 n0
 let posZ:=match d with | 0 => p0 | 1 => Nat.lor a.pos b.pos | 2 => Nat.xor a.pos p0 | _ => Nat.xor b.pos p0
 let negZ:=match d with | 0 => n0 | 1 => Nat.lor a.neg b.neg | 2 => Nat.xor a.neg n0 | _ => Nat.xor b.neg n0
 let w44:=match d with | 0 => w45 | 1 => Nat.xor a.sep (Nat.xor b.sep w45) | 2 => Nat.xor a.sep w45 | _ => Nat.xor b.sep w45
 k0 pairs ⟨d1 mask d a.val b.val,posZ,negZ,w44⟩:=by
 intro p0 n0 w45 posZ negZ w44
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 have hpm : ∀ i < pairs.length,e5 (pairs.getD i (0,0)).1 mask = true /\ e5 (pairs.getD i (0,0)).2 mask = true:=by
  intro i hi
  have hmem : pairs.getD i (0,0) ∈ pairs:=by
   simp [List.getD_eq_getElem?_getD,hi]
  have hv:=p33 _ hmem
  simp only [m3,Bool.and_eq_true] at hv
  exact ⟨hv.1.1.1,hv.1.1.2⟩
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro i hi
   have h1:=(hpm i hi).1
   have ha1:=ha.1 i hi
   have hb1:=hb.1 i hi
   have hbt:=d9 hd hma hmb (pairs.getD i (0,0)).1.val
   simp only [e5] at h1 ha1 hb1 ⊢
   rw [h1] at hbt
   rw [hbt]
   rcases h4 with rfl | rfl | rfl | rfl <;>
    simp only [posZ,p0,nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or,nat_xor_eq,Nat.testBit_xor,ha1,hb1] <;>
    cases a.val.testBit (pairs.getD i (0,0)).1.val <;>
    cases b.val.testBit (pairs.getD i (0,0)).1.val <;> rfl
 · intro i hi
   have h2:=(hpm i hi).2
   have ha2:=ha.2.1 i hi
   have hb2:=hb.2.1 i hi
   have hbt:=d9 hd hma hmb (pairs.getD i (0,0)).2.val
   simp only [e5] at h2 ha2 hb2 ⊢
   rw [h2] at hbt
   rw [hbt]
   rcases h4 with rfl | rfl | rfl | rfl <;>
    simp only [negZ,n0,nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or,nat_xor_eq,Nat.testBit_xor,ha2,hb2] <;>
    cases a.val.testBit (pairs.getD i (0,0)).2.val <;>
    cases b.val.testBit (pairs.getD i (0,0)).2.val <;> rfl
 · intro i hi
   obtain ⟨ha1,ha2⟩:=ha.2.2.1 i hi
   obtain ⟨hb1,hb2⟩:=hb.2.2.1 i hi
   rcases h4 with rfl | rfl | rfl | rfl <;>
    simp [posZ,negZ,p0,n0,nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or,nat_xor_eq,Nat.testBit_xor,ha1,ha2,hb1,hb2]
 · apply Nat.eq_of_testBit_eq
   intro i
   rcases h4 with rfl | rfl | rfl | rfl <;>
    simp only [w44,w45,posZ,negZ,p0,n0,ha.2.2.2,hb.2.2.2,
     nat_land_eq,Nat.testBit_and,nat_lor_eq,Nat.testBit_or,nat_xor_eq,Nat.testBit_xor] <;>
    cases a.pos.testBit i <;> cases b.pos.testBit i <;> cases a.neg.testBit i <;> cases b.neg.testBit i <;> rfl
theorem e24 {mask T : z0} {pairs : List (r8 × r8)} (p33 : ∀ p ∈ pairs,m3 mask T p = true) {ws : List g3} (hfaith : ∀ w ∈ ws,k0 pairs w) {k : Nat} (run : x7 mask T k (ws.map g3.val).toFinset) : ws.foldr (fun w acc => Nat.lor w.sep acc) 0 = Nat.sub (Nat.shiftLeft 1 pairs.length) 1:=by
 apply Nat.eq_of_testBit_eq
 intro i
 have hfold : ∀ (l : List g3),(l.foldr (fun w acc => Nat.lor w.sep acc) 0).testBit i =
  l.any (fun w => w.sep.testBit i):=by
  intro l; induction l with
  | nil => simp
  | cons w ws ih =>
   change (Nat.lor w.sep (ws.foldr (fun w acc => Nat.lor w.sep acc) 0)).testBit i = _
   rw [nat_lor_eq,Nat.testBit_or,ih,List.any_cons]
 rw [hfold]
 have p42 : (Nat.sub (Nat.shiftLeft 1 pairs.length) 1).testBit i = decide (i < pairs.length):=by
  rw [nat_sub_eq,nat_shl_eq,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.testBit_two_pow_sub_one (n:=pairs.length) (i:=i)
 rw [p42]
 by_cases hi : i < pairs.length
 · simp only [hi,decide_true,List.any_eq_true]
   have hmem : pairs.getD i (0,0) ∈ pairs:=by simp [List.getD_eq_getElem?_getD,hi]
   have hv:=p33 _ hmem
   simp only [m3,Bool.and_eq_true,Bool.not_eq_true'] at hv
   have hdiff : e5 (pairs.getD i (0,0)).1 T ≠ e5 (pairs.getD i (0,0)).2 T:=by
    rw [hv.1.2,hv.2]; decide
   obtain ⟨v,hvS,hdv⟩:=n3 run hv.1.1.1 hv.1.1.2 hdiff
   obtain ⟨w,hw,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hvS)
   refine ⟨w,hw, ?_⟩
   have hf:=hfaith w hw
   rw [hf.2.2.2,nat_xor_eq,Nat.testBit_xor,hf.1 i hi,hf.2.1 i hi]
   cases h1 : e5 (pairs.getD i (0,0)).1 w.val <;> cases h2 : e5 (pairs.getD i (0,0)).2 w.val <;>
    simp_all
 · simp only [hi,decide_false,Bool.eq_false_iff]
   intro hany
   obtain ⟨w,hw,hbit⟩:=List.any_eq_true.mp hany
   have hf:=hfaith w hw
   obtain ⟨h1,h2⟩:=hf.2.2.1 i (by omega)
   rw [hf.2.2.2,nat_xor_eq,Nat.testBit_xor,h1,h2] at hbit
   simp at hbit
def d4 (mask T : z0) (sym : z0 -> z0) : Prop :=
 ∃ (f : r8 -> r8),Function.Bijective f ∧
  (∀ r : r8,e5 (f r) mask = e5 r mask) ∧
  (∀ w,z4 mask w -> z4 mask (sym w) /\ ∀ r : r8,e5 r (sym w) = e5 (f r) w) ∧
  sym T = T
theorem e15 (mask T : z0) : d4 mask T id :=
 ⟨id,Function.bijective_id,fun _ => rfl,fun _ hw => ⟨hw,fun _ => rfl⟩,rfl⟩
def g37 (mEq m01 m10 sh : z0) (w : z0) : z0 :=
 Nat.lor (Nat.land w mEq)
  (Nat.lor (Nat.shiftRight (Nat.land w m01) sh) (Nat.shiftLeft (Nat.land w m10) sh))
def g24 (mEq m01 m10 sh : z0) (f : r8 -> r8) : Bool :=
 Nat.beq (Nat.land mEq z6) mEq &&
 Nat.beq (Nat.land m01 z6) m01 &&
 Nat.beq (Nat.land m10 z6) m10 &&
 Nat.beq (Nat.land (Nat.shiftLeft m10 sh) z6) (Nat.shiftLeft m10 sh) &&
 (List.finRange 256).all fun r =>
  decide (f (f r) = r) &&
  ((e5 r mEq && !m01.testBit (sh + r.val) && !(decide (sh <= r.val) && m10.testBit (r.val - sh)) && decide (f r = r)) ||
  (!e5 r mEq && m01.testBit (sh + r.val) && !(decide (sh <= r.val) && m10.testBit (r.val - sh)) && decide ((f r).val = sh + r.val)) ||
  (!e5 r mEq && !m01.testBit (sh + r.val) && (decide (sh <= r.val) && m10.testBit (r.val - sh)) && decide ((f r).val = r.val - sh)))
theorem d96 {mEq m01 m10 sh : z0} {f : r8 -> r8} (hok : g24 mEq m01 m10 sh f = true) : Function.Bijective f /\ (∀ w,z4 z6 (g37 mEq m01 m10 sh w) /\ ∀ r : r8,e5 r (g37 mEq m01 m10 sh w) = e5 (f r) w):=by
 simp only [g24,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true,Bool.or_eq_true,
  Bool.not_eq_true',decide_eq_true_eq] at hok
 obtain ⟨⟨⟨⟨hmEq,hm01⟩,hm10⟩,hmSh⟩,w15⟩:=hok
 have w16 : Function.Bijective f :=
  Function.Involutive.bijective (fun r => (w15 r (List.mem_finRange r)).1)
 refine ⟨w16,fun w => ⟨?_, ?_⟩⟩
 · apply z45 (k5 hmEq)
   apply z45
   · apply Nat.eq_of_testBit_eq
     intro k
     rw [nat_land_eq,Nat.testBit_and]
     by_cases hk : k < 256
     · have hfm : z6.testBit k = true:=by
        have : z6 = 2 ^ 256 - 1:=by decide +kernel
        rw [this,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
       simp [hfm]
     · have hfm : z6.testBit k = false:=x1 (s8 z6) (by omega)
       have h0 : (Nat.land w m01).testBit (sh + k) = false:=by
        rw [nat_land_eq,Nat.testBit_and,x1 hm01 (by omega),Bool.and_false]
       rw [hfm,Bool.and_false,nat_shr_eq,Nat.testBit_shiftRight,h0]
   · apply Nat.eq_of_testBit_eq
     intro k
     rw [nat_land_eq,Nat.testBit_and]
     by_cases hk : k < 256
     · have hfm : z6.testBit k = true:=by
        have : z6 = 2 ^ 256 - 1:=by decide +kernel
        rw [this,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hk
       simp [hfm]
     · have hfm : z6.testBit k = false:=x1 (s8 z6) (by omega)
       have hsh0 : (Nat.shiftLeft m10 sh).testBit k = false:=x1 hmSh (by omega)
       have h1 : (Nat.shiftLeft (Nat.land w m10) sh).testBit k = false:=by
        rw [nat_shl_eq,Nat.testBit_shiftLeft] at hsh0 ⊢
        by_cases hge : k ≥ sh
        · simp only [hge,decide_true,Bool.true_and] at hsh0 ⊢
          rw [nat_land_eq,Nat.testBit_and,hsh0,Bool.and_false]
        · simp [hge]
       rw [hfm,Bool.and_false,h1]
 · intro r
   have hr:=(w15 r (List.mem_finRange r)).2
   simp only [e5,g37,nat_lor_eq,Nat.testBit_or,nat_land_eq,Nat.testBit_and,
    nat_shr_eq,Nat.testBit_shiftRight,nat_shl_eq,Nat.testBit_shiftLeft]
   rcases hr with (⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ | ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩) | ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
   · simp only [e5] at h1
     have h3' : (decide (r.val ≥ sh) && (w.testBit (r.val - sh) && m10.testBit (r.val - sh))) = false:=by
      by_cases hge : sh <= r.val
      · simp only [hge,decide_true,Bool.true_and] at h3
        simp [hge,h3]
      · have : ¬ (r.val ≥ sh):=by omega
        simp [this]
     rw [h1,h2,h4]; simp [h3']
   · simp only [e5] at h1
     have h3' : (decide (r.val ≥ sh) && (w.testBit (r.val - sh) && m10.testBit (r.val - sh))) = false:=by
      by_cases hge : sh <= r.val
      · simp only [hge,decide_true,Bool.true_and] at h3
        simp [hge,h3]
      · have : ¬ (r.val ≥ sh):=by omega
        simp [this]
     rw [h1,h2,h4]; simp [h3']
   · simp only [e5] at h1
     have h3a : sh <= r.val:=h3.1
     have h3b : m10.testBit (r.val - sh) = true:=h3.2
     have hge : r.val ≥ sh:=h3a
     rw [h1,h2,h4]; simp [hge,h3b]
theorem t22 {mask T : z0} {f : r8 -> r8} {sym : z0 -> z0} (hm : z4 z6 mask) (w16 : Function.Bijective f) (hsw : ∀ w,z4 z6 (sym w) /\ ∀ r : r8,e5 r (sym w) = e5 (f r) w) (p42 : (List.finRange 256).all (fun r => e5 (f r) mask == e5 r mask) = true) (hT : Nat.beq (sym T) T = true) : d4 mask T sym:=by
 have hfM : ∀ r : r8,e5 (f r) mask = e5 r mask:=fun r =>
  beq_iff_eq.mp (List.all_eq_true.mp p42 r (List.mem_finRange r))
 refine ⟨f,w16,hfM,fun w hw => ⟨?_,(hsw w).2⟩,Nat.beq_eq.mp hT⟩
 apply Nat.eq_of_testBit_eq
 intro k
 rw [nat_land_eq,Nat.testBit_and]
 by_cases hk : k < 256
 · let r : r8:=⟨k,hk⟩
   have h1 : (sym w).testBit r.val = w.testBit (f r).val:=(hsw w).2 r
   cases hmr : mask.testBit r.val with
   | true => simp
   | false =>
    have hmf : mask.testBit (f r).val = false:=by
     have:=hfM r; simp only [e5] at this; rw [this,hmr]
    rw [h1,g9 hw hmf]; simp
 · have h0:=x1 (hsw w).1 (show 256 <= k by omega)
   rw [h0]; simp
theorem d95 {f1 f2 : r8 -> r8} {s1 s2 : z0 -> z0} (h1 : Function.Bijective f1 /\ ∀ w,z4 z6 (s1 w) /\ ∀ r,e5 r (s1 w) = e5 (f1 r) w) (h2 : Function.Bijective f2 /\ ∀ w,z4 z6 (s2 w) /\ ∀ r,e5 r (s2 w) = e5 (f2 r) w) : Function.Bijective (fun r => f1 (f2 r)) /\ ∀ w,z4 z6 (s2 (s1 w)) /\ ∀ r,e5 r (s2 (s1 w)) = e5 (f1 (f2 r)) w:=by
 refine ⟨h1.1.comp h2.1,fun w => ⟨(h2.2 (s1 w)).1,fun r => ?_⟩⟩
 rw [(h2.2 (s1 w)).2 r,(h1.2 w).2 (f2 r)]
def f9 (fs : List (z0 -> z0)) : Nat -> z0 -> z0
 | 0 => id
 | i + 1 => fs.getD i id
theorem t7 {mask goal : z0} {fs : List (z0 -> z0)} (h : ∀ f ∈ fs,d4 mask goal f) : ∀ i,d4 mask goal (f9 fs i):=by
 intro i
 cases i with
 | zero => exact e15 _ _
 | succ i =>
  change d4 mask goal (fs.getD i id)
  rw [List.getD_eq_getElem?_getD]
  cases hi : fs[i]? with
  | none => exact e15 _ _
  | some f => exact h f (List.mem_of_getElem? hi)
theorem r31 {mask T : z0} {sym : z0 -> z0} (hm : z4 z6 mask) (w68 : d4 mask T sym) {k : Nat} {S : Finset z0} (h : x7 mask T k S) : x7 mask T k (S.image sym):=by
 obtain ⟨f,w16,hfM,hsw,hT⟩:=w68
 have w22 : ∀ a b,z4 mask a -> z4 mask b -> sym a = sym b -> a = b:=by
  intro a b ha hb heq
  apply w1 hm ha hb
  intro r
  obtain ⟨q,hq⟩:=w16.2 r
  have h1:=(hsw a ha).2 q
  have h2:=(hsw b hb).2 q
  rw [heq] at h1
  rw [← hq, ← h1,h2]
 have w18 : sym 0 = 0:=by
  apply w1 hm (hsw 0 (s5 mask)).1 (s5 mask)
  intro r; rw [(hsw 0 (s5 mask)).2 r]; simp [e5]
 have p42 : sym mask = mask:=by
  apply w1 hm (hsw mask (s8 mask)).1 (s8 mask)
  intro r; rw [(hsw mask (s8 mask)).2 r,hfM r]
 have w19 : ∀ a,r4 mask a -> r4 mask (sym a):=by
  intro a ha
  refine ⟨(hsw a ha.1).1, ?_, ?_⟩
  · intro hz; exact ha.2.1 (w22 a 0 ha.1 (s5 mask) (hz.trans w18.symm))
  · intro hma; exact ha.2.2 (w22 a mask ha.1 (s8 mask) (hma.trans p42.symm))
 have w20 : ∀ d a b,d < 4 -> z4 mask a -> z4 mask b →
  sym (d1 mask d a b) = d1 mask d (sym a) (sym b):=by
  intro d a b hd ha hb
  apply w1 hm (hsw _ (x5 ha hb)).1 (x5 (hsw a ha).1 (hsw b hb).1)
  intro r
  rw [(hsw _ (x5 ha hb)).2 r]
  simp only [e5]
  rw [d9 hd ha hb (f r).val,d9 hd (hsw a ha).1 (hsw b hb).1 r.val]
  have hfm : mask.testBit (f r).val = mask.testBit r.val:=hfM r
  have hsa : (sym a).testBit r.val = a.testBit (f r).val:=(hsw a ha).2 r
  have hsb : (sym b).testBit r.val = b.testBit (f r).val:=(hsw b hb).2 r
  rw [hfm,hsa,hsb]
 induction h using x7.ind with
 | stop hp =>
  rw [Finset.image_singleton,hT]
  exact x7.stop hp
 | @binary k U a b d hd ha hb hab hf tail ih =>
  have hUm : ∀ u ∈ U,z4 mask u:=fun u hu =>
   (z99 tail u (Finset.mem_insert_of_mem hu)).1
  have p43 : d1 mask d (sym a) (sym b) ∉ (insert a (insert b U)).image sym:=by
   intro hmem
   obtain ⟨v,hv,heq⟩:=Finset.mem_image.mp hmem
   have hvm : z4 mask v:=by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact ha.1
    rcases Finset.mem_insert.mp hv' with rfl | hv''
    · exact hb.1
    · exact hUm v hv''
   have hv_eq : v = d1 mask d a b:=w22 v (d1 mask d a b) hvm (x5 ha.1 hb.1)
    (heq.trans (w20 d a b hd ha.1 hb.1).symm)
   exact hf (hv_eq ▸ hv)
  simp only [Finset.image_insert,w20 d a b hd ha.1 hb.1] at p43 ih ⊢
  exact x7.binary hd (w19 a ha) (w19 b hb)
   (fun e => hab (w22 a b ha.1 hb.1 e)) p43 ih
def x2 (x : z0) (ws : List z0) : List z0 :=
 List.rec [] (fun w rest ih => cond (Nat.beq w x) rest (w :: ih)) ws
theorem z15 (x : z0) (ws : List z0) : x2 x ws = ws.erase x:=by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  change cond (Nat.beq w x) ws (w :: x2 x ws) = _
  simp only [List.erase_cons]
  cases h : Nat.beq w x
  · have hne : w ≠ x:=fun e => by rw [Nat.beq_eq.mpr e] at h; exact Bool.noConfusion h
    have h' : (w == x) = false:=beq_eq_false_iff_ne.mpr hne
    simp [h',ih]
  · have h' : (w == x) = true:=beq_iff_eq.mpr (Nat.beq_eq.mp h)
    simp [h']
def w3 (x : z0) (ws : List g3) : List g3 :=
 List.rec [] (fun w rest ih => cond (Nat.beq w.val x) rest (w :: ih)) ws
theorem g20 (x : z0) (ws : List g3) : (w3 x ws).map g3.val = (ws.map g3.val).erase x:=by
 induction ws with
 | nil => rfl
 | cons w ws ih =>
  change (cond (Nat.beq w.val x) ws (w :: w3 x ws)).map g3.val = _
  simp only [List.map_cons,List.erase_cons]
  cases h : Nat.beq w.val x
  · have hne : w.val ≠ x:=fun e => by rw [Nat.beq_eq.mpr e] at h; exact Bool.noConfusion h
    have h' : (w.val == x) = false:=beq_eq_false_iff_ne.mpr hne
    simp [h',ih]
  · have h' : (w.val == x) = true:=beq_iff_eq.mpr (Nat.beq_eq.mp h)
    simp [h']
def u5 (ws : List g3) (a b z : g3) (ka kb : Bool) : List g3 :=
 z :: s4 ka a (s4 kb b (w3 b.val (w3 a.val ws)))
theorem f5 (ws : List g3) (a b z : g3) (ka kb : Bool) : (u5 ws a b z ka kb).map g3.val = z.val :: s4 ka a.val (s4 kb b.val (((ws.map g3.val).erase a.val).erase b.val)):=by
 simp [u5,d56,g20]
def f8 (mask : z0) (d : Nat) (a b : g3) : g3 :=
 z5 (d1 mask d a.val b.val) fun valZ =>
  z5 (Nat.land a.pos b.pos) fun p0 =>
   z5 (Nat.land a.neg b.neg) fun n0 =>
    z5 (Nat.xor p0 n0) fun w45 =>
     let posE:=match d with | 0 => p0 | 1 => Nat.lor a.pos b.pos | 2 => Nat.xor a.pos p0 | _ => Nat.xor b.pos p0
     let negE:=match d with | 0 => n0 | 1 => Nat.lor a.neg b.neg | 2 => Nat.xor a.neg n0 | _ => Nat.xor b.neg n0
     let sepE:=match d with | 0 => w45 | 1 => Nat.xor a.sep (Nat.xor b.sep w45) | 2 => Nat.xor a.sep w45 | _ => Nat.xor b.sep w45
     z5 posE fun posZ =>
      z5 negE fun negZ =>
       z5 sepE fun w44 =>
        ⟨valZ,posZ,negZ,w44⟩
theorem s9 (mask : z0) (d : Nat) (a b : g3) : (f8 mask d a b).val = d1 mask d a.val b.val:=by
 simp [f8,g0]
theorem d18 (mask : z0) (d : Nat) (a b : g3) : (f8 mask d a b).sep = match d with
 | 0 => Nat.xor (Nat.land a.pos b.pos) (Nat.land a.neg b.neg)
 | 1 => Nat.xor a.sep (Nat.xor b.sep (Nat.xor (Nat.land a.pos b.pos) (Nat.land a.neg b.neg)))
 | 2 => Nat.xor a.sep (Nat.xor (Nat.land a.pos b.pos) (Nat.land a.neg b.neg))
 | _ => Nat.xor b.sep (Nat.xor (Nat.land a.pos b.pos) (Nat.land a.neg b.neg)):=by
 unfold f8
 simp only [g0]
theorem z24 {mask T : z0} {pairs : List (r8 × r8)} (p33 : ∀ p ∈ pairs,m3 mask T p = true) {a b : g3} (ha : k0 pairs a) (hb : k0 pairs b) (hma : z4 mask a.val) (hmb : z4 mask b.val) (d : Nat) (hd : d < 4) : k0 pairs (f8 mask d a b):=by
 have h:=e85 p33 ha hb hma hmb d hd
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases h4 with rfl | rfl | rfl | rfl <;> simpa [f8,g0] using h
def c9 (ws : List g3) (i : Nat) : g3:=ws.getD i ⟨0,0,0,0⟩
def n7 (mask : z0) (tok : Nat) (st : Nat × List g3 × List c7) : Option (Nat × List g3 × List c7) :=
 let (w35,ws,w36):=st
 match w35 with
 | 0 => none
 | w35' + 1 =>
  let keep:=Nat.mod tok 4
  let d:=Nat.mod (Nat.div tok 4) 4
  let b:=Nat.mod (Nat.div tok 16) 16
  let a:=Nat.div tok 256
  match Nat.blt a b && Nat.blt b ws.length with
  | false => none
  | true =>
   let wa:=c9 ws a
   let wb:=c9 ws b
   let wz:=f8 mask d wa wb
   match Nat.beq wz.val 0 || Nat.beq wz.val mask || g1 wz.val (ws.map g3.val) with
   | true => none
   | false =>
    let ka:=Nat.beq (Nat.div keep 2) 1
    let kb:=Nat.beq (Nat.mod keep 2) 1
    some (w35',u5 ws wa wb wz ka kb,(wz.val,wa.val,wb.val) :: w36)
def z39 (mask : z0) (tok : Nat) (st : Nat × List z0) : Option (Nat × List z0) :=
 let (w35,vs):=st
 match w35 with
 | 0 => none
 | w35' + 1 =>
  let keep:=Nat.mod tok 4
  let d:=Nat.mod (Nat.div tok 4) 4
  let b:=Nat.mod (Nat.div tok 16) 16
  let a:=Nat.div tok 256
  match Nat.blt a b && Nat.blt b vs.length with
  | false => none
  | true =>
   let va:=vs.getD a 0
   let vb:=vs.getD b 0
   z5 (d1 mask d va vb) fun vz =>
    match Nat.beq vz 0 || Nat.beq vz mask || g1 vz vs with
    | true => none
    | false =>
     let ka:=Nat.beq (Nat.div keep 2) 1
     let kb:=Nat.beq (Nat.mod keep 2) 1
     some (w35',vz :: s4 ka va (s4 kb vb (x2 vb (x2 va vs))))
theorem d19 (mask : z0) (tok : Nat) (w35 : Nat) (ws : List g3) (w36 : List c7) {st' : Nat × List g3 × List c7} (h : n7 mask tok (w35,ws,w36) = some st') : z39 mask tok (w35,ws.map g3.val) = some (st'.1,st'.2.1.map g3.val):=by
 unfold n7 at h
 unfold z39
 cases w35 with
 | zero => simp at h
 | succ w35' =>
  dsimp only at h ⊢
  rw [List.length_map]
  cases hc : (Nat.blt (Nat.div tok 256) (Nat.mod (Nat.div tok 16) 16) && Nat.blt (Nat.mod (Nat.div tok 16) 16) ws.length) with
  | false => rw [hc] at h; simp at h
  | true =>
   rw [hc] at h
   have ha_lt : Nat.div tok 256 < ws.length:=by
    simp only [Bool.and_eq_true,Nat.blt_eq] at hc; omega
   have hb_lt : Nat.mod (Nat.div tok 16) 16 < ws.length:=by
    simp only [Bool.and_eq_true,Nat.blt_eq] at hc; exact hc.2
   have hva : (ws.map g3.val).getD (Nat.div tok 256) 0 = (c9 ws (Nat.div tok 256)).val:=by
    simp only [c9,List.getD_eq_getElem?_getD,List.getElem?_map,ha_lt,getElem?_pos,Option.map_some,Option.getD_some]
   have hvb : (ws.map g3.val).getD (Nat.mod (Nat.div tok 16) 16) 0 = (c9 ws (Nat.mod (Nat.div tok 16) 16)).val:=by
    simp only [c9,List.getD_eq_getElem?_getD,List.getElem?_map,hb_lt,getElem?_pos,Option.map_some,Option.getD_some]
   rw [hva,hvb,g0, ← s9]
   cases hz : (Nat.beq (f8 mask (Nat.mod (Nat.div tok 4) 4) (c9 ws (Nat.div tok 256)) (c9 ws (Nat.mod (Nat.div tok 16) 16))).val 0 ||
    Nat.beq (f8 mask (Nat.mod (Nat.div tok 4) 4) (c9 ws (Nat.div tok 256)) (c9 ws (Nat.mod (Nat.div tok 16) 16))).val mask ||
    g1 (f8 mask (Nat.mod (Nat.div tok 4) 4) (c9 ws (Nat.div tok 256)) (c9 ws (Nat.mod (Nat.div tok 16) 16))).val (ws.map g3.val)) with
   | true => rw [hz] at h; simp at h
   | false =>
    rw [hz] at h
    injection h with hst
    subst hst
    simp only [f5,z15]
abbrev g8:=Nat × List Nat × List Nat
def d7 (mask : z0) (g16 : Nat) (c40 : List g3) (dag : g5 g8) (p10 : Nat) : Nat -> Nat -> Option (Nat × List g3 × List c7)
 | _,0 => some (g16,c40, [])
 | 0,_ + 1 => none
 | gas + 1,i + 1 =>
  let pt:=(g6 (0, [], []) p10 dag (Nat.add i 1)).1
  let par:=Nat.div pt 4096
  let tok:=Nat.mod pt 4096
  match Nat.blt par (Nat.add i 1) with
  | false => none
  | true =>
   match d7 mask g16 c40 dag p10 gas par with
   | none => none
   | some st => n7 mask tok st
def z72 (mask : z0) (g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) : Nat -> Nat -> Option (Nat × List z0)
 | _,0 => some (g16,g30)
 | 0,_ + 1 => none
 | gas + 1,i + 1 =>
  let pt:=(g6 (0, [], []) p10 dag (Nat.add i 1)).1
  let par:=Nat.div pt 4096
  let tok:=Nat.mod pt 4096
  match Nat.blt par (Nat.add i 1) with
  | false => none
  | true =>
   match z72 mask g16 g30 dag p10 gas par with
   | none => none
   | some st => z39 mask tok st
def z19 (mask : z0) (g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) : Nat -> Nat -> Option (Nat × List z0)
 | _,0 => some (g16,g30)
 | 0,_ + 1 => none
 | gas + 1,i + 1 =>
  z5 (g6 (0, [], []) p10 dag (Nat.add i 1)).1 fun pt =>
  let par:=Nat.div pt 4096
  let tok:=Nat.mod pt 4096
  match Nat.blt par (Nat.add i 1) with
  | false => none
  | true =>
   match z19 mask g16 g30 dag p10 gas par with
   | none => none
   | some st => z39 mask tok st
theorem g65 (mask g16 : Nat) (g30 : List z0) (dag : g5 g8) (depth gas i : Nat) : z19 mask g16 g30 dag depth gas i = z72 mask g16 g30 dag depth gas i:=by
 induction gas generalizing i with
 | zero => cases i <;> rfl
 | succ n ih => cases i <;> simp only [z19,z72,g0,ih]
theorem z36 (mask : z0) (g16 : Nat) (c40 : List g3) (dag : g5 g8) (p10 : Nat) : ∀ gas i st,d7 mask g16 c40 dag p10 gas i = some st -> st.1 <= g16 /\ ∀ gas',g16 - st.1 <= gas' -> d7 mask g16 c40 dag p10 gas' i = some st:=by
 intro gas
 induction gas with
 | zero =>
  intro i st h
  cases i with
  | zero => cases h; exact ⟨Nat.le_refl _,fun g _ => by cases g <;> rfl⟩
  | succ _ => simp [d7] at h
 | succ gas ih =>
  intro i st h
  cases i with
  | zero => cases h; exact ⟨Nat.le_refl _,fun g _ => by cases g <;> rfl⟩
  | succ i' =>
   unfold d7 at h
   dsimp only at h
   cases hlt : Nat.blt (Nat.div (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096) (Nat.add i' 1) with
   | false => rw [hlt] at h; cases h
   | true =>
    rw [hlt] at h
    cases hpar : d7 mask g16 c40 dag p10 gas (Nat.div (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096) with
    | none => rw [hpar] at h; cases h
    | some st0 =>
     rw [hpar] at h
     obtain ⟨hle0,hmono0⟩:=ih _ _ hpar
     have hdec : st.1 + 1 = st0.1:=by
      obtain ⟨f0,w0,hi0⟩:=st0
      unfold n7 at h
      cases f0 with
      | zero => simp at h
      | succ f' =>
       dsimp only at h
       split at h
       · cases h
       · split at h
         · cases h
         · cases h; rfl
     refine ⟨by omega,fun gas' hg' => ?_⟩
     cases gas' with
     | zero => omega
     | succ g' =>
      unfold d7
      dsimp only
      rw [hlt,hmono0 g' (by omega)]
      exact h
theorem e22 (mask : z0) (g16 : Nat) (c40 : List g3) (dag : g5 g8) (p10 : Nat) : ∀ gas i st,d7 mask g16 c40 dag p10 gas i = some st -> z72 mask g16 (c40.map g3.val) dag p10 gas i = some (st.1,st.2.1.map g3.val):=by
 intro gas
 induction gas with
 | zero =>
  intro i st h
  cases i with
  | zero => cases h; rfl
  | succ _ => simp [d7] at h
 | succ gas ih =>
  intro i st h
  cases i with
  | zero => cases h; rfl
  | succ i' =>
   unfold d7 at h
   unfold z72
   dsimp only at h ⊢
   cases hlt : Nat.blt (Nat.div (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096) (Nat.add i' 1) with
   | false => rw [hlt] at h; cases h
   | true =>
    rw [hlt] at h
    cases hpar : d7 mask g16 c40 dag p10 gas (Nat.div (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096) with
    | none => rw [hpar] at h; cases h
    | some st0 =>
     rw [hpar] at h
     rw [ih _ _ hpar]
     exact d19 mask _ st0.1 st0.2.1 st0.2.2 h
theorem z93 {mask T : z0} {pairs : List (r8 × r8)} {g16 : Nat} {c40 : List g3} {dag : g5 g8} {p10 : Nat} (p33 : ∀ p ∈ pairs,m3 mask T p = true) (p30 : ∀ w ∈ c40,z4 mask w.val) (p31 : ∀ w ∈ c40,k0 pairs w) (p32 : (c40.map g3.val).Nodup) : ∀ gas i st,d7 mask g16 c40 dag p10 gas i = some st -> (∀ w ∈ st.2.1,z4 mask w.val) /\ (∀ w ∈ st.2.1,k0 pairs w) /\ (st.2.1.map g3.val).Nodup:=by
 intro gas
 induction gas with
 | zero =>
  intro i st h
  cases i with
  | zero => cases h; exact ⟨p30,p31,p32⟩
  | succ _ => simp [d7] at h
 | succ gas ih =>
  intro i st h
  cases i with
  | zero => cases h; exact ⟨p30,p31,p32⟩
  | succ i' =>
   unfold d7 at h
   dsimp only at h
   cases hlt : Nat.blt (Nat.div (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096) (Nat.add i' 1) with
   | false => rw [hlt] at h; cases h
   | true =>
    rw [hlt] at h
    cases hpar : d7 mask g16 c40 dag p10 gas (Nat.div (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096) with
    | none => rw [hpar] at h; cases h
    | some st0 =>
     rw [hpar] at h
     obtain ⟨hM,hF,hNd⟩:=ih _ _ hpar
     obtain ⟨fuel0,ws0,hist0⟩:=st0
     unfold n7 at h
     cases fuel0 with
     | zero => simp at h
     | succ w35' =>
      dsimp only at h
      let tok:=Nat.mod (g6 (0, [], []) p10 dag (Nat.add i' 1)).1 4096
      cases hc : (Nat.blt (Nat.div tok 256) (Nat.mod (Nat.div tok 16) 16) && Nat.blt (Nat.mod (Nat.div tok 16) 16) ws0.length) with
      | false => simp only [tok] at hc; rw [hc] at h; simp at h
      | true =>
       simp only [tok] at hc
       rw [hc] at h
       have hab : Nat.div tok 256 < Nat.mod (Nat.div tok 16) 16:=by
        simp only [Bool.and_eq_true,Nat.blt_eq] at hc; exact hc.1
       have hb_lt : Nat.mod (Nat.div tok 16) 16 < ws0.length:=by
        simp only [Bool.and_eq_true,Nat.blt_eq] at hc; exact hc.2
       have ha_lt : Nat.div tok 256 < ws0.length:=Nat.lt_trans hab hb_lt
       let wa:=c9 ws0 (Nat.div tok 256)
       let wb:=c9 ws0 (Nat.mod (Nat.div tok 16) 16)
       let d:=Nat.mod (Nat.div tok 4) 4
       have hd : d < 4:=Nat.mod_lt _ (by omega)
       have ham : wa ∈ ws0:=by
        simp only [wa,c9,List.getD_eq_getElem?_getD,ha_lt,getElem?_pos,Option.getD_some]
        exact List.getElem_mem ha_lt
       have hbm : wb ∈ ws0:=by
        simp only [wb,c9,List.getD_eq_getElem?_getD,hb_lt,getElem?_pos,Option.getD_some]
        exact List.getElem_mem hb_lt
       let wz:=f8 mask d wa wb
       cases hz : (Nat.beq wz.val 0 || Nat.beq wz.val mask || g1 wz.val (ws0.map g3.val)) with
       | true => simp only [wa,wb,d,wz] at hz; rw [hz] at h; simp at h
       | false =>
        simp only [wa,wb,d,wz] at hz
        rw [hz] at h
        injection h with hst
        subst hst
        have p43 : wz.val ∉ ws0.map g3.val:=by
         simp only [Bool.or_eq_false_iff] at hz
         intro hm
         have hc':=(w9 _ _).mpr hm
         simp only [wa,wb,d,wz] at hc'
         rw [hz.2] at hc'
         exact Bool.noConfusion hc'
        have hne : wa.val ≠ wb.val:=by
         have ha_m : Nat.div tok 256 < (ws0.map g3.val).length:=by rw [List.length_map]; exact ha_lt
         have hb_m : Nat.mod (Nat.div tok 16) 16 < (ws0.map g3.val).length:=by rw [List.length_map]; exact hb_lt
         have ea : wa.val = (ws0.map g3.val)[Nat.div tok 256]'ha_m:=by
          simp only [wa,c9,List.getD_eq_getElem?_getD,ha_lt,getElem?_pos,Option.getD_some,List.getElem_map]
         have eb : wb.val = (ws0.map g3.val)[Nat.mod (Nat.div tok 16) 16]'hb_m:=by
          simp only [wb,c9,List.getD_eq_getElem?_getD,hb_lt,getElem?_pos,Option.getD_some,List.getElem_map]
         rw [ea,eb]
         intro e
         exact Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hNd).mp e)
        have hsubW : ∀ w ∈ u5 ws0 wa wb wz (Nat.beq (Nat.div (Nat.mod tok 4) 2) 1) (Nat.beq (Nat.mod (Nat.mod tok 4) 2) 1),
         w = wz \/ w ∈ ws0:=by
         intro w hw
         rcases List.mem_cons.mp hw with rfl | hw'
         · exact Or.inl rfl
         · right
           rcases r9 hw' with rfl | hw''
           · exact ham
           rcases r9 hw'' with rfl | hw'''
           · exact hbm
           · have hsub1 : ∀ x (l : List g3), ∀ u ∈ w3 x l,u ∈ l:=by
              intro x l; induction l with
              | nil => intro u hu; cases hu
              | cons y ys ihy =>
               intro u hu; simp only [w3] at hu
               cases hbeq : Nat.beq y.val x
               · rw [hbeq] at hu
                 rcases List.mem_cons.mp hu with rfl | hu'
                 · exact List.mem_cons_self
                 · exact List.mem_cons_of_mem _ (ihy u hu')
               · rw [hbeq] at hu
                 exact List.mem_cons_of_mem _ hu
             exact hsub1 _ _ _ (hsub1 _ _ _ hw''')
        refine ⟨?_, ?_, ?_⟩
        · intro w hw
          rcases hsubW w hw with rfl | hmem
          · rw [s9]; exact x5 (hM wa ham) (hM wb hbm)
          · exact hM w hmem
        · intro w hw
          rcases hsubW w hw with rfl | hmem
          · exact z24 p33 (hF wa ham) (hF wb hbm) (hM wa ham) (hM wb hbm) d hd
          · exact hF w hmem
        · rw [f5]
          let vs0:=ws0.map g3.val
          let rest:=(vs0.erase wa.val).erase wb.val
          have hrnd : rest.Nodup:=(hNd.erase _).erase _
          have har : wa.val ∉ rest:=fun hm => hNd.not_mem_erase (List.mem_of_mem_erase hm)
          have hbr : wb.val ∉ rest:=(hNd.erase _).not_mem_erase
          have hamid : wa.val ∉ s4 (Nat.beq (Nat.mod (Nat.mod tok 4) 2) 1) wb.val rest:=by
           cases Nat.beq (Nat.mod (Nat.mod tok 4) 2) 1 <;> simp [s4,har,hne]
          refine List.nodup_cons.mpr ⟨?_,z22 _ wa.val _ (z22 _ wb.val _ hrnd hbr) hamid⟩
          intro hm
          rcases r9 hm with hza | hm'
          · exact p43 (by rw [hza]; exact List.mem_map_of_mem ham)
          rcases r9 hm' with hzb | hm''
          · exact p43 (by rw [hzb]; exact List.mem_map_of_mem hbm)
          · exact p43 (List.mem_of_mem_erase (List.mem_of_mem_erase hm''))
def t5 : List g3 -> List (g3 × Nat) × Nat
 | [] => ([],0)
 | w :: ws =>
  let (tail,s):=t5 ws
  z5 (Nat.lor w.sep s) fun s' => ((w,s) :: tail,s')
theorem z92 (ws : List g3) : (t5 ws).1.length = ws.length:=by
 induction ws with
 | nil => rfl
 | cons w ws ih => simp [t5,g0,ih]
theorem d16 (ws : List g3) : (t5 ws).2 = ws.foldr (fun w acc => Nat.lor w.sep acc) 0:=by
 induction ws with
 | nil => rfl
 | cons w ws ih => simp [t5,g0,ih]
theorem z87 (ws : List g3) : ∀ i < ws.length,((t5 ws).1.getD i (⟨0,0,0,0⟩,0)).1 = ws.getD i ⟨0,0,0,0⟩ /\ ((t5 ws).1.getD i (⟨0,0,0,0⟩,0)).2 = (ws.drop (i + 1)).foldr (fun w acc => Nat.lor w.sep acc) 0:=by
 induction ws with
 | nil => intro i hi; simp at hi
 | cons w ws ih =>
  intro i hi
  simp only [t5,g0]
  cases i with
  | zero => simp [d16]
  | succ i' =>
   have hi' : i' < ws.length:=by simp at hi; omega
   simpa using ih i' hi'
def f68 : Nat -> Nat -> List Nat
 | 0,_ => []
 | g + 1,n =>
  cond (Nat.beq n 0) []
   (z5 (Nat.sub (Nat.land n 255) 1) fun c =>
    c :: f68 g (Nat.shiftRight n 8))
def upC (n : Nat) : List Nat:=f68 32 n
def r35 : Nat -> Nat -> List Nat
 | 0,_ => []
 | g + 1,n =>
  cond (Nat.beq n 0) []
   (cond (Nat.beq (Nat.land (Nat.shiftRight n 12) 1) 0)
    (z5 (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight n 13) 2047) 17) (Nat.land n 4095)) fun e =>
     e :: r35 g (Nat.shiftRight n 24))
    (cond (Nat.beq (Nat.land (Nat.shiftRight n 13) 1) 0)
     (z5 (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight n 19) 2047) 17)
      (Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight n 14) 31) 12) (Nat.land n 4095))) fun e =>
      e :: r35 g (Nat.shiftRight n 32))
     (z5 (Nat.lor (Nat.shiftLeft (Nat.lor 262144 (Nat.land (Nat.shiftRight n 14) 262143)) 17) (Nat.land n 4095)) fun e =>
      e :: r35 g (Nat.shiftRight n 32))))
def upL (n : Nat) : List Nat:=r35 128 n
def t14 (tok : Nat) (es : List Nat) : Option (Nat × Nat) :=
 List.rec none (fun e _ ih => cond (Nat.beq (Nat.land e 4095) tok) (some (Nat.shiftRight e 17,Nat.land (Nat.shiftRight e 12) 31)) ih) es
def z59 (a b : List z0) : Bool :=
 Nat.beq a.length b.length && a.all (fun x => g1 x b)
theorem z58 {a b : List z0} (hna : a.Nodup) (hnb : b.Nodup) (h : z59 a b = true) : a.toFinset = b.toFinset:=by
 simp only [z59,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h
 obtain ⟨w14,w15⟩:=h
 have w12 : a.toFinset ⊆ b.toFinset:=fun x hx =>
  List.mem_toFinset.mpr ((w9 x b).mp (w15 x (List.mem_toFinset.mp hx)))
 have w13 : b.toFinset.card <= a.toFinset.card:=by
  rw [List.toFinset_card_of_nodup hna,List.toFinset_card_of_nodup hnb,w14]
 exact Finset.eq_of_subset_of_card_le w12 w13
def g25 (sym : z0 -> z0) (a b : List z0) : Bool :=
 Nat.beq a.length b.length && a.all (fun x => z5 (sym x) fun sx => g1 sx b)
theorem g66 {sym : z0 -> z0} {a b : List z0} (hna : (a.map sym).Nodup) (hnb : b.Nodup) (h : g25 sym a b = true) : (a.map sym).toFinset = b.toFinset:=by
 apply z58 hna hnb
 simp only [z59,g25,List.length_map,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at h ⊢
 refine ⟨h.1,fun y hy => ?_⟩
 obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
 have h1:=h.2 x hx
 rwa [g0] at h1
def e7 (f98 : g5 e6) (f99 : Nat) (ws : List z0) (w36 : List c7) : List Nat -> List n2
 | [] => []
 | ci :: cis =>
  let cut:=g6 ⟨0,0, []⟩ f99 f98 ci
  z5 cut.dom fun d =>
  z5 cut.bound fun n =>
  w8 cut.stock fun stock =>
  match u9 ⟨d,n,stock⟩ ws w36 with
  | none => e7 f98 f99 ws w36 cis
  | some mp => mp :: e7 f98 f99 ws w36 cis
theorem k4 {mask : z0} {raw : List z0} {T : z0} {f98 : g5 e6} {f99 : Nat} (ws : List z0) (w36 : List c7) (cis : List Nat) (p36 : ∀ ci ∈ cis,t8 mask raw T (g6 ⟨0,0, []⟩ f99 f98 ci)) : ∀ p ∈ e7 f98 f99 ws w36 cis,z79 mask raw T ws p:=by
 induction cis with
 | nil => intro p hp; cases hp
 | cons ci cis ih =>
  intro p hp
  unfold e7 at hp
  simp only [g0,k2] at hp
  cases hm : u9 (g6 ⟨0,0, []⟩ f99 f98 ci) ws w36 with
  | none =>
   rw [hm] at hp
   exact ih (fun x hx => p36 x (List.mem_cons_of_mem _ hx)) p hp
  | some mp =>
   rw [hm] at hp
   rcases List.mem_cons.mp hp with rfl | hp'
   · exact z97 (p36 ci (List.mem_cons_self)) hm
   · exact ih (fun x hx => p36 x (List.mem_cons_of_mem _ hx)) p hp'
def m8 (z9 : g5 Nat) (mask goal : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (w30 z90 : Nat) (ws : List z0) (w39 p14 : Nat) (ka kb : Bool) (va vb vz : z0) : Bool :=
 match p11 with
 | [] => false
 | _ =>
  let keep:=match ka with | true => (match kb with | true => 3 | false => 2) | false => (match kb with | true => 1 | false => 0)
  let tok:=Nat.add p14 keep
  match t14 tok p11 with
  | none => false
  | some (tid,si) =>
   match tid.testBit 18 with
   | true => g67 z9 mask goal z90 (vz :: s4 ka va (s4 kb vb (x2 vb (x2 va ws)))) tid
   | false =>
    match Nat.blt tid count with
    | false => false
    | true =>
     match Nat.blt w39 16 && Nat.blt w30 tid &&
      Nat.beq (g6 (0, [], []) p10 dag tid).1 (Nat.add (Nat.mul w30 4096) tok) with
     | true => true
     | false =>
      match z19 mask g16 g30 dag p10 (Nat.add g16 1) tid with
      | none => false
      | some (tf,tvs) =>
       match Nat.beq tf z90 with
       | false => false
       | true =>
        let cvals:=vz :: s4 ka va (s4 kb vb (x2 vb (x2 va ws)))
        match si with
        | 0 => z59 cvals tvs
        | n + 1 => g25 (sym (n + 1)) cvals tvs
structure t0 where
 pool : n2
 dom : z0
 bank : List z0
 wsConstMask : Nat
 isS1 : Bool
 domOdd : Bool
def r5 (z90 : Nat) : List n2 -> List t0
 | [] => []
 | p :: ps =>
  cond (Nat.blt (Nat.add p.bound p.wsConstCnt) (Nat.add z90 p.paid))
   (r5 z90 ps)
   (⟨p,p.dom,p.bank,p.wsConstMask,
    Nat.blt (Nat.add z90 p.paid) (Nat.add p.bound p.wsConstCnt),
    Nat.beq (Nat.land p.dom 1) 1⟩ :: r5 z90 ps)
def x0 (w40 : Nat) : List t0 -> List (t0 × Bool)
 | [] => []
 | fp :: ps => (fp, !(Nat.beq (Nat.land fp.wsConstMask w40) 0)) :: x0 w40 ps
def d48 (w41 : Nat) (vz : z0) (q : t0 × Bool) (ih : Bool -> Bool -> Bool -> Bool -> Bool) (u00 u01 u10 u11 : Bool) : Bool :=
 let p:=q.1
 cond q.2
  (cond (Nat.beq (Nat.land p.wsConstMask w41) 0)
   (cond p.isS1
    (cond (or u01 u00)
     (z5 (Nat.land vz p.dom) fun mz =>
      cond (or (Nat.beq mz 0) (Nat.beq mz p.dom))
       true
       (ih u00 u01 false false))
     true)
    (cond (or u11 u10)
     (z5 (Nat.land vz p.dom) fun mz =>
      cond (or (Nat.beq mz 0) (Nat.beq mz p.dom))
       (cond (or u01 u00) (ih u00 u01 false false) true)
       (ih u00 u01 u10 u11))
     (ih u00 u01 u10 u11)))
   (cond p.isS1
    (cond u00 (ih true false false false) true)
    (cond (or u10 (or u01 u00)) (ih u00 u01 u10 false) true)))
  (cond (Nat.beq (Nat.land p.wsConstMask w41) 0)
   (z5 (Nat.land vz p.dom) fun mz =>
    cond (or (Nat.beq mz 0) (Nat.beq mz p.dom))
     true
     (cond p.isS1
      (cond (cond p.domOdd (g1 mz p.bank)
       (cond (g1 mz p.bank) true (z5 (Nat.xor mz p.dom) fun mzn => g1 mzn p.bank)))
       true
       (ih u00 u01 u10 u11))
      (ih u00 u01 u10 u11)))
   (cond p.isS1
    (cond (or u10 u00)
     (z5 (Nat.land vz p.dom) fun mz =>
      cond (or (Nat.beq mz 0) (Nat.beq mz p.dom))
       true
       (ih u00 false u10 false))
     true)
    (cond (or u11 u01)
     (z5 (Nat.land vz p.dom) fun mz =>
      cond (or (Nat.beq mz 0) (Nat.beq mz p.dom))
       (cond (or u10 u00) (ih u00 false u10 false) true)
       (ih u00 u01 u10 u11))
     (ih u00 u01 u10 u11))))
def k3 (w41 : Nat) (vz : z0) (ps : List (t0 × Bool)) (k : Bool -> Bool -> Bool -> Bool -> Bool) : Bool -> Bool -> Bool -> Bool -> Bool :=
 List.rec k (fun q _ ih => d48 w41 vz q ih) ps
theorem s7 (x i : Nat) : Nat.land (Nat.shiftRight x i) 1 = Nat.mod (Nat.div x (Nat.shiftLeft 1 i)) 2:=by
 have h1 : Nat.shiftRight x i = x / 2 ^ i:=Nat.shiftRight_eq_div_pow x i
 have h2 : Nat.div x (Nat.shiftLeft 1 i) = x / 2 ^ i:=by
  simp only [nat_div_eq,nat_shl_eq,Nat.shiftLeft_eq,Nat.one_mul]
 rw [h1,h2]
 apply Nat.eq_of_testBit_eq
 intro k
 cases k with
 | zero =>
  simp only [nat_land_eq,Nat.testBit_and,Nat.testBit_zero,nat_mod_eq]
  have hlt : (x / 2 ^ i) % 2 < 2:=Nat.mod_lt _ (by omega)
  rcases (show (x / 2 ^ i) % 2 = 0 \/ (x / 2 ^ i) % 2 = 1 by omega) with h | h <;> simp [h]
 | succ k' =>
  simp only [nat_land_eq,Nat.testBit_and,nat_mod_eq]
  have h1b : (1 : Nat).testBit (k' + 1) = false:=Nat.testBit_lt_two_pow (by
   have : 2 <= 2 ^ (k' + 1):=Nat.le_self_pow (by omega) 2; omega)
  have h2b : ((x / 2 ^ i) % 2).testBit (k' + 1) = false:=Nat.testBit_lt_two_pow (by
   have hlt : (x / 2 ^ i) % 2 < 2:=Nat.mod_lt _ (by omega)
   have : 2 <= 2 ^ (k' + 1):=Nat.le_self_pow (by omega) 2; omega)
  rw [h1b,h2b,Bool.and_false]
def x4 (d : Nat) (a b : z0) : z0 :=
 match d with
 | 0 => Nat.land a b
 | 1 => Nat.lor a b
 | 2 => Nat.xor a (Nat.land a b)
 | _ => Nat.xor b (Nat.land a b)
theorem t30 {mask a b : z0} (ha : z4 mask a) (hb : z4 mask b) {d : Nat} (hd : d < 4) : x4 d a b = d1 mask d a b:=by
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases h4 with rfl | rfl | rfl | rfl
 · rfl
 · rfl
 · exact (s36 ha).symm
 · exact (s35 hb).symm
theorem z34 (m idx : Nat) : Nat.beq (Nat.land m (Nat.shiftLeft 1 idx)) 0 = !Nat.beq (Nat.land (Nat.shiftRight m idx) 1) 1:=by
 have h1 : Nat.beq (Nat.land m (Nat.shiftLeft 1 idx)) 0 = !m.testBit idx:=by
  cases hb : m.testBit idx with
  | false =>
   have hz : Nat.land m (Nat.shiftLeft 1 idx) = 0:=by
    apply Nat.eq_of_testBit_eq; intro k
    rw [nat_land_eq,Nat.testBit_and,s3]
    by_cases hk : k = idx
    · subst hk; simp [hb]
    · simp [hk]
   rw [hz]; rfl
  | true =>
   have hne : Nat.land m (Nat.shiftLeft 1 idx) ≠ 0:=by
    intro h0
    have ht:=congrArg (fun x => x.testBit idx) h0
    rw [nat_land_eq,Nat.testBit_and,s3,hb] at ht
    simp at ht
   cases hq : Nat.beq (Nat.land m (Nat.shiftLeft 1 idx)) 0
   · rfl
   · exact absurd (Nat.beq_eq.mp hq) hne
 have h2 : Nat.beq (Nat.land (Nat.shiftRight m idx) 1) 1 = m.testBit idx:=by
  rw [s7, ← r1,g29]
 rw [h1,h2]
theorem n8 (k : Nat) : Nat.mul (Nat.shiftLeft 1 k) 2 = Nat.shiftLeft 1 (Nat.add k 1):=by
 simp only [nat_mul_eq,nat_shl_eq,nat_add_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_succ]
theorem e14 {mask dom va vb : z0} {d : Nat} (hd : d < 4) (hva : z4 mask va) (hvb : z4 mask vb) (ha : e4 dom va = true) (hb : e4 dom vb = true) : e4 dom (d1 mask d va vb) = true:=by
 simp only [z50,Bool.or_eq_true,Nat.beq_eq] at ha hb ⊢
 have hbit (w : z0) (hw : Nat.land w dom = 0 \/ Nat.land w dom = dom) (k : Nat) (hk : dom.testBit k = true) :
  (Nat.land w dom = 0 -> w.testBit k = false) /\ (Nat.land w dom = dom -> w.testBit k = true):=by
  constructor
  · intro h0
    have ht:=congrArg (fun x => x.testBit k) h0
    rw [nat_land_eq,Nat.testBit_and,hk,Bool.and_true] at ht
    simpa using ht
  · intro hd1
    have ht:=congrArg (fun x => x.testBit k) hd1
    rw [nat_land_eq,Nat.testBit_and,hk,Bool.and_true] at ht
    exact ht
 have hmk (w : z0) (hw : z4 mask w) (k : Nat) (ht : w.testBit k = true) : mask.testBit k = true:=by
  cases hm : mask.testBit k
  · exact absurd (g9 hw hm) (by rw [ht]; decide)
  · rfl
 have eq0 (h : ∀ k,dom.testBit k = true -> (d1 mask d va vb).testBit k = false) :
  Nat.land (d1 mask d va vb) dom = 0:=by
  apply Nat.eq_of_testBit_eq; intro k
  rw [nat_land_eq,Nat.testBit_and]
  cases hk : dom.testBit k
  · simp
  · simp [h k hk]
 have eqD (h : ∀ k,dom.testBit k = true -> (d1 mask d va vb).testBit k = true) :
  Nat.land (d1 mask d va vb) dom = dom:=by
  apply Nat.eq_of_testBit_eq; intro k
  rw [nat_land_eq,Nat.testBit_and]
  cases hk : dom.testBit k
  · simp
  · simp [h k hk]
 rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
 · left; apply eq0; intro k hk
   have hta:=(hbit va (Or.inl ha0) k hk).1 ha0
   have htb:=(hbit vb (Or.inl hb0) k hk).1 hb0
   rw [d9 hd hva hvb k]; interval_cases d <;> simp [hta,htb]
 · interval_cases d
   · left; apply eq0; intro k hk
     have hta:=(hbit va (Or.inl ha0) k hk).1 ha0
     rw [d9 (by omega) hva hvb k]; simp [hta]
   · right; apply eqD; intro k hk
     have htb:=(hbit vb (Or.inr hb1) k hk).2 hb1
     have htm:=hmk vb hvb k htb
     rw [d9 (by omega) hva hvb k]; simp [htm,htb]
   · left; apply eq0; intro k hk
     have hta:=(hbit va (Or.inl ha0) k hk).1 ha0
     rw [d9 (by omega) hva hvb k]; simp [hta]
   · right; apply eqD; intro k hk
     have hta:=(hbit va (Or.inl ha0) k hk).1 ha0
     have htb:=(hbit vb (Or.inr hb1) k hk).2 hb1
     have htm:=hmk vb hvb k htb
     rw [d9 (by omega) hva hvb k]; simp [htm,hta,htb]
 · interval_cases d
   · left; apply eq0; intro k hk
     have htb:=(hbit vb (Or.inl hb0) k hk).1 hb0
     rw [d9 (by omega) hva hvb k]; simp [htb]
   · right; apply eqD; intro k hk
     have hta:=(hbit va (Or.inr ha1) k hk).2 ha1
     have htm:=hmk va hva k hta
     rw [d9 (by omega) hva hvb k]; simp [htm,hta]
   · right; apply eqD; intro k hk
     have hta:=(hbit va (Or.inr ha1) k hk).2 ha1
     have htb:=(hbit vb (Or.inl hb0) k hk).1 hb0
     have htm:=hmk va hva k hta
     rw [d9 (by omega) hva hvb k]; simp [htm,hta,htb]
   · left; apply eq0; intro k hk
     have htb:=(hbit vb (Or.inl hb0) k hk).1 hb0
     rw [d9 (by omega) hva hvb k]; simp [htb]
 · interval_cases d
   · right; apply eqD; intro k hk
     have hta:=(hbit va (Or.inr ha1) k hk).2 ha1
     have htb:=(hbit vb (Or.inr hb1) k hk).2 hb1
     have htm:=hmk va hva k hta
     rw [d9 (by omega) hva hvb k]; simp [htm,hta,htb]
   · right; apply eqD; intro k hk
     have hta:=(hbit va (Or.inr ha1) k hk).2 ha1
     have htm:=hmk va hva k hta
     rw [d9 (by omega) hva hvb k]; simp [htm,hta]
   · left; apply eq0; intro k hk
     have htb:=(hbit vb (Or.inr hb1) k hk).2 hb1
     rw [d9 (by omega) hva hvb k]; simp [htb]
   · left; apply eq0; intro k hk
     have hta:=(hbit va (Or.inr ha1) k hk).2 ha1
     rw [d9 (by omega) hva hvb k]; simp [hta]
def d2 (p : n2) (z90 w38 w39 : Nat) (ka kb : Bool) (vz : z0) : Prop :=
 n5 p z90 w38 w39 ka kb vz = true ∨
 (Nat.add z90 p.paid < Nat.add p.bound p.wsConstCnt ∧
  ((ka = true /\ Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 = true ∧
   Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = false) ∨
   (kb = true /\ Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 = false ∧
    Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = true)))
theorem g18 {R : Type} {bank : List (d5 R)} {d : Nat} {fa fb : d5 R} (hd : d < 4) (ha : g7 bank fa) (hb : g7 bank fb) (hc : t4 fa \/ t4 fb) : g7 bank (y7 d fa fb):=by
 have h4 : d = 0 \/ d = 1 \/ d = 2 \/ d = 3:=by omega
 rcases hc with ⟨c,rfl⟩ | ⟨c,rfl⟩
 · rcases h4 with rfl | rfl | rfl | rfl <;> cases c
   · exact Or.inr (Or.inl ⟨false,funext fun x => by simp [y7,e3]⟩)
   · rw [show y7 0 (fun _ => true) fb = fb from funext fun x => by simp [y7,e3]]; exact hb
   · rw [show y7 1 (fun _ => false) fb = fb from funext fun x => by simp [y7,e3]]; exact hb
   · exact Or.inr (Or.inl ⟨true,funext fun x => by simp [y7,e3]⟩)
   · exact Or.inr (Or.inl ⟨false,funext fun x => by simp [y7,e3]⟩)
   · rw [show y7 2 (fun _ => true) fb = inv fb from funext fun x => by simp [y7,e3,inv]]; exact z40 hb
   · rw [show y7 3 (fun _ => false) fb = fb from funext fun x => by simp [y7,e3,inv]]; exact hb
   · exact Or.inr (Or.inl ⟨false,funext fun x => by simp [y7,e3,inv]⟩)
 · rcases h4 with rfl | rfl | rfl | rfl <;> cases c
   · exact Or.inr (Or.inl ⟨false,funext fun x => by simp [y7,e3]⟩)
   · rw [show y7 0 fa (fun _ => true) = fa from funext fun x => by simp [y7,e3]]; exact ha
   · rw [show y7 1 fa (fun _ => false) = fa from funext fun x => by simp [y7,e3]]; exact ha
   · exact Or.inr (Or.inl ⟨true,funext fun x => by simp [y7,e3]⟩)
   · rw [show y7 2 fa (fun _ => false) = fa from funext fun x => by simp [y7,e3,inv]]; exact ha
   · exact Or.inr (Or.inl ⟨false,funext fun x => by simp [y7,e3,inv]⟩)
   · exact Or.inr (Or.inl ⟨false,funext fun x => by simp [y7,e3,inv]⟩)
   · rw [show y7 3 fa (fun _ => true) = inv fa from funext fun x => by simp [y7,e3,inv]]; exact z40 ha
theorem g72 {mask : z0} {raw : List z0} {T : z0} {ws : List z0} {p : n2} (vp : z79 mask raw T ws p) {z90 w38 w39 d : Nat} {ka kb : Bool} (hnd : ws.Nodup) (ha : w38 < ws.length) (hb : w39 < ws.length) (hab : w38 < w39) (hd : d < 4) (p42 : ∀ w ∈ ws,z4 mask w) (p43 : d1 mask d (ws.getD w38 0) (ws.getD w39 0) ∉ ws) (hcut : d2 p z90 w38 w39 ka kb (d1 mask d (ws.getD w38 0) (ws.getD w39 0))) : let a:=ws.getD w38 0
 let b:=ws.getD w39 0
 let z:=d1 mask d a b
 let child:=z :: s4 ka a (s4 kb b ((ws.erase a).erase b))
 z56 mask T z90 child.toFinset:=by
 rcases hcut with hsc | ⟨hlt,hconst⟩
 · exact g17 vp hnd ha hb hab hd p42 p43 hsc
 · intro a b z child k hk run
   obtain ⟨c39,f,roots,bank,w66,hnc,hlo,p38,_,w67,hcm,p95⟩:=vp
   have ham : a ∈ ws:=by
    have : ws.getD w38 0 = ws[w38]:=by simp [List.getD_eq_getElem?_getD,ha]
    rw [show a = ws[w38] from this]; exact List.getElem_mem ha
   have hbm : b ∈ ws:=by
    have : ws.getD w39 0 = ws[w39]:=by simp [List.getD_eq_getElem?_getD,hb]
    rw [show b = ws[w39] from this]; exact List.getElem_mem hb
   have hne : a ≠ b:=by
    have ea : a = ws[w38]:=by simp [a,List.getD_eq_getElem?_getD,ha]
    have eb : b = ws[w39]:=by simp [b,List.getD_eq_getElem?_getD,hb]
    rw [ea,eb]; intro eq; exact Nat.ne_of_lt hab ((List.Nodup.getElem_inj_iff hnd).mp eq)
   have w87 : child.Nodup:=by
    let rest:=(ws.erase a).erase b
    have hrnd : rest.Nodup:=(hnd.erase a).erase b
    have har : a ∉ rest:=fun h => hnd.not_mem_erase (List.mem_of_mem_erase h)
    have hbr : b ∉ rest:=(hnd.erase a).not_mem_erase
    have hamid : a ∉ s4 kb b rest:=by cases kb <;> simp [s4,har,hne]
    refine List.nodup_cons.mpr ⟨?_,z22 ka a _ (z22 kb b _ hrnd hbr) hamid⟩
    intro hm
    have p43' : z ∉ ws:=p43
    rcases r9 hm with hza | hm
    · exact p43' (by rw [hza]; exact ham)
    rcases r9 hm with hzb | hm
    · exact p43' (by rw [hzb]; exact hbm)
    · exact p43' (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
   have w88 : child.countP (e4 p.dom) =
    ws.countP (e4 p.dom) -
     (if ka then 0 else if e4 p.dom a then 1 else 0) -
     (if kb then 0 else if e4 p.dom b then 1 else 0) +
     (if e4 p.dom z then 1 else 0):=by
    simp only [child,List.countP_cons,z77 (e4 p.dom) ws hnd a b ham hbm hne ka kb]
   have w89 (idx : Nat) (hi : idx < ws.length) :
    Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask idx) 1) 1 = e4 p.dom (ws.getD idx 0):=by
    have h:=hcm idx hi
    have hrel:=s7 p.wsConstMask idx
    rw [← h,hrel]; rfl
   have w90 : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 = e4 p.dom a:=w89 w38 ha
   have w91 : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = e4 p.dom b:=w89 w39 hb
   have w92 (w : z0) (hc : e4 p.dom w = true) : t4 (z8 f (r3 mask w)):=by
    rw [z50,Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq] at hc
    rcases hc with h0 | h1
    · exact ⟨false,z42 w66 h0⟩
    · exact ⟨true,z69 w66 h1⟩
   have w93 : ∀ w ∈ s4 ka a (s4 kb b ((ws.erase a).erase b)),w ∈ ws:=by
    intro w hw
    rcases r9 hw with rfl | hw
    · exact ham
    rcases r9 hw with rfl | hw
    · exact hbm
    · exact List.mem_of_mem_erase (List.mem_of_mem_erase hw)
   have w94 : t4 (z8 f (r3 mask a)) \/ t4 (z8 f (r3 mask b)):=by
    rcases hconst with ⟨_,h1,_⟩ | ⟨_,_,h2⟩
    · exact Or.inl (w92 a (w90 ▸ h1))
    · exact Or.inr (w92 b (w91 ▸ h2))
   have w95 : g7 bank (z8 f (r3 mask z)):=by
    change g7 bank (z8 f (r3 mask (d1 mask d a b)))
    rw [g28 hd (p42 a ham) (p42 b hbm),z68]
    exact g18 hd (w67 a ham) (w67 b hbm) w94
   have w96 : z67 bank ((child.map (r3 mask)).map (z8 f)):=by
    intro v hv
    obtain ⟨_,h1,rfl⟩:=List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h1
    rcases List.mem_cons.mp hw with rfl | hw'
    · exact w95
    · exact w67 w (w93 w hw')
   have rrun:=g10 run child w87 rfl
   have hcc:=u1 w66 child
   have pb:=y8 f rrun hnc p38 w96 hlo
   have hcnt_le : p.wsConstCnt <= child.countP (e4 p.dom):=by
    rw [p95,w88]
    rcases hconst with ⟨hka,h1,h2⟩ | ⟨hkb,h1,h2⟩
    · rw [hka, ← w91,h2]; simp
    · rw [hkb, ← w90,h1]; simp
   simp only [nat_add_eq] at hlt
   omega
theorem g27 (z90 : Nat) (ps : List n2) : ∀ fp ∈ r5 z90 ps,fp.pool ∈ ps /\ fp.dom = fp.pool.dom /\ fp.bank = fp.pool.bank /\ fp.wsConstMask = fp.pool.wsConstMask /\ Nat.add z90 fp.pool.paid <= Nat.add fp.pool.bound fp.pool.wsConstCnt /\ (fp.isS1 = true -> Nat.add z90 fp.pool.paid < Nat.add fp.pool.bound fp.pool.wsConstCnt) /\ fp.domOdd = Nat.beq (Nat.land fp.pool.dom 1) 1:=by
 induction ps with
 | nil => intro fp hfp; cases hfp
 | cons p ps ih =>
  intro fp hfp
  unfold r5 at hfp
  cases hlt : Nat.blt (Nat.add p.bound p.wsConstCnt) (Nat.add z90 p.paid) with
  | true =>
   rw [hlt] at hfp
   obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=ih fp hfp
   exact ⟨List.mem_cons_of_mem _ h1,h2,h3,h4,h5,h6,h7⟩
  | false =>
   rw [hlt] at hfp
   rcases List.mem_cons.mp hfp with rfl | hfp'
   · refine ⟨List.mem_cons_self,rfl,rfl,rfl, ?_,fun h => Nat.blt_eq.mp h,rfl⟩
     have hn : ¬ (Nat.add p.bound p.wsConstCnt < Nat.add z90 p.paid):=fun h => by
      rw [Nat.blt_eq.mpr h] at hlt; cases hlt
     simp only [nat_add_eq] at hn ⊢; omega
   · obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=ih fp hfp'
     exact ⟨List.mem_cons_of_mem _ h1,h2,h3,h4,h5,h6,h7⟩
theorem d46 (w38 : Nat) (ps : List t0) : ∀ q ∈ x0 (Nat.shiftLeft 1 w38) ps,q.1 ∈ ps /\ q.2 = Nat.beq (Nat.land (Nat.shiftRight q.1.wsConstMask w38) 1) 1:=by
 induction ps with
 | nil => intro q hq; cases hq
 | cons fp ps ih =>
  intro q hq
  unfold x0 at hq
  rcases List.mem_cons.mp hq with rfl | hq'
  · refine ⟨List.mem_cons_self, ?_⟩
    rw [z34,Bool.not_not]
  · obtain ⟨h1,h2⟩:=ih q hq'
    exact ⟨List.mem_cons_of_mem _ h1,h2⟩
theorem d3 {p : n2} {z90 w38 w39 : Nat} {vz : z0} (hle : Nat.add z90 p.paid <= Nat.add p.bound p.wsConstCnt) (ka kb : Bool) (p37 : let aC:=Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1
 let bC:=Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1
 let drop:=(if ka then 0 else if aC then 1 else 0) + (if kb then 0 else if bC then 1 else 0)
 let flat:=Nat.beq (Nat.land vz p.dom) 0 || Nat.beq (Nat.land vz p.dom) p.dom
 let inB:=g1 (Nat.land vz p.dom) p.bank ||
  (match Nat.beq (Nat.land p.dom 1) 1 with | true => false | false => g1 (Nat.xor (Nat.land vz p.dom) p.dom) p.bank)
 (flat = true /\ drop = 0) ∨
 (Nat.add z90 p.paid < Nat.add p.bound p.wsConstCnt ∧
  ((flat = true /\ drop <= 1) \/ (inB = true /\ drop = 0)))) :
 n5 p z90 w38 w39 ka kb vz = true:=by
 unfold n5
 rw [g0]
 have bitEq (idx : Nat) : Nat.mod (Nat.div p.wsConstMask (Nat.shiftLeft 1 idx)) 2 =
  if Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask idx) 1) 1 then 1 else 0:=by
  rw [← s7]
  have hlt : Nat.land (Nat.shiftRight p.wsConstMask idx) 1 < 2:=by
   rw [s7]; simp only [nat_mod_eq]; exact Nat.mod_lt _ (by omega)
  cases h : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask idx) 1) 1
  · have hne : Nat.land (Nat.shiftRight p.wsConstMask idx) 1 ≠ 1:=fun e => by rw [Nat.beq_eq.mpr e] at h; cases h
    simp only [Bool.false_eq_true,ite_false]; omega
  · simp only [ite_true]; exact Nat.beq_eq.mp h
 have h1:=bitEq w38
 have h2:=bitEq w39
 dsimp only at p37 ⊢
 simp only [Nat.blt_eq,nat_add_eq,nat_sub_eq] at hle p37 ⊢
 rcases p37 with ⟨p64,p65⟩ | ⟨hlt,(⟨p64,p65⟩ | ⟨w81,p65⟩)⟩
 · have hf' : (match Nat.beq (Nat.land vz p.dom) 0 with | true => true | false => Nat.beq (Nat.land vz p.dom) p.dom) = true:=by
    cases h0 : Nat.beq (Nat.land vz p.dom) 0
    · simp only [h0,Bool.false_or] at p64; exact p64
    · rfl
   rw [hf']; dsimp only
   cases ka <;> cases kb <;>
    cases ha : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 <;>
    cases hb : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;>
    simp only [h1,h2,ha,hb,Bool.false_eq_true,ite_true,ite_false] at p65 ⊢ <;> omega
 · have hf' : (match Nat.beq (Nat.land vz p.dom) 0 with | true => true | false => Nat.beq (Nat.land vz p.dom) p.dom) = true:=by
    cases h0 : Nat.beq (Nat.land vz p.dom) 0
    · simp only [h0,Bool.false_or] at p64; exact p64
    · rfl
   rw [hf']; dsimp only
   cases ka <;> cases kb <;>
    cases ha : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 <;>
    cases hb : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;>
    simp only [h1,h2,ha,hb,Bool.false_eq_true,ite_true,ite_false] at p65 ⊢ <;> omega
 · have hex0 : (match (match Nat.beq (Nat.land vz p.dom) 0 with | true => true | false => Nat.beq (Nat.land vz p.dom) p.dom) with
    | true => 0
    | false => match g1 (Nat.land vz p.dom) p.bank with
     | true => 0
     | false => match Nat.beq (Nat.land p.dom 1) 1 with
      | true => 1
      | false => match g1 (Nat.xor (Nat.land vz p.dom) p.dom) p.bank with | true => 0 | false => 1) = 0:=by
    cases h0 : Nat.beq (Nat.land vz p.dom) 0 <;> cases h1' : Nat.beq (Nat.land vz p.dom) p.dom <;>
     cases hcb : g1 (Nat.land vz p.dom) p.bank <;>
     cases hd1 : Nat.beq (Nat.land p.dom 1) 1 <;>
     cases hcx : g1 (Nat.xor (Nat.land vz p.dom) p.dom) p.bank <;>
     first
     | rfl
     | (exfalso; simp only [nat_land_eq,nat_xor_eq,Nat.and_one_is_mod] at hcb hd1 hcx; simp_all)
   rw [hex0]
   cases ka <;> cases kb <;>
    cases ha : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 <;>
    cases hb : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;>
    simp only [h1,h2,ha,hb,Bool.false_eq_true,ite_true,ite_false] at p65 ⊢ <;> omega
set_option maxHeartbeats 1200000 in
theorem z37 {z90 w38 w39 : Nat} {vz : z0} {k : Bool -> Bool -> Bool -> Bool -> Bool} (hk0 : k false false false false = true) : ∀ (ps : List (t0 × Bool)) (w70 : ∀ q ∈ ps,q.1.dom = q.1.pool.dom /\ q.1.bank = q.1.pool.bank /\ q.1.wsConstMask = q.1.pool.wsConstMask /\ Nat.add z90 q.1.pool.paid <= Nat.add q.1.pool.bound q.1.pool.wsConstCnt /\ (q.1.isS1 = true -> Nat.add z90 q.1.pool.paid < Nat.add q.1.pool.bound q.1.pool.wsConstCnt) /\ q.1.domOdd = Nat.beq (Nat.land q.1.pool.dom 1) 1 /\ q.2 = Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w38) 1) 1) (p24 : ∀ q ∈ ps,q.2 = true -> Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w39) 1) 1 = true -> (Nat.beq (Nat.land vz q.1.pool.dom) 0 || Nat.beq (Nat.land vz q.1.pool.dom) q.1.pool.dom) = true) (u00 u01 u10 u11 : Bool),k3 (Nat.shiftLeft 1 w39) vz ps k u00 u01 u10 u11 = true -> ∃ r00 r01 r10 r11,k r00 r01 r10 r11 = true /\ (u00 = true -> r00 = false -> ∃ q ∈ ps,d2 q.1.pool z90 w38 w39 false false vz) /\ (u01 = true -> r01 = false -> ∃ q ∈ ps,d2 q.1.pool z90 w38 w39 false true vz) /\ (u10 = true -> r10 = false -> ∃ q ∈ ps,d2 q.1.pool z90 w38 w39 true false vz) /\ (u11 = true -> r11 = false -> ∃ q ∈ ps,d2 q.1.pool z90 w38 w39 true true vz):=by
 intro ps
 induction ps with
 | nil =>
  intro _ _ u00 u01 u10 u11 h
  exact ⟨u00,u01,u10,u11,h,
   fun hu hr => (by rw [hu] at hr; cases hr),
   fun hu hr => (by rw [hu] at hr; cases hr),
   fun hu hr => (by rw [hu] at hr; cases hr),
   fun hu hr => (by rw [hu] at hr; cases hr)⟩
 | cons q ps ih =>
  intro w70 p24 u00 u01 u10 u11 h
  obtain ⟨fp,aC⟩:=q
  obtain ⟨p,dom,bank,wcm,isS1,domOdd⟩:=fp
  have hqInv:=w70 (⟨p,dom,bank,wcm,isS1,domOdd⟩,aC) List.mem_cons_self
  obtain ⟨c20,c21,c22,hle,hS1,hdo,haC⟩:=hqInv
  dsimp only at c20 c21 c22 hle hS1 hdo haC
  subst c20; subst c21; subst c22
  have c23:=fun q' hq' => w70 q' (List.mem_cons_of_mem _ hq')
  have c24:=fun q' hq' => p24 q' (List.mem_cons_of_mem _ hq')
  have p48 (u00' u01' u10' u11' : Bool)
   (p66 : k3 (Nat.shiftLeft 1 w39) vz ps k u00' u01' u10' u11' = true)
   (h00 : u00 = true -> u00' = false -> d2 p z90 w38 w39 false false vz)
   (h01 : u01 = true -> u01' = false -> d2 p z90 w38 w39 false true vz)
   (h10 : u10 = true -> u10' = false -> d2 p z90 w38 w39 true false vz)
   (h11 : u11 = true -> u11' = false -> d2 p z90 w38 w39 true true vz) :
   ∃ r00 r01 r10 r11,
    k r00 r01 r10 r11 = true ∧
    (u00 = true -> r00 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 false false vz) ∧
    (u01 = true -> r01 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 false true vz) ∧
    (u10 = true -> r10 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 true false vz) ∧
    (u11 = true -> r11 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 true true vz):=by
   obtain ⟨r00,r01,r10,r11,hk,hr00,hr01,hr10,hr11⟩:=ih c23 c24 u00' u01' u10' u11' p66
   refine ⟨r00,r01,r10,r11,hk, ?_, ?_, ?_, ?_⟩
   · intro hu hr; cases hu' : u00'
     · exact ⟨_,List.mem_cons_self,h00 hu hu'⟩
     · obtain ⟨q',hq',hs⟩:=hr00 hu' hr; exact ⟨q',List.mem_cons_of_mem _ hq',hs⟩
   · intro hu hr; cases hu' : u01'
     · exact ⟨_,List.mem_cons_self,h01 hu hu'⟩
     · obtain ⟨q',hq',hs⟩:=hr01 hu' hr; exact ⟨q',List.mem_cons_of_mem _ hq',hs⟩
   · intro hu hr; cases hu' : u10'
     · exact ⟨_,List.mem_cons_self,h10 hu hu'⟩
     · obtain ⟨q',hq',hs⟩:=hr10 hu' hr; exact ⟨q',List.mem_cons_of_mem _ hq',hs⟩
   · intro hu hr; cases hu' : u11'
     · exact ⟨_,List.mem_cons_self,h11 hu hu'⟩
     · obtain ⟨q',hq',hs⟩:=hr11 hu' hr; exact ⟨q',List.mem_cons_of_mem _ hq',hs⟩
  have p49
   (h00 : u00 = true -> d2 p z90 w38 w39 false false vz)
   (h01 : u01 = true -> d2 p z90 w38 w39 false true vz)
   (h10 : u10 = true -> d2 p z90 w38 w39 true false vz)
   (h11 : u11 = true -> d2 p z90 w38 w39 true true vz) :
   ∃ r00 r01 r10 r11,
    k r00 r01 r10 r11 = true ∧
    (u00 = true -> r00 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 false false vz) ∧
    (u01 = true -> r01 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 false true vz) ∧
    (u10 = true -> r10 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 true false vz) ∧
    (u11 = true -> r11 = false -> ∃ q' ∈ ((⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩ : t0),aC) :: ps,d2 q'.1.pool z90 w38 w39 true true vz) :=
   ⟨false,false,false,false,hk0,
    fun hu _ => ⟨_,List.mem_cons_self,h00 hu⟩,
    fun hu _ => ⟨_,List.mem_cons_self,h01 hu⟩,
    fun hu _ => ⟨_,List.mem_cons_self,h10 hu⟩,
    fun hu _ => ⟨_,List.mem_cons_self,h11 hu⟩⟩
  have p50 (p66 : k3 (Nat.shiftLeft 1 w39) vz ps k u00 u01 u10 u11 = true) :=
   p48 u00 u01 u10 u11 p66
    (fun a b => by rw [a] at b; cases b) (fun a b => by rw [a] at b; cases b)
    (fun a b => by rw [a] at b; cases b) (fun a b => by rw [a] at b; cases b)
  have c36 (hin : (cond domOdd (g1 (Nat.land vz p.dom) p.bank)
   (cond (g1 (Nat.land vz p.dom) p.bank) true (z5 (Nat.xor (Nat.land vz p.dom) p.dom) fun mzn => g1 mzn p.bank))) = true) :
   (g1 (Nat.land vz p.dom) p.bank ||
    (match Nat.beq (Nat.land p.dom 1) 1 with | true => false | false => g1 (Nat.xor (Nat.land vz p.dom) p.dom) p.bank)) = true:=by
   rw [hdo] at hin
   cases hd1 : Nat.beq (Nat.land p.dom 1) 1 with
   | true => rw [hd1] at hin; simp only [cond_true] at hin; rw [hin]; rfl
   | false =>
    rw [hd1] at hin
    cases hc1 : g1 (Nat.land vz p.dom) p.bank with
    | true => rfl
    | false => rw [hc1,g0] at hin; exact hin
  have c17 : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w38) 1) 1 = aC:=haC.symm
  have c19 : Nat.beq (Nat.land p.wsConstMask (Nat.shiftLeft 1 w39)) 0 = !Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 :=
   z34 p.wsConstMask w39
  change d48 (Nat.shiftLeft 1 w39) vz (⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩,aC) (k3 (Nat.shiftLeft 1 w39) vz ps k) u00 u01 u10 u11 = true at h
  unfold d48 at h
  dsimp only at h
  cases aC with
  | true =>
   cases hb0 : Nat.beq (Nat.land p.wsConstMask (Nat.shiftLeft 1 w39)) 0 with
   | true =>
    have hbC : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = false:=by
     rw [hb0] at c19; cases h' : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;> first | rfl | (rw [h'] at c19; cases c19)
    rw [hb0] at h; simp only [cond_true,cond_false] at h
    cases isS1 with
    | true =>
     have w80:=hS1 rfl
     have c31 : d2 p z90 w38 w39 true false vz:=Or.inr ⟨w80,Or.inl ⟨rfl,c17,hbC⟩⟩
     have c32 : d2 p z90 w38 w39 true true vz:=Or.inr ⟨w80,Or.inl ⟨rfl,c17,hbC⟩⟩
     cases c25 : or u01 u00 with
     | false =>
      have hu0 : u00 = false /\ u01 = false:=by cases u00 <;> cases u01 <;> simp [or] at c25 ⊢
      exact p49 (fun a => by rw [hu0.1] at a; cases a) (fun a => by rw [hu0.2] at a; cases a) (fun _ => c31) (fun _ => c32)
     | true =>
      rw [c25] at h; simp only [cond_true,g0] at h
      cases hfl : or (Nat.beq (Nat.land vz p.dom) 0) (Nat.beq (Nat.land vz p.dom) p.dom) with
      | true =>
       exact p49
        (fun _ => Or.inl (d3 hle false false (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => Or.inl (d3 hle false true (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => c31) (fun _ => c32)
      | false =>
       rw [hfl] at h; simp only [cond_false] at h
       exact p48 u00 u01 false false h
        (fun a b => by rw [a] at b; cases b) (fun a b => by rw [a] at b; cases b)
        (fun _ _ => c31) (fun _ _ => c32)
    | false =>
     cases c27 : or u11 u10 with
     | false => rw [c27] at h; exact p50 (by (try simp only [cond_true,cond_false] at h); exact h)
     | true =>
      rw [c27] at h; simp only [cond_true,cond_false] at h; rw [g0] at h
      cases hfl : or (Nat.beq (Nat.land vz p.dom) 0) (Nat.beq (Nat.land vz p.dom) p.dom) with
      | false => rw [hfl] at h; exact p50 (by (try simp only [cond_true,cond_false] at h); exact h)
      | true =>
       rw [hfl] at h; simp only [cond_true] at h
       have c31 : d2 p z90 w38 w39 true false vz :=
        Or.inl (d3 hle true false (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩))
       have c32 : d2 p z90 w38 w39 true true vz :=
        Or.inl (d3 hle true true (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩))
       cases c25 : or u01 u00 with
       | false =>
        have hu0 : u00 = false /\ u01 = false:=by cases u00 <;> cases u01 <;> simp [or] at c25 ⊢
        exact p49 (fun a => by rw [hu0.1] at a; cases a) (fun a => by rw [hu0.2] at a; cases a) (fun _ => c31) (fun _ => c32)
       | true =>
        rw [c25] at h; simp only [cond_true] at h
        exact p48 u00 u01 false false h
         (fun a b => by rw [a] at b; cases b) (fun a b => by rw [a] at b; cases b)
         (fun _ _ => c31) (fun _ _ => c32)
   | false =>
    have hbC : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = true:=by
     rw [hb0] at c19; cases h' : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;> first | rfl | (rw [h'] at c19; cases c19)
    have hfl:=p24 (⟨p,p.dom,p.bank,p.wsConstMask,isS1,domOdd⟩,true) List.mem_cons_self rfl hbC
    rw [hb0] at h; simp only [cond_true,cond_false] at h
    cases isS1 with
    | true =>
     have w80:=hS1 rfl
     have c30 : d2 p z90 w38 w39 false true vz :=
      Or.inl (d3 hle false true (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩))
     have c31 : d2 p z90 w38 w39 true false vz :=
      Or.inl (d3 hle true false (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩))
     have c32 : d2 p z90 w38 w39 true true vz :=
      Or.inl (d3 hle true true (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩))
     cases hu00 : u00 with
     | false =>
      exact ⟨false,false,false,false,hk0,
       (fun a _ => by cases a),
       (fun _ _ => ⟨_,List.mem_cons_self,c30⟩),
       (fun _ _ => ⟨_,List.mem_cons_self,c31⟩),
       (fun _ _ => ⟨_,List.mem_cons_self,c32⟩)⟩
     | true =>
      rw [hu00] at h; simp only [cond_true] at h
      obtain ⟨r00,r01,r10,r11,hk,hr00,hr01,hr10,hr11⟩:=ih c23 c24 true false false false h
      refine ⟨r00,r01,r10,r11,hk, ?_,fun _ _ => ⟨_,List.mem_cons_self,c30⟩,fun _ _ => ⟨_,List.mem_cons_self,c31⟩,fun _ _ => ⟨_,List.mem_cons_self,c32⟩⟩
      intro _ hr; obtain ⟨q',hq',hs⟩:=hr00 rfl hr; exact ⟨q',List.mem_cons_of_mem _ hq',hs⟩
    | false =>
     have c32 : d2 p z90 w38 w39 true true vz :=
      Or.inl (d3 hle true true (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩))
     cases c29 : or u10 (or u01 u00) with
     | false =>
      have hu0 : u00 = false /\ u01 = false /\ u10 = false:=by cases u00 <;> cases u01 <;> cases u10 <;> simp [or] at c29 ⊢
      exact p49 (fun a => by rw [hu0.1] at a; cases a) (fun a => by rw [hu0.2.1] at a; cases a) (fun a => by rw [hu0.2.2] at a; cases a) (fun _ => c32)
     | true =>
      rw [c29] at h; simp only [cond_true] at h
      exact p48 u00 u01 u10 false h
       (fun a b => by rw [a] at b; cases b) (fun a b => by rw [a] at b; cases b)
       (fun a b => by rw [a] at b; cases b) (fun _ _ => c32)
  | false =>
   cases hb0 : Nat.beq (Nat.land p.wsConstMask (Nat.shiftLeft 1 w39)) 0 with
   | true =>
    have hbC : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = false:=by
     rw [hb0] at c19; cases h' : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;> first | rfl | (rw [h'] at c19; cases c19)
    rw [hb0] at h; simp only [cond_true,cond_false] at h; rw [g0] at h
    cases hfl : or (Nat.beq (Nat.land vz p.dom) 0) (Nat.beq (Nat.land vz p.dom) p.dom) with
    | true =>
     exact p49
      (fun _ => Or.inl (d3 hle false false (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩)))
      (fun _ => Or.inl (d3 hle false true (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩)))
      (fun _ => Or.inl (d3 hle true false (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩)))
      (fun _ => Or.inl (d3 hle true true (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩)))
    | false =>
     rw [hfl] at h; simp only [cond_true,cond_false] at h
     cases isS1 with
     | false => exact p50 (by (try simp only [cond_true,cond_false] at h); exact h)
     | true =>
      have w80:=hS1 rfl
      cases hin : cond domOdd (g1 (Nat.land vz p.dom) p.bank)
       (cond (g1 (Nat.land vz p.dom) p.bank) true (z5 (Nat.xor (Nat.land vz p.dom) p.dom) fun mzn => g1 mzn p.bank)) with
      | false => rw [hin] at h; exact p50 (by (try simp only [cond_true,cond_false] at h); exact h)
      | true =>
       have w81:=c36 hin
       exact p49
        (fun _ => Or.inl (d3 hle false false (Or.inr ⟨w80,Or.inr ⟨w81,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => Or.inl (d3 hle false true (Or.inr ⟨w80,Or.inr ⟨w81,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => Or.inl (d3 hle true false (Or.inr ⟨w80,Or.inr ⟨w81,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => Or.inl (d3 hle true true (Or.inr ⟨w80,Or.inr ⟨w81,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
   | false =>
    have hbC : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 = true:=by
     rw [hb0] at c19; cases h' : Nat.beq (Nat.land (Nat.shiftRight p.wsConstMask w39) 1) 1 <;> first | rfl | (rw [h'] at c19; cases c19)
    rw [hb0] at h; simp only [cond_true,cond_false] at h
    cases isS1 with
    | true =>
     have w80:=hS1 rfl
     have c30 : d2 p z90 w38 w39 false true vz:=Or.inr ⟨w80,Or.inr ⟨rfl,c17,hbC⟩⟩
     have c32 : d2 p z90 w38 w39 true true vz:=Or.inr ⟨w80,Or.inr ⟨rfl,c17,hbC⟩⟩
     cases c26 : or u10 u00 with
     | false =>
      have hu0 : u00 = false /\ u10 = false:=by cases u00 <;> cases u10 <;> simp [or] at c26 ⊢
      exact p49 (fun a => by rw [hu0.1] at a; cases a) (fun _ => c30) (fun a => by rw [hu0.2] at a; cases a) (fun _ => c32)
     | true =>
      rw [c26] at h; simp only [cond_true,g0] at h
      cases hfl : or (Nat.beq (Nat.land vz p.dom) 0) (Nat.beq (Nat.land vz p.dom) p.dom) with
      | true =>
       exact p49
        (fun _ => Or.inl (d3 hle false false (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => c30)
        (fun _ => Or.inl (d3 hle true false (Or.inr ⟨w80,Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩⟩)))
        (fun _ => c32)
      | false =>
       rw [hfl] at h; simp only [cond_false] at h
       exact p48 u00 false u10 false h
        (fun a b => by rw [a] at b; cases b) (fun _ _ => c30)
        (fun a b => by rw [a] at b; cases b) (fun _ _ => c32)
    | false =>
     cases c28 : or u11 u01 with
     | false => rw [c28] at h; exact p50 (by (try simp only [cond_true,cond_false] at h); exact h)
     | true =>
      rw [c28] at h; simp only [cond_true,cond_false] at h; rw [g0] at h
      cases hfl : or (Nat.beq (Nat.land vz p.dom) 0) (Nat.beq (Nat.land vz p.dom) p.dom) with
      | false => rw [hfl] at h; exact p50 (by (try simp only [cond_true,cond_false] at h); exact h)
      | true =>
       rw [hfl] at h; simp only [cond_true] at h
       have c30 : d2 p z90 w38 w39 false true vz :=
        Or.inl (d3 hle false true (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩))
       have c32 : d2 p z90 w38 w39 true true vz :=
        Or.inl (d3 hle true true (Or.inl ⟨hfl,by simp only [c17,hbC,Bool.false_eq_true,ite_true,ite_false]; try decide⟩))
       cases c26 : or u10 u00 with
       | false =>
        have hu0 : u00 = false /\ u10 = false:=by cases u00 <;> cases u10 <;> simp [or] at c26 ⊢
        exact p49 (fun a => by rw [hu0.1] at a; cases a) (fun _ => c30) (fun a => by rw [hu0.2] at a; cases a) (fun _ => c32)
       | true =>
        rw [c26] at h; simp only [cond_true] at h
        exact p48 u00 false u10 false h
         (fun a b => by rw [a] at b; cases b) (fun _ _ => c30)
         (fun a b => by rw [a] at b; cases b) (fun _ _ => c32)
def g21 (mask : z0) (ws : List z0) (vz : z0) (r00 r01 r10 r11 : Bool) : Bool :=
 cond (or r11 (or r10 (or r01 r00)))
  (cond (Nat.beq vz 0) true (cond (Nat.beq vz mask) true (g1 vz ws)))
  true
def e20 (z9 : g5 Nat) (mask goal : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (w30 z90 : Nat) (ws : List z0) (w38 w39 : Nat) (va vb vz : z0) (d : Nat) (r00 r01 r10 r11 : Bool) : Bool :=
 cond (or r11 (or r10 (or r01 r00)))
  (cond (Nat.beq vz 0) true
   (cond (Nat.beq vz mask) true
    (cond (g1 vz ws) true
     (z5 (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul w38 16) w39) 4) d) 4) fun p14 =>
      cond (cond r11 (m8 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w39 p14 true true va vb vz) true)
       (cond (cond r10 (m8 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w39 p14 true false va vb vz) true)
        (cond (cond r01 (m8 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w39 p14 false true va vb vz) true)
         (cond r00 (m8 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w39 p14 false false va vb vz) true)
         false) false) false))))
  true
def f3 (z9 : g5 Nat) (mask goal : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 : Bool) (ws : List z0) (w38 w39 w41 : Nat) (va vb vz : z0) (d : Nat) (w51 w52 w53 w54 : Bool) : Bool :=
 cond g44
  (cond (Nat.beq vz 0) true (cond (Nat.beq vz mask) true (cond (g1 vz ws) true (not (Nat.beq vz goal)))))
  (match p11 with
  | [] => k3 w41 vz p12 (g21 mask ws vz) w51 w52 w53 w54
  | _ => k3 w41 vz p12 (e20 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w38 w39 va vb vz d) w51 w52 w53 w54)
def c5 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 : Bool) (ws : List z0) (w38 w39 w41 : Nat) (wa wb : g3) (f97 w44 : Nat) (d : Nat) (vz : z0) : Bool :=
 let w51:=Nat.beq (Nat.lor f97 w44) w31
 let w52:=Nat.beq (Nat.lor (Nat.lor f97 wb.sep) w44) w31
 let w53:=Nat.beq (Nat.lor (Nat.lor f97 wa.sep) w44) w31
 f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa.val wb.val vz d w51 w52 w53 true
def g22 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 : Bool) (ws : List z0) (w38 : Nat) (wa : g3) (p : g3 × Nat) (p16 w39 w41 : Nat) : Bool :=
 let wb:=p.1
 let f97:=Nat.lor p16 p.2
 let w45:=Nat.xor (Nat.land wa.pos wb.pos) (Nat.land wa.neg wb.neg)
 let w48:=Nat.xor wb.sep w45
 z5 (Nat.land wa.val wb.val) fun ab =>
  cond (c5 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa wb f97 w45 0 ab)
   (cond (z5 (Nat.lor wa.val wb.val) fun z1 => c5 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa wb f97 (Nat.xor wa.sep w48) 1 z1)
    (cond (z5 (Nat.xor wa.val ab) fun z2 => c5 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa wb f97 (Nat.xor wa.sep w45) 2 z2)
     (z5 (Nat.xor wb.val ab) fun z3 => c5 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa wb f97 w48 3 z3)
     false) false) false
def z17 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 : Bool) (ws : List z0) (w38 : Nat) (wa : g3) (bs : List (g3 × Nat)) : Nat -> Nat -> Nat -> Bool :=
 List.rec (fun _ _ _ => true)
  (fun p _ ih p16 w39 w41 =>
   cond (g22 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 wa p p16 w39 w41)
    (z5 (Nat.lor p16 p.1.sep) fun p15 => ih p15 (Nat.add w39 1) (Nat.mul w41 2))
    false)
  bs
def k9 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (pools : List t0) (w30 z90 : Nat) (g44 : Bool) (ws : List z0) (xs : List (g3 × Nat)) : Nat -> Nat -> Nat -> Bool :=
 List.rec (fun _ _ _ => true)
  (fun p tail ih pre w38 w40 =>
   w8 (x0 w40 pools) fun p12 =>
    cond (z17 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 p.1 tail pre (Nat.add w38 1) (Nat.mul w40 2))
     (z5 (Nat.lor pre p.1.sep) fun pre1 => ih pre1 (Nat.add w38 1) (Nat.mul w40 2))
     false)
  xs
def y3 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 w50 : Bool) (ws : List z0) (w38 w39 w41 : Nat) (va vb : z0) (f97 w42 w43 w44 : Nat) (d : Nat) (w49 : z0) : Bool :=
 cond w50
  (let w51:=Nat.beq (Nat.lor f97 w44) w31
   let w52:=Nat.beq (Nat.lor w43 w44) w31
   let w53:=Nat.beq (Nat.lor w42 w44) w31
   cond (or w53 (or w52 w51))
    (z5 w49 fun vz =>
     f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 va vb vz d w51 w52 w53 false)
    true)
  (cond (Nat.beq (Nat.lor f97 w44) w31)
   (z5 w49 fun vz =>
    f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 va vb vz d true false false false)
   true)
def d93 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 w50 : Bool) (ws : List z0) (w38 : Nat) (wa : g3) (p : g3 × Nat) (p16 w39 w41 : Nat) : Bool :=
 let wb:=p.1
 z5 (Nat.lor p16 p.2) fun f97 =>
  cond (Nat.beq f97 w31)
   (z5 (Nat.land wa.val wb.val) fun ab =>
    cond (f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa.val wb.val ab 0 true w50 w50 false)
     (cond (z5 (Nat.lor wa.val wb.val) fun z1 => f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa.val wb.val z1 1 true w50 w50 false)
      (cond (z5 (Nat.xor wa.val ab) fun z2 => f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa.val wb.val z2 2 true w50 w50 false)
       (z5 (Nat.xor wb.val ab) fun z3 => f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 w39 w41 wa.val wb.val z3 3 true w50 w50 false)
       false) false) false)
   (z5 (cond w50 (Nat.lor f97 wa.sep) 0) fun w42 =>
    z5 (cond w50 (Nat.lor f97 wb.sep) 0) fun w43 =>
     z5 (Nat.xor (Nat.land wa.pos wb.pos) (Nat.land wa.neg wb.neg)) fun w45 =>
      z5 (Nat.xor wb.sep w45) fun w48 =>
       z5 (Nat.xor wa.sep w48) fun w46 =>
        z5 (Nat.xor wa.sep w45) fun w47 =>
         z5 (Nat.land wa.val wb.val) fun ab =>
          cond (y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 w39 w41 wa.val wb.val f97 w42 w43 w45 0 ab)
           (cond (y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 w39 w41 wa.val wb.val f97 w42 w43 w46 1 (Nat.lor wa.val wb.val))
            (cond (y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 w39 w41 wa.val wb.val f97 w42 w43 w47 2 (Nat.xor wa.val ab))
             (y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 w39 w41 wa.val wb.val f97 w42 w43 w48 3 (Nat.xor wb.val ab))
             false) false) false)
def z86 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (p12 : List (t0 × Bool)) (w30 z90 : Nat) (g44 w50 : Bool) (ws : List z0) (w38 : Nat) (wa : g3) (bs : List (g3 × Nat)) : Nat -> Nat -> Nat -> Bool :=
 List.rec (fun _ _ _ => true)
  (fun p _ ih p16 w39 w41 =>
   cond (d93 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 wa p p16 w39 w41)
    (z5 (Nat.lor p16 p.1.sep) fun p15 => ih p15 (Nat.add w39 1) (Nat.mul w41 2))
    false)
  bs
def u6 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (p11 : List Nat) (pools : List t0) (w30 z90 : Nat) (g44 w50 : Bool) (ws : List z0) (xs : List (g3 × Nat)) : Nat -> Nat -> Nat -> Bool :=
 List.rec (fun _ _ _ => true)
  (fun p tail ih pre w38 w40 =>
   w8 (x0 w40 pools) fun p12 =>
    cond (z86 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 p.1 tail pre (Nat.add w38 1) (Nat.mul w40 2))
     (z5 (Nat.lor pre p.1.sep) fun pre1 => ih pre1 (Nat.add w38 1) (Nat.mul w40 2))
     false)
  xs
def w5 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (f98 : g5 e6) (f99 : Nat) (i : Nat) (st : Nat × List g3 × List c7) : Bool :=
 let (w35,ws,w36):=st
 w8 (ws.map g3.val) fun w37 =>
  match g1 goal w37 with
  | true => false
  | false =>
   match w35 with
   | 0 => true
   | z90 + 1 =>
    z5 ws.length fun p60 =>
    match Nat.ble p60 (Nat.add z90 2) with
    | false => true
    | true =>
     let nd:=g6 (0, [], []) p10 dag i
     let pools:=e7 f98 f99 w37 w36 nd.2.1
     match pools.any (fun p => Nat.blt (Nat.add (Nat.add z90 1) p.paid) (Nat.add p.bound p.wsConstCnt)) with
     | true => true
     | false =>
      let (p61,_):=t5 ws
      w8 (r5 z90 pools) fun p13 =>
       w8 nd.2.2 fun links =>
        cond (Nat.beq z90 0)
         (cond (Nat.ble (Nat.add p60 1) (Nat.add z90 1))
          (k9 z9 mask goal w31 sym count g16 g30 dag p10 links p13 i z90 true w37 p61 0 0 1)
          (cond (Nat.ble p60 (Nat.add z90 1))
           (u6 z9 mask goal w31 sym count g16 g30 dag p10 links p13 i z90 true true w37 p61 0 0 1)
           (u6 z9 mask goal w31 sym count g16 g30 dag p10 links p13 i z90 true false w37 p61 0 0 1)))
         (cond (Nat.ble (Nat.add p60 1) (Nat.add z90 1))
          (k9 z9 mask goal w31 sym count g16 g30 dag p10 links p13 i z90 false w37 p61 0 0 1)
          (cond (Nat.ble p60 (Nat.add z90 1))
           (u6 z9 mask goal w31 sym count g16 g30 dag p10 links p13 i z90 false true w37 p61 0 0 1)
           (u6 z9 mask goal w31 sym count g16 g30 dag p10 links p13 i z90 false false w37 p61 0 0 1)))
def t2 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (c40 : List g3) (dag : g5 g8) (p10 : Nat) (f98 : g5 e6) (f99 : Nat) (i : Nat) : Bool :=
 match d7 mask g16 c40 dag p10 (Nat.add g16 1) i with
 | none => false
 | some st => w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 i st
abbrev x6:=Nat × (Nat × List g3 × List c7)
def x3 (par : Nat) : List x6 -> List x6
 | [] => []
 | (k,st) :: rest => match Nat.beq k par with | true => (k,st) :: rest | false => x3 par rest
theorem z89 {par : Nat} : ∀ (c : List x6) (e : x6),e ∈ x3 par c -> e ∈ c:=by
 intro c; induction c with
 | nil => intro e h; cases h
 | cons x xs ih =>
  intro e h; unfold x3 at h
  cases hb : Nat.beq x.1 par
  · rw [hb] at h; exact List.mem_cons_of_mem _ (ih e h)
  · rw [hb] at h; exact h
theorem g71 {par : Nat} : ∀ (c : List x6) (e : x6) (rs : List x6),x3 par c = e :: rs -> e.1 = par:=by
 intro c; induction c with
 | nil => intro e rs h; cases h
 | cons x xs ih =>
  intro e rs h; unfold x3 at h
  cases hb : Nat.beq x.1 par
  · rw [hb] at h; exact ih e rs h
  · rw [hb] at h; injection h with he; subst he; exact Nat.beq_eq.mp hb
def c6 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (c40 : List g3) (g30 : List z0) (dag : g5 g8) (p10 : Nat) (f98 : g5 e6) (f99 : Nat) : Nat -> Nat -> List x6 -> Bool
 | _,0,_ => true
 | start,cnt + 1,w33 =>
  let res : Option ((Nat × List g3 × List c7) × List x6):=match start with
   | 0 => some ((g16,c40, []), [])
   | _ =>
    z5 (g6 (0, [], []) p10 dag start).1 fun pt =>
    let par:=Nat.div pt 4096
    let tok:=Nat.mod pt 4096
    match Nat.blt par start with
    | false => none
    | true =>
     let c1:=x3 par w33
     match c1 with
     | (_,pst) :: _ =>
      match n7 mask tok pst with
      | none => none
      | some st => some (st,c1)
     | [] =>
      match d7 mask g16 c40 dag p10 (Nat.add g16 1) start with
      | none => none
      | some st => some (st, [])
  match res with
  | none => false
  | some (st,p58) =>
   match w5 z9 mask goal w31 sym count g16 g30 dag p10 f98 f99 start st with
   | false => false
   | true => c6 z9 mask goal w31 sym count g16 c40 g30 dag p10 f98 f99 (Nat.add start 1) cnt ((start,st) :: p58)
def t9 (z9 : g5 Nat) (mask goal w31 : z0) (sym : Nat -> z0 -> z0) (count g16 : Nat) (c40 : List g3) (dag : g5 g8) (p10 : Nat) (f98 : g5 e6) (f99 : Nat) (start cnt : Nat) : Bool :=
 z5 mask fun mask =>
 z5 goal fun goal =>
 z5 w31 fun w31 =>
 w8 (c40.map g3.val) fun g30 =>
  c6 z9 mask goal w31 sym count g16 c40 g30 dag p10 f98 f99 start cnt []
theorem g12 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {c40 : List g3} {dag : g5 g8} {p10 : Nat} {f98 : g5 e6} {f99 : Nat} : ∀ (cnt start : Nat) (w33 : List x6),(∀ e ∈ w33,d7 mask g16 c40 dag p10 (Nat.add g16 1) e.1 = some e.2) -> c6 z9 mask goal w31 sym count g16 c40 (c40.map g3.val) dag p10 f98 f99 start cnt w33 = true -> ∀ i,start <= i -> i < start + cnt -> t2 z9 mask goal w31 sym count g16 c40 dag p10 f98 f99 i = true:=by
 intro cnt
 induction cnt with
 | zero => intro _ _ _ _ i h1 h2; omega
 | succ cnt ih =>
  intro start w33 p45 p47 i h1 h2
  unfold c6 at p47
  have p48 : ∃ st p58,
   d7 mask g16 c40 dag p10 (Nat.add g16 1) start = some st ∧
   (∀ e ∈ p58,d7 mask g16 c40 dag p10 (Nat.add g16 1) e.1 = some e.2) ∧
   w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 start st = true ∧
   c6 z9 mask goal w31 sym count g16 c40 (c40.map g3.val) dag p10 f98 f99 (Nat.add start 1) cnt ((start,st) :: p58) = true:=by
   cases start with
   | zero =>
    change (match w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 0 (g16,c40, []) with
     | false => false
     | true => c6 z9 mask goal w31 sym count g16 c40 (c40.map g3.val) dag p10 f98 f99 (Nat.add 0 1) cnt ((0,(g16,c40, [])) :: [])) = true at p47
    cases hcn : w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 0 (g16,c40, []) with
    | false => rw [hcn] at p47; cases p47
    | true => rw [hcn] at p47; exact ⟨(g16,c40, []), [],rfl,fun _ hm => (by cases hm),hcn,p47⟩
   | succ s' =>
    change (match (z5 (g6 (0, [], []) p10 dag (s' + 1)).1 fun pt =>
     match Nat.blt (Nat.div pt 4096) (s' + 1) with
     | false => none
     | true => match x3 (Nat.div pt 4096) w33 with
      | (_,pst) :: _ => match n7 mask (Nat.mod pt 4096) pst with
       | none => none | some st => some (st,x3 (Nat.div pt 4096) w33)
      | [] => match d7 mask g16 c40 dag p10 (Nat.add g16 1) (s' + 1) with
       | none => none | some st => some (st, [])) with
     | none => false
     | some (st,p58) => match w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 (s' + 1) st with
      | false => false | true => c6 z9 mask goal w31 sym count g16 c40 (c40.map g3.val) dag p10 f98 f99 (Nat.add (s' + 1) 1) cnt ((s' + 1,st) :: p58)) = true at p47
    rw [g0] at p47
    cases hblt : Nat.blt (Nat.div (g6 (0, [], []) p10 dag (s' + 1)).1 4096) (s' + 1) with
    | false => rw [hblt] at p47; cases p47
    | true =>
     rw [hblt] at p47; dsimp only at p47
     cases hpop : x3 (Nat.div (g6 (0, [], []) p10 dag (s' + 1)).1 4096) w33 with
     | nil =>
      rw [hpop] at p47; dsimp only at p47
      cases htr : d7 mask g16 c40 dag p10 (Nat.add g16 1) (s' + 1) with
      | none => rw [htr] at p47; cases p47
      | some st =>
       rw [htr] at p47; dsimp only at p47
       cases hcn : w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 (s' + 1) st with
       | false => rw [hcn] at p47; cases p47
       | true => rw [hcn] at p47; exact ⟨st, [],rfl,fun _ hm => (by cases hm),hcn,p47⟩
     | cons w34 rs =>
      obtain ⟨ek,pst⟩:=w34
      rw [hpop] at p47; dsimp only at p47
      cases happ : n7 mask (Nat.mod (g6 (0, [], []) p10 dag (s' + 1)).1 4096) pst with
      | none => rw [happ] at p47; cases p47
      | some st =>
       rw [happ] at p47; dsimp only at p47
       cases hcn : w5 z9 mask goal w31 sym count g16 (c40.map g3.val) dag p10 f98 f99 (s' + 1) st with
       | false => rw [hcn] at p47; cases p47
       | true =>
        rw [hcn] at p47
        have hek : ek = Nat.div (g6 (0, [], []) p10 dag (s' + 1)).1 4096 :=
         g71 w33 (ek,pst) rs hpop
        have p52 : d7 mask g16 c40 dag p10 (Nat.add g16 1) (Nat.div (g6 (0, [], []) p10 dag (s' + 1)).1 4096) = some pst:=by
         rw [← hek]; exact p45 (ek,pst) (z89 w33 _ (hpop ▸ List.mem_cons_self))
        have p51 : d7 mask g16 c40 dag p10 (Nat.add g16 1) (s' + 1) = some st:=by
         obtain ⟨hle,hmono⟩:=z36 mask g16 c40 dag p10 _ _ _ p52
         have hfp : pst.1 ≥ 1:=by
          obtain ⟨f0,w0,hi0⟩:=pst; unfold n7 at happ
          cases f0 with | zero => simp at happ | succ _ => omega
         have p53:=hmono g16 (by omega)
         have heq_n : Nat.add g16 1 = g16 + 1:=rfl
         rw [heq_n]; unfold d7; dsimp only
         have hblt' : Nat.blt (Nat.div (g6 (0, [], []) p10 dag (Nat.add s' 1)).1 4096) (Nat.add s' 1) = true:=hblt
         rw [hblt',p53]; exact happ
        refine ⟨st,(ek,pst) :: rs,p51,fun x hx => p45 x (z89 w33 x (hpop ▸ hx)),hcn,p47⟩
  obtain ⟨st,p58,htr_s,p44,hcn_s,p46⟩:=p48
  by_cases hi : i = start
  · subst hi; unfold t2; rw [htr_s]; exact hcn_s
  · have p45' : ∀ e ∈ (start,st) :: p58,d7 mask g16 c40 dag p10 (Nat.add g16 1) e.1 = some e.2:=by
     intro e he; rcases List.mem_cons.mp he with rfl | he'; exact htr_s; exact p44 e he'
    exact ih (Nat.add start 1) ((start,st) :: p58) p45' p46 i (by simp only [nat_add_eq]; omega) (by simp only [nat_add_eq]; omega)
def m0 (f : Nat -> Bool) (s n : Nat) : Prop:=∀ i,s <= i -> i < s + n -> f i = true
theorem w6 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {c40 : List g3} {dag : g5 g8} {p10 : Nat} {f98 : g5 e6} {f99 start cnt : Nat} (h : t9 z9 mask goal w31 sym count g16 c40 dag p10 f98 f99 start cnt = true) : m0 (t2 z9 mask goal w31 sym count g16 c40 dag p10 f98 f99) start cnt:=by
 unfold t9 at h; simp only [g0,k2] at h
 exact g12 cnt start [] (fun _ hm => by cases hm) h
theorem r33 {f : Nat -> Bool} (s l r : Nat) (a : m0 f s l) (b : m0 f (s + l) r) : m0 f s (l + r):=by
 intro i h1 h2
 by_cases h : i < s + l
 · exact a i h1 h
 · exact b i (by omega) (by omega)
theorem g31 (ws : List g3) (w38 w39 : Nat) (ha : w38 < ws.length) (hb : w39 < ws.length) (hab : w38 < w39) : let wa:=ws.getD w38 ⟨0,0,0,0⟩
 let wb:=ws.getD w39 ⟨0,0,0,0⟩
 let pre:=(ws.take w38).foldr (fun w acc => Nat.lor w.sep acc) 0
 let mid:=((ws.drop (w38 + 1)).take (w39 - w38 - 1)).foldr (fun w acc => Nat.lor w.sep acc) 0
 let suf:=(ws.drop (w39 + 1)).foldr (fun w acc => Nat.lor w.sep acc) 0
 ∀ (ka kb : Bool),(ws.map g3.val).Nodup →
  (u5 ws wa wb z ka kb).foldr (fun w acc => Nat.lor w.sep acc) 0 =
   Nat.lor (Nat.lor (Nat.lor (Nat.lor pre mid) suf)
    (Nat.lor (if ka then wa.sep else 0) (if kb then wb.sep else 0))) z.sep:=by
 intro wa wb pre mid suf ka kb hnd
 have hfold_bit : ∀ (l : List g3) (k : Nat),
  (l.foldr (fun w acc => Nat.lor w.sep acc) 0).testBit k = l.any (fun w => w.sep.testBit k):=by
  intro l k; induction l with
  | nil => simp
  | cons w ws ih =>
   change (Nat.lor w.sep (ws.foldr (fun w acc => Nat.lor w.sep acc) 0)).testBit k = _
   rw [nat_lor_eq,Nat.testBit_or,ih,List.any_cons]
 have hmem_erase : ∀ (l : List g3) (x : z0),(l.map g3.val).Nodup -> ∀ w,w ∈ w3 x l ↔ w ∈ l /\ w.val ≠ x:=by
  intro l x
  induction l with
  | nil => intro _ w; simp [w3]
  | cons u us ih =>
   intro hnd' w
   simp only [List.map_cons,List.nodup_cons] at hnd'
   simp only [w3]
   cases h : Nat.beq u.val x with
   | true =>
    have hux : u.val = x:=Nat.beq_eq.mp h
    constructor
    · intro hw
      refine ⟨List.mem_cons_of_mem _ hw, ?_⟩
      intro hwx
      exact hnd'.1 (hux ▸ hwx ▸ List.mem_map_of_mem hw)
    · rintro ⟨hw,hne⟩
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact absurd hux hne
      · exact hw'
   | false =>
    have hux : u.val ≠ x:=fun e => by rw [Nat.beq_eq.mpr e] at h; exact Bool.noConfusion h
    change w ∈ u :: w3 x us ↔ _
    rw [List.mem_cons,List.mem_cons,ih hnd'.2]
    constructor
    · rintro (rfl | ⟨hw,hne⟩)
      · exact ⟨Or.inl rfl,hux⟩
      · exact ⟨Or.inr hw,hne⟩
    · rintro ⟨rfl | hw,hne⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hw,hne⟩
 have hwa_eq : wa = ws[w38]:=by
  simp only [wa,List.getD_eq_getElem?_getD,ha,getElem?_pos,Option.getD_some]
 have hwb_eq : wb = ws[w39]:=by
  simp only [wb,List.getD_eq_getElem?_getD,hb,getElem?_pos,Option.getD_some]
 have hsplit : ws = ws.take w38 ++ [wa] ++ (ws.drop (w38 + 1)).take (w39 - w38 - 1) ++ [wb] ++ ws.drop (w39 + 1):=by
  have h1 : ws = ws.take w38 ++ ws[w38] :: ws.drop (w38 + 1):=by
   have:=(List.take_append_drop w38 ws).symm
   rwa [List.drop_eq_getElem_cons ha] at this
  have hb' : w39 - w38 - 1 < (ws.drop (w38 + 1)).length:=by simp; omega
  have h2 : ws.drop (w38 + 1) = (ws.drop (w38 + 1)).take (w39 - w38 - 1) ++
   (ws.drop (w38 + 1))[w39 - w38 - 1] :: (ws.drop (w38 + 1)).drop (w39 - w38 - 1 + 1):=by
   have:=(List.take_append_drop (w39 - w38 - 1) (ws.drop (w38 + 1))).symm
   rwa [List.drop_eq_getElem_cons hb'] at this
  have hidx : (ws.drop (w38 + 1))[w39 - w38 - 1] = wb:=by
   simp only [List.getElem_drop,hwb_eq]; congr 1; omega
  have hdrop2 : (ws.drop (w38 + 1)).drop (w39 - w38 - 1 + 1) = ws.drop (w39 + 1):=by
   rw [List.drop_drop]; congr 1; omega
  rw [hidx,hdrop2] at h2
  rw [← hwa_eq] at h1
  calc ws = ws.take w38 ++ wa :: ws.drop (w38 + 1):=h1
   _ = ws.take w38 ++ wa :: ((ws.drop (w38 + 1)).take (w39 - w38 - 1) ++ wb :: ws.drop (w39 + 1)) :=
    congrArg (fun t => ws.take w38 ++ wa :: t) h2
   _ = ws.take w38 ++ [wa] ++ (ws.drop (w38 + 1)).take (w39 - w38 - 1) ++ [wb] ++ ws.drop (w39 + 1):=by
    simp [List.append_assoc]
 apply Nat.eq_of_testBit_eq
 intro k
 rw [hfold_bit]
 dsimp only [pre,mid,suf]
 rw [nat_lor_eq,Nat.testBit_or,nat_lor_eq,Nat.testBit_or,nat_lor_eq,Nat.testBit_or,
  nat_lor_eq,Nat.testBit_or,nat_lor_eq,Nat.testBit_or,hfold_bit,hfold_bit,hfold_bit]
 have hrest_mem : ∀ w,w ∈ w3 wb.val (w3 wa.val ws) ↔
  w ∈ ws.take w38 \/ w ∈ (ws.drop (w38 + 1)).take (w39 - w38 - 1) \/ w ∈ ws.drop (w39 + 1):=by
  intro w
  have hnd1 : ((w3 wa.val ws).map g3.val).Nodup:=by
   rw [g20]; exact hnd.erase _
  rw [hmem_erase _ _ hnd1,hmem_erase _ _ hnd]
  constructor
  · rintro ⟨⟨hw,hna⟩,hnb⟩
    rw [hsplit] at hw
    simp only [List.mem_append,List.mem_singleton] at hw
    rcases hw with (((h1 | rfl) | h2) | rfl) | h3
    · exact Or.inl h1
    · exact absurd rfl hna
    · exact Or.inr (Or.inl h2)
    · exact absurd rfl hnb
    · exact Or.inr (Or.inr h3)
  · intro hor
    have hw : w ∈ ws:=by
     rw [hsplit]; simp only [List.mem_append]
     rcases hor with h1 | h2 | h3
     · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
     · exact Or.inl (Or.inl (Or.inr h2))
     · exact Or.inr h3
    have hnd_split:=hnd
    rw [hsplit,List.map_append,List.map_append,List.map_append,List.map_append] at hnd_split
    have hne_from : ∀ (l1 l2 : List g3) (u : g3),
     (l1.map g3.val ++ u.val :: l2.map g3.val).Nodup -> ∀ v ∈ l1 ++ l2,v.val ≠ u.val:=by
     intro l1 l2 u hnu v hv heq
     rw [List.nodup_append] at hnu
     rcases List.mem_append.mp hv with hv1 | hv2
     · exact hnu.2.2 _ (List.mem_map_of_mem hv1) _ (List.mem_cons_self) heq
     · exact (List.nodup_cons.mp hnu.2.1).1 (heq ▸ List.mem_map_of_mem hv2)
    refine ⟨⟨hw, ?_⟩, ?_⟩
    · have hndA : ((ws.take w38).map g3.val ++ wa.val :: ((ws.drop (w38 + 1)).take (w39 - w38 - 1) ++ [wb] ++ ws.drop (w39 + 1)).map g3.val).Nodup:=by
       simpa [List.map_append,List.append_assoc] using hnd_split
      apply hne_from _ _ wa hndA w
      simp only [List.mem_append]
      rcases hor with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl (Or.inl h2))
      · exact Or.inr (Or.inr h3)
    · have hndB : ((ws.take w38 ++ [wa] ++ (ws.drop (w38 + 1)).take (w39 - w38 - 1)).map g3.val ++ wb.val :: (ws.drop (w39 + 1)).map g3.val).Nodup:=by
       simpa [List.map_append,List.append_assoc] using hnd_split
      apply hne_from _ _ wb hndB w
      simp only [List.mem_append]
      rcases hor with h1 | h2 | h3
      · exact Or.inl (Or.inl (Or.inl h1))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
 apply Bool.eq_iff_iff.mpr
 simp only [u5,List.any_cons,Bool.or_eq_true,List.any_eq_true]
 constructor
 · rintro (hz | ⟨w,hw,hwk⟩)
   · exact Or.inr hz
   · left
     cases ka with
     | true =>
      simp only [s4,ite_true,List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact Or.inr (Or.inl (by simp [hwk]))
      · cases kb with
        | true =>
         simp only [s4,ite_true,List.mem_cons] at hw'
         rcases hw' with rfl | hw''
         · exact Or.inr (Or.inr (by simp [hwk]))
         · rcases (hrest_mem w).mp hw'' with h1 | h2 | h3
           · exact Or.inl (Or.inl (Or.inl ⟨w,h1,hwk⟩))
           · exact Or.inl (Or.inl (Or.inr ⟨w,h2,hwk⟩))
           · exact Or.inl (Or.inr ⟨w,h3,hwk⟩)
        | false =>
         simp only [s4,Bool.false_eq_true,ite_false] at hw'
         rcases (hrest_mem w).mp hw' with h1 | h2 | h3
         · exact Or.inl (Or.inl (Or.inl ⟨w,h1,hwk⟩))
         · exact Or.inl (Or.inl (Or.inr ⟨w,h2,hwk⟩))
         · exact Or.inl (Or.inr ⟨w,h3,hwk⟩)
     | false =>
      simp only [s4,Bool.false_eq_true,ite_false] at hw
      cases kb with
      | true =>
       simp only [s4,ite_true,List.mem_cons] at hw
       rcases hw with rfl | hw''
       · exact Or.inr (Or.inr (by simp [hwk]))
       · rcases (hrest_mem w).mp hw'' with h1 | h2 | h3
         · exact Or.inl (Or.inl (Or.inl ⟨w,h1,hwk⟩))
         · exact Or.inl (Or.inl (Or.inr ⟨w,h2,hwk⟩))
         · exact Or.inl (Or.inr ⟨w,h3,hwk⟩)
      | false =>
       simp only [s4,Bool.false_eq_true,ite_false] at hw
       rcases (hrest_mem w).mp hw with h1 | h2 | h3
       · exact Or.inl (Or.inl (Or.inl ⟨w,h1,hwk⟩))
       · exact Or.inl (Or.inl (Or.inr ⟨w,h2,hwk⟩))
       · exact Or.inl (Or.inr ⟨w,h3,hwk⟩)
 · rintro ((((⟨w,h1,hwk⟩ | ⟨w,h2,hwk⟩) | ⟨w,h3,hwk⟩) | (hka | hkb)) | hz)
   · right; refine ⟨w, ?_,hwk⟩
     have hm:=(hrest_mem w).mpr (Or.inl h1)
     cases ka <;> cases kb <;> simp [s4,hm]
   · right; refine ⟨w, ?_,hwk⟩
     have hm:=(hrest_mem w).mpr (Or.inr (Or.inl h2))
     cases ka <;> cases kb <;> simp [s4,hm]
   · right; refine ⟨w, ?_,hwk⟩
     have hm:=(hrest_mem w).mpr (Or.inr (Or.inr h3))
     cases ka <;> cases kb <;> simp [s4,hm]
   · cases ka with
     | false => simp at hka
     | true => right; exact ⟨wa,by simp [s4],by simpa using hka⟩
   · cases kb with
     | false => simp at hkb
     | true => right; exact ⟨wb,by cases ka <;> simp [s4],by simpa using hkb⟩
   · exact Or.inl hz
theorem e9 {a b : Bool} (h : cond a b false = true) : a = true /\ b = true:=by
 cases a <;> simp_all
theorem g58 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {g30 : List z0} {dag : g5 g8} {p10 : Nat} {p11 : List Nat} {p12 : List (t0 × Bool)} {w30 z90 : Nat} {g44 : Bool} {ws : List z0} {w38 : Nat} {wa : g3} : ∀ (bs : List (g3 × Nat)) (p16 w39 : Nat),z17 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 wa bs p16 w39 (Nat.shiftLeft 1 w39) = true -> ∀ j < bs.length, ∀ d < 4,let wb:=(bs.getD j (⟨0,0,0,0⟩,0)).1
 let sufB:=(bs.getD j (⟨0,0,0,0⟩,0)).2
 let mid:=(bs.take j).foldr (fun x acc => Nat.lor x.1.sep acc) 0
 let f97:=Nat.lor (Nat.lor p16 mid) sufB
 let p0:=Nat.land wa.pos wb.pos
 let n0:=Nat.land wa.neg wb.neg
 let w45:=Nat.xor p0 n0
 let w44:=match d with | 0 => w45 | 1 => Nat.xor wa.sep (Nat.xor wb.sep w45) | 2 => Nat.xor wa.sep w45 | _ => Nat.xor wb.sep w45
 let w49:=x4 d wa.val wb.val
 f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 (w39 + j) (Nat.shiftLeft 1 (w39 + j)) wa.val wb.val w49 d
  (Nat.beq (Nat.lor f97 w44) w31)
  (Nat.beq (Nat.lor (Nat.lor f97 wb.sep) w44) w31)
  (Nat.beq (Nat.lor (Nat.lor f97 wa.sep) w44) w31) true = true:=by
 intro bs
 induction bs with
 | nil => intro _ _ _ j hj; simp at hj
 | cons p bs ih =>
  obtain ⟨wb0,suf0⟩:=p
  intro p16 w39 h j hj d hd
  unfold z17 at h
  dsimp only at h
  obtain ⟨w26,w27⟩:=e9 h
  rw [g0,n8] at w27
  cases j with
  | zero =>
   have h0 : Nat.lor p16 0 = p16:=by
    apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or]
   unfold g22 at w26; dsimp only at w26
   rw [g0] at w26
   obtain ⟨hc0,hc123⟩:=e9 w26
   obtain ⟨hc1,hc23⟩:=e9 hc123
   obtain ⟨hc2,hc3⟩:=e9 hc23
   rw [g0] at hc1 hc2 hc3
   interval_cases d
   · simpa [h0,x4,c5] using hc0
   · simpa [h0,x4,c5] using hc1
   · simpa [h0,x4,c5] using hc2
   · simpa [h0,x4,c5] using hc3
  | succ j' =>
   have hj' : j' < bs.length:=by simp at hj; omega
   have w25 : Nat.lor (Nat.lor p16 wb0.sep) ((bs.take j').foldr (fun x acc => Nat.lor x.1.sep acc) 0) =
    Nat.lor p16 (Nat.lor wb0.sep ((bs.take j').foldr (fun x acc => Nat.lor x.1.sep acc) 0)):=by
    apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or,Bool.or_assoc]
   have p48 : w39 + (j' + 1) = Nat.add w39 1 + j':=by simp only [nat_add_eq]; omega
   have hrec:=ih (Nat.lor p16 wb0.sep) (Nat.add w39 1) w27 j' hj' d hd
   dsimp only at hrec ⊢
   simp only [List.getD_cons_succ,List.take_succ_cons,List.foldr_cons]
   rw [p48, ← w25]
   exact hrec
theorem g59 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {g30 : List z0} {dag : g5 g8} {p10 : Nat} {p11 : List Nat} {pools : List t0} {w30 z90 : Nat} {g44 : Bool} {ws : List z0} : ∀ (xs : List (g3 × Nat)) (pre w38 : Nat),k9 z9 mask goal w31 sym count g16 g30 dag p10 p11 pools w30 z90 g44 ws xs pre w38 (Nat.shiftLeft 1 w38) = true -> ∀ i j,i < j -> j < xs.length -> ∀ d < 4,let wa:=(xs.getD i (⟨0,0,0,0⟩,0)).1
 let wb:=(xs.getD j (⟨0,0,0,0⟩,0)).1
 let sufB:=(xs.getD j (⟨0,0,0,0⟩,0)).2
 let preI:=Nat.lor pre ((xs.take i).foldr (fun x acc => Nat.lor x.1.sep acc) 0)
 let mid:=((xs.drop (i + 1)).take (j - i - 1)).foldr (fun x acc => Nat.lor x.1.sep acc) 0
 let f97:=Nat.lor (Nat.lor preI mid) sufB
 let p0:=Nat.land wa.pos wb.pos
 let n0:=Nat.land wa.neg wb.neg
 let w45:=Nat.xor p0 n0
 let w44:=match d with | 0 => w45 | 1 => Nat.xor wa.sep (Nat.xor wb.sep w45) | 2 => Nat.xor wa.sep w45 | _ => Nat.xor wb.sep w45
 let w49:=x4 d wa.val wb.val
 let p12:=x0 (Nat.shiftLeft 1 (w38 + i)) pools
 f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws (w38 + i) (w38 + j) (Nat.shiftLeft 1 (w38 + j)) wa.val wb.val w49 d
  (Nat.beq (Nat.lor f97 w44) w31)
  (Nat.beq (Nat.lor (Nat.lor f97 wb.sep) w44) w31)
  (Nat.beq (Nat.lor (Nat.lor f97 wa.sep) w44) w31) true = true:=by
 intro xs
 induction xs with
 | nil => intro _ _ _ i j _ hj; simp at hj
 | cons p xs ih =>
  obtain ⟨wa0,_⟩:=p
  intro pre w38 h i j hij hj d hd
  change w8 (x0 (Nat.shiftLeft 1 w38) pools) (fun p12 =>
   cond (z17 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 wa0 xs pre (Nat.add w38 1) (Nat.mul (Nat.shiftLeft 1 w38) 2))
    (z5 (Nat.lor pre wa0.sep) fun pre1 => k9 z9 mask goal w31 sym count g16 g30 dag p10 p11 pools w30 z90 g44 ws xs pre1 (Nat.add w38 1) (Nat.mul (Nat.shiftLeft 1 w38) 2)) false) = true at h
  rw [k2,n8] at h
  obtain ⟨hB,hA⟩:=e9 h
  rw [g0] at hA
  cases i with
  | zero =>
   cases j with
   | zero => omega
   | succ j' =>
    have hj' : j' < xs.length:=by simp at hj; omega
    have h0' : Nat.lor pre 0 = pre:=by
     apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or]
    have p48 : w38 + (j' + 1) = Nat.add w38 1 + j':=by simp only [nat_add_eq]; omega
    simpa [h0',p48] using g58 xs pre (Nat.add w38 1) hB j' hj' d hd
  | succ i' =>
   cases j with
   | zero => omega
   | succ j' =>
    have hij' : i' < j':=by omega
    have hj' : j' < xs.length:=by simp at hj; omega
    have w25 : Nat.lor (Nat.lor pre wa0.sep) ((xs.take i').foldr (fun x acc => Nat.lor x.1.sep acc) 0) =
     Nat.lor pre (Nat.lor wa0.sep ((xs.take i').foldr (fun x acc => Nat.lor x.1.sep acc) 0)):=by
     apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or,Bool.or_assoc]
    have w23 : w38 + (i' + 1) = Nat.add w38 1 + i':=by simp only [nat_add_eq]; omega
    have w24 : w38 + (j' + 1) = Nat.add w38 1 + j':=by simp only [nat_add_eq]; omega
    have hrec:=ih (Nat.lor pre wa0.sep) (Nat.add w38 1) hA i' j' hij' hj' d hd
    dsimp only at hrec ⊢
    simp only [List.getD_cons_succ,List.take_succ_cons,List.foldr_cons,List.drop_succ_cons]
    have w12 : j' + 1 - (i' + 1 + 1) = j' - (i' + 1):=by omega
    rw [w23,w24, ← w25]
    simpa [w12] using hrec
theorem e10 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {g30 : List z0} {dag : g5 g8} {p10 : Nat} {p11 : List Nat} {p12 : List (t0 × Bool)} {w30 z90 : Nat} {g44 w50 : Bool} {ws : List z0} {w38 : Nat} {wa : g3} : ∀ (bs : List (g3 × Nat)) (p16 w39 : Nat),z86 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 wa bs p16 w39 (Nat.shiftLeft 1 w39) = true -> ∀ j < bs.length, ∀ d < 4,let wb:=(bs.getD j (⟨0,0,0,0⟩,0)).1
 let sufB:=(bs.getD j (⟨0,0,0,0⟩,0)).2
 let mid:=(bs.take j).foldr (fun x acc => Nat.lor x.1.sep acc) 0
 let f97:=Nat.lor (Nat.lor p16 mid) sufB
 let w42:=if w50 then Nat.lor f97 wa.sep else 0
 let w43:=if w50 then Nat.lor f97 wb.sep else 0
 let p0:=Nat.land wa.pos wb.pos
 let n0:=Nat.land wa.neg wb.neg
 let w45:=Nat.xor p0 n0
 let w44:=match d with | 0 => w45 | 1 => Nat.xor wa.sep (Nat.xor wb.sep w45) | 2 => Nat.xor wa.sep w45 | _ => Nat.xor wb.sep w45
 let w49:=x4 d wa.val wb.val
 (Nat.beq f97 w31 = true ∧
  f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws w38 (w39 + j) (Nat.shiftLeft 1 (w39 + j)) wa.val wb.val w49 d true w50 w50 false = true) ∨
 y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 (w39 + j) (Nat.shiftLeft 1 (w39 + j)) wa.val wb.val f97 w42 w43 w44 d w49 = true:=by
 intro bs
 induction bs with
 | nil => intro _ _ _ j hj; simp at hj
 | cons p bs ih =>
  obtain ⟨wb0,suf0⟩:=p
  intro p16 w39 h j hj d hd
  unfold z86 at h
  dsimp only at h
  obtain ⟨w26,w27⟩:=e9 h
  rw [g0,n8] at w27
  unfold d93 at w26; dsimp only at w26; rw [g0] at w26
  cases j with
  | zero =>
   have h0 : Nat.lor p16 0 = p16:=by
    apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or]
   cases w28 : Nat.beq (Nat.lor p16 suf0) w31 with
   | true =>
    rw [w28] at w26
    rw [g0] at w26
    obtain ⟨hc0,hc123⟩:=e9 w26
    obtain ⟨hc1,hc23⟩:=e9 hc123
    obtain ⟨hc2,hc3⟩:=e9 hc23
    rw [g0] at hc1 hc2 hc3
    left
    refine ⟨by simpa [h0] using w28, ?_⟩
    interval_cases d
    · simpa [x4] using hc0
    · simpa [x4] using hc1
    · simpa [x4] using hc2
    · simpa [x4] using hc3
   | false =>
    rw [w28] at w26
    simp only [g0] at w26
    obtain ⟨hc0,hc123⟩:=e9 w26
    obtain ⟨hc1,hc23⟩:=e9 hc123
    obtain ⟨hc2,hc3⟩:=e9 hc23
    right
    have w29 (x : Nat) : cond w50 x 0 = if w50 then x else 0:=by cases w50 <;> rfl
    interval_cases d
    · simpa [h0,x4,w29] using hc0
    · simpa [h0,x4,w29] using hc1
    · simpa [h0,x4,w29] using hc2
    · simpa [h0,x4,w29] using hc3
  | succ j' =>
   have hj' : j' < bs.length:=by simp at hj; omega
   have w25 : Nat.lor (Nat.lor p16 wb0.sep) ((bs.take j').foldr (fun x acc => Nat.lor x.1.sep acc) 0) =
    Nat.lor p16 (Nat.lor wb0.sep ((bs.take j').foldr (fun x acc => Nat.lor x.1.sep acc) 0)):=by
    apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or,Bool.or_assoc]
   have p48 : w39 + (j' + 1) = Nat.add w39 1 + j':=by simp only [nat_add_eq]; omega
   have hrec:=ih (Nat.lor p16 wb0.sep) (Nat.add w39 1) w27 j' hj' d hd
   dsimp only at hrec ⊢
   simp only [List.getD_cons_succ,List.take_succ_cons,List.foldr_cons]
   rw [p48, ← w25]
   exact hrec
theorem e11 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {g30 : List z0} {dag : g5 g8} {p10 : Nat} {p11 : List Nat} {pools : List t0} {w30 z90 : Nat} {g44 w50 : Bool} {ws : List z0} : ∀ (xs : List (g3 × Nat)) (pre w38 : Nat),u6 z9 mask goal w31 sym count g16 g30 dag p10 p11 pools w30 z90 g44 w50 ws xs pre w38 (Nat.shiftLeft 1 w38) = true -> ∀ i j,i < j -> j < xs.length -> ∀ d < 4,let wa:=(xs.getD i (⟨0,0,0,0⟩,0)).1
 let wb:=(xs.getD j (⟨0,0,0,0⟩,0)).1
 let sufB:=(xs.getD j (⟨0,0,0,0⟩,0)).2
 let preI:=Nat.lor pre ((xs.take i).foldr (fun x acc => Nat.lor x.1.sep acc) 0)
 let mid:=((xs.drop (i + 1)).take (j - i - 1)).foldr (fun x acc => Nat.lor x.1.sep acc) 0
 let f97:=Nat.lor (Nat.lor preI mid) sufB
 let w42:=if w50 then Nat.lor f97 wa.sep else 0
 let w43:=if w50 then Nat.lor f97 wb.sep else 0
 let p0:=Nat.land wa.pos wb.pos
 let n0:=Nat.land wa.neg wb.neg
 let w45:=Nat.xor p0 n0
 let w44:=match d with | 0 => w45 | 1 => Nat.xor wa.sep (Nat.xor wb.sep w45) | 2 => Nat.xor wa.sep w45 | _ => Nat.xor wb.sep w45
 let w49:=x4 d wa.val wb.val
 let p12:=x0 (Nat.shiftLeft 1 (w38 + i)) pools
 (Nat.beq f97 w31 = true ∧
  f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 g44 ws (w38 + i) (w38 + j) (Nat.shiftLeft 1 (w38 + j)) wa.val wb.val w49 d true w50 w50 false = true) ∨
 y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws (w38 + i) (w38 + j) (Nat.shiftLeft 1 (w38 + j)) wa.val wb.val f97 w42 w43 w44 d w49 = true:=by
 intro xs
 induction xs with
 | nil => intro _ _ _ i j _ hj; simp at hj
 | cons p xs ih =>
  obtain ⟨wa0,_⟩:=p
  intro pre w38 h i j hij hj d hd
  change w8 (x0 (Nat.shiftLeft 1 w38) pools) (fun p12 =>
   cond (z86 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 g44 w50 ws w38 wa0 xs pre (Nat.add w38 1) (Nat.mul (Nat.shiftLeft 1 w38) 2))
    (z5 (Nat.lor pre wa0.sep) fun pre1 => u6 z9 mask goal w31 sym count g16 g30 dag p10 p11 pools w30 z90 g44 w50 ws xs pre1 (Nat.add w38 1) (Nat.mul (Nat.shiftLeft 1 w38) 2)) false) = true at h
  rw [k2,n8] at h
  obtain ⟨hB,hA⟩:=e9 h
  rw [g0] at hA
  cases i with
  | zero =>
   cases j with
   | zero => omega
   | succ j' =>
    have hj' : j' < xs.length:=by simp at hj; omega
    have h0' : Nat.lor pre 0 = pre:=by
     apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or]
    have p48 : w38 + (j' + 1) = Nat.add w38 1 + j':=by simp only [nat_add_eq]; omega
    simpa [h0',p48] using e10 xs pre (Nat.add w38 1) hB j' hj' d hd
  | succ i' =>
   cases j with
   | zero => omega
   | succ j' =>
    have hij' : i' < j':=by omega
    have hj' : j' < xs.length:=by simp at hj; omega
    have w25 : Nat.lor (Nat.lor pre wa0.sep) ((xs.take i').foldr (fun x acc => Nat.lor x.1.sep acc) 0) =
     Nat.lor pre (Nat.lor wa0.sep ((xs.take i').foldr (fun x acc => Nat.lor x.1.sep acc) 0)):=by
     apply Nat.eq_of_testBit_eq; intro k; simp [nat_lor_eq,Nat.testBit_or,Bool.or_assoc]
    have w23 : w38 + (i' + 1) = Nat.add w38 1 + i':=by simp only [nat_add_eq]; omega
    have w24 : w38 + (j' + 1) = Nat.add w38 1 + j':=by simp only [nat_add_eq]; omega
    have hrec:=ih (Nat.lor pre wa0.sep) (Nat.add w38 1) hA i' j' hij' hj' d hd
    dsimp only at hrec ⊢
    simp only [List.getD_cons_succ,List.take_succ_cons,List.foldr_cons,List.drop_succ_cons]
    have w12 : j' + 1 - (i' + 1 + 1) = j' - (i' + 1):=by omega
    rw [w23,w24, ← w25]
    simpa [w12] using hrec
theorem t24 (U : Finset z0) (a b : z0) (hab : a ≠ b) : (if decide (a ∈ U) = true then insert a (if decide (b ∈ U) = true then insert b (((insert a (insert b U)).erase a).erase b) else ((insert a (insert b U)).erase a).erase b) else (if decide (b ∈ U) = true then insert b (((insert a (insert b U)).erase a).erase b) else ((insert a (insert b U)).erase a).erase b)) = U:=by
 ext u
 by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;>
 · simp only [ha,hb,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,
    Finset.mem_insert,Finset.mem_erase]
   by_cases hua : u = a
   · subst hua; simp [hab,ha]
   · by_cases hub : u = b
     · subst hub; simp [Ne.symm hab,hb]
     · simp [hua,hub]
theorem z16 {z9 : g5 Nat} {mask goal : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {g30 : List z0} {dag : g5 g8} {p10 : Nat} {p11 : List Nat} {p12 : List (t0 × Bool)} {w30 z90 : Nat} {ws : List z0} {w38 w39 d : Nat} {va vb vz : z0} {w51 w52 w53 w54 : Bool} (w70 : ∀ q ∈ p12,q.1.dom = q.1.pool.dom /\ q.1.bank = q.1.pool.bank /\ q.1.wsConstMask = q.1.pool.wsConstMask /\ Nat.add z90 q.1.pool.paid <= Nat.add q.1.pool.bound q.1.pool.wsConstCnt /\ (q.1.isS1 = true -> Nat.add z90 q.1.pool.paid < Nat.add q.1.pool.bound q.1.pool.wsConstCnt) /\ q.1.domOdd = Nat.beq (Nat.land q.1.pool.dom 1) 1 /\ q.2 = Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w38) 1) 1) (p24 : ∀ q ∈ p12,q.2 = true -> Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w39) 1) 1 = true -> (Nat.beq (Nat.land vz q.1.pool.dom) 0 || Nat.beq (Nat.land vz q.1.pool.dom) q.1.pool.dom) = true) (w71 : f3 z9 mask goal sym count g16 g30 dag p10 p11 p12 w30 z90 (Nat.beq z90 0) ws w38 w39 (Nat.shiftLeft 1 w39) va vb vz d w51 w52 w53 w54 = true) (h1 : vz ≠ 0) (h2 : vz ≠ mask) (h3 : vz ∉ ws) (ka kb : Bool) (hok : (if ka then (if kb then w54 else w53) else (if kb then w52 else w51)) = true) : (z90 = 0 /\ vz ≠ goal) \/ (0 < z90 /\ ((∃ q ∈ p12,d2 q.1.pool z90 w38 w39 ka kb vz) \/ m8 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w39 (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul w38 16) w39) 4) d) 4) ka kb va vb vz = true)):=by
 have hb1 : Nat.beq vz 0 = false:=by
  cases h : Nat.beq vz 0; rfl; exact absurd (Nat.beq_eq.mp h) h1
 have hb2 : Nat.beq vz mask = false:=by
  cases h : Nat.beq vz mask; rfl; exact absurd (Nat.beq_eq.mp h) h2
 have hb3 : g1 vz ws = false:=by
  cases h : g1 vz ws; rfl; exact absurd ((w9 _ _).mp h) h3
 unfold f3 at w71
 cases hcf : z90 with
 | zero =>
  rw [hcf] at w71
  change cond (Nat.beq vz 0) true (cond (Nat.beq vz mask) true (cond (g1 vz ws) true (not (Nat.beq vz goal)))) = true at w71
  rw [hb1,hb2,hb3] at w71
  left
  refine ⟨rfl,fun hgz => ?_⟩
  rw [hgz,Nat.beq_eq.mpr rfl] at w71
  cases w71
 | succ cf' =>
  rw [hcf] at w71
  have hzf : Nat.beq (cf' + 1) 0 = false:=rfl
  rw [hzf] at w71
  have w70' : ∀ q ∈ p12,
   q.1.dom = q.1.pool.dom ∧
   q.1.bank = q.1.pool.bank ∧
   q.1.wsConstMask = q.1.pool.wsConstMask ∧
   Nat.add (cf' + 1) q.1.pool.paid <= Nat.add q.1.pool.bound q.1.pool.wsConstCnt ∧
   (q.1.isS1 = true -> Nat.add (cf' + 1) q.1.pool.paid < Nat.add q.1.pool.bound q.1.pool.wsConstCnt) ∧
   q.1.domOdd = Nat.beq (Nat.land q.1.pool.dom 1) 1 ∧
   q.2 = Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w38) 1) 1:=by
   simpa [hcf] using w70
  right
  refine ⟨by omega, ?_⟩
  cases hnl : p11 with
  | nil =>
   rw [hnl] at w71
   obtain ⟨r00,r01,r10,r11,hk,hr00,hr01,hr10,hr11⟩ :=
    z37 (z90:=cf' + 1) (w38:=w38) (w39:=w39) (vz:=vz) (by rfl) p12 w70' p24 w51 w52 w53 w54 w71
   unfold g21 at hk
   have w97 : (or r11 (or r10 (or r01 r00))) = false:=by
    cases w99 : or r11 (or r10 (or r01 r00))
    · rfl
    · rw [w99,hb1,hb2,hb3] at hk; cases hk
   have w98 : r00 = false /\ r01 = false /\ r10 = false /\ r11 = false:=by
    cases r00 <;> cases r01 <;> cases r10 <;> cases r11 <;> simp [or] at w97 ⊢
   left
   cases ka <;> cases kb <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hok
   · exact hr00 hok w98.1
   · exact hr01 hok w98.2.1
   · exact hr10 hok w98.2.2.1
   · exact hr11 hok w98.2.2.2
  | cons e es =>
   rw [hnl] at w71
   obtain ⟨r00,r01,r10,r11,hk,hr00,hr01,hr10,hr11⟩ :=
    z37 (z90:=cf' + 1) (w38:=w38) (w39:=w39) (vz:=vz) (by rfl) p12 w70' p24 w51 w52 w53 w54 w71
   have p55 (r_cur : Bool)
    (p56 : (or r11 (or r10 (or r01 r00))) = true)
    (hrc : r_cur = true)
    (p57 : r_cur = if ka then (if kb then r11 else r10) else (if kb then r01 else r00)) :
    m8 z9 mask goal sym count g16 g30 dag p10 (e :: es) w30 (cf' + 1) ws w39
     (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul w38 16) w39) 4) d) 4) ka kb va vb vz = true:=by
    unfold e20 at hk
    rw [p56,hb1,hb2,hb3,g0] at hk
    obtain ⟨c10,c11⟩:=e9 hk
    obtain ⟨c12,c13⟩:=e9 c11
    obtain ⟨c14,c15⟩:=e9 c13
    cases ka <;> cases kb <;> simp only [Bool.false_eq_true,ite_true,ite_false] at p57 <;>
     subst p57 <;> simp only [hrc] at c15 c14 c12 c10
    · exact c15
    · exact c14
    · exact c12
    · exact c10
   cases ka <;> cases kb <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hok
   · cases hr : r00 with
     | false => left; exact hr00 hok hr
     | true => right; exact p55 r00 (by simp [hr]) hr rfl
   · cases hr : r01 with
     | false => left; exact hr01 hok hr
     | true => right; exact p55 r01 (by simp [hr]) hr rfl
   · cases hr : r10 with
     | false => left; exact hr10 hok hr
     | true => right; exact p55 r10 (by simp [hr]) hr rfl
   · cases hr : r11 with
     | false => left; exact hr11 hok hr
     | true => right; exact p55 r11 (by simp [hr]) hr rfl
theorem d94 {z9 : g5 Nat} {mask goal w31 : z0} {sym : Nat -> z0 -> z0} {count g16 : Nat} {g30 : List z0} {dag : g5 g8} {p10 : Nat} {p11 : List Nat} {p12 : List (t0 × Bool)} {w30 z90 : Nat} {w50 : Bool} {ws : List z0} {w38 w39 d : Nat} {va vb w49 : z0} {f97 w42 w43 w44 : Nat} (w70 : ∀ q ∈ p12,q.1.dom = q.1.pool.dom /\ q.1.bank = q.1.pool.bank /\ q.1.wsConstMask = q.1.pool.wsConstMask /\ Nat.add z90 q.1.pool.paid <= Nat.add q.1.pool.bound q.1.pool.wsConstCnt /\ (q.1.isS1 = true -> Nat.add z90 q.1.pool.paid < Nat.add q.1.pool.bound q.1.pool.wsConstCnt) /\ q.1.domOdd = Nat.beq (Nat.land q.1.pool.dom 1) 1 /\ q.2 = Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w38) 1) 1) (p24 : ∀ q ∈ p12,q.2 = true -> Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w39) 1) 1 = true -> (Nat.beq (Nat.land w49 q.1.pool.dom) 0 || Nat.beq (Nat.land w49 q.1.pool.dom) q.1.pool.dom) = true) (hop : y3 z9 mask goal w31 sym count g16 g30 dag p10 p11 p12 w30 z90 (Nat.beq z90 0) w50 ws w38 w39 (Nat.shiftLeft 1 w39) va vb f97 w42 w43 w44 d w49 = true) (h1 : w49 ≠ 0) (h2 : w49 ≠ mask) (h3 : w49 ∉ ws) (ka kb : Bool) (hok : (if ka then (if kb then false else (if w50 then Nat.beq (Nat.lor w42 w44) w31 else false)) else (if kb then (if w50 then Nat.beq (Nat.lor w43 w44) w31 else false) else Nat.beq (Nat.lor f97 w44) w31)) = true) : (z90 = 0 /\ w49 ≠ goal) \/ (0 < z90 /\ ((∃ q ∈ p12,d2 q.1.pool z90 w38 w39 ka kb w49) \/ m8 z9 mask goal sym count g16 g30 dag p10 p11 w30 z90 ws w39 (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul w38 16) w39) 4) d) 4) ka kb va vb w49 = true)):=by
 unfold y3 at hop
 cases hc1 : w50 with
 | true =>
  rw [hc1] at hop
  have hany : or (Nat.beq (Nat.lor w42 w44) w31) (or (Nat.beq (Nat.lor w43 w44) w31) (Nat.beq (Nat.lor f97 w44) w31)) = true:=by
   cases ka <;> cases kb <;> simp_all
  change cond (or (Nat.beq (Nat.lor w42 w44) w31) (or (Nat.beq (Nat.lor w43 w44) w31) (Nat.beq (Nat.lor f97 w44) w31))) _ true = true at hop
  rw [hany] at hop; rw [g0] at hop
  exact z16 w70 p24 hop h1 h2 h3 ka kb (by simpa [hc1] using hok)
 | false =>
  rw [hc1] at hop
  have h00 : Nat.beq (Nat.lor f97 w44) w31 = true:=by
   cases ka <;> cases kb <;> simp_all
  change cond (Nat.beq (Nat.lor f97 w44) w31) _ true = true at hop
  rw [h00] at hop; rw [g0] at hop
  have hok' : (if ka then (if kb then false else false) else (if kb then false else true)) = true:=by
   cases ka <;> cases kb <;> simp_all
  exact z16 w70 p24 hop h1 h2 h3 ka kb hok'
theorem r41 {mask T : z0} {sym : z0 -> z0} (hm : z4 z6 mask) (w68 : d4 mask T sym) : ∀ a b,z4 mask a -> z4 mask b -> sym a = sym b -> a = b:=by
 obtain ⟨f,w16,hfM,w17,_⟩:=w68
 intro a b ha hb eq
 refine w1 hm ha hb (fun r => ?_)
 obtain ⟨r',hr'⟩:=w16.2 r
 have h1:=(w17 a ha).2 r'
 have h2:=(w17 b hb).2 r'
 rw [eq] at h1
 rw [← hr', ← h1,h2]
set_option maxHeartbeats 800000 in
theorem t16 {z9 : g5 Nat} {mask goal : z0} {pairs : List (r8 × r8)} {sym : Nat -> z0 -> z0} {count g16 p10 f99 : Nat} {c40 : List g3} {dag : g5 g8} {f98 : g5 e6} (hm : z4 z6 mask) (p33 : ∀ p ∈ pairs,m3 mask goal p = true) (w68 : ∀ n,d4 mask goal (sym n)) (p30 : ∀ w ∈ c40,z4 mask w.val) (p31 : ∀ w ∈ c40,k0 pairs w) (p32 : (c40.map g3.val).Nodup) (p35 : ∀ i < count, ∀ ci ∈ (g6 (0, [], []) p10 dag i).2.1,t8 mask (c40.map g3.val) goal (g6 ⟨0,0, []⟩ f99 f98 ci)) (p34 : m0 (t2 z9 mask goal (Nat.sub (Nat.shiftLeft 1 pairs.length) 1) sym count g16 c40 dag p10 f98 f99) 0 count) : ∀ cap i st,i < count -> d7 mask g16 c40 dag p10 (Nat.add g16 1) i = some st -> st.1 = cap -> z56 mask goal cap (st.2.1.map g3.val).toFinset:=by
 intro cap
 induction cap using Nat.strong_induction_on with
 | ind cap ih =>
  intro i st hi htr hcap k hk run
  obtain ⟨w35,ws,w36⟩:=st
  dsimp only at hcap
  subst hcap
  obtain ⟨hM,hF,hNd⟩:=z93 p33 p30 p31 p32 _ _ _ htr
  dsimp only at hM hF hNd
  have hck:=p34 i (Nat.zero_le i) (by omega)
  unfold t2 at hck
  rw [htr] at hck
  unfold w5 at hck
  simp only [k2,g0] at hck
  cases p92 : g1 goal (ws.map g3.val) with
  | true => simp [p92] at hck
  | false =>
   rw [p92] at hck
   have p71 : goal ∉ ws.map g3.val:=fun hmem =>
    absurd ((w9 _ _).mpr hmem) (by simp [p92])
   cases w35 with
   | zero =>
    have hk0 : k = 0:=by omega
    subst hk0
    obtain ⟨heq,_⟩:=run
    have hmem : goal ∈ (ws.map g3.val).toFinset:=by rw [heq]; simp
    exact p71 (List.mem_toFinset.mp hmem)
   | succ z90 =>
    dsimp only at hck
    have hsz : (ws.map g3.val).length <= z90 + 2:=by
     have hs:=g15 run
     rw [List.toFinset_card_of_nodup hNd] at hs
     have hkle : k <= z90 + 1:=hk
     omega
    have hble : Nat.ble ws.length (Nat.add z90 2) = true:=by
     rw [Nat.ble_eq]; rw [List.length_map] at hsz; simp only [nat_add_eq]; omega
    rw [hble] at hck
    dsimp only at hck
    have hsf : (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1).any
     (fun p => Nat.blt (Nat.add (Nat.add z90 1) p.paid) (Nat.add p.bound p.wsConstCnt)) = false:=by
     cases hself : (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1).any
      (fun p => Nat.blt (Nat.add (Nat.add z90 1) p.paid) (Nat.add p.bound p.wsConstCnt)) with
     | false => rfl
     | true =>
      rw [List.any_eq_true] at hself
      obtain ⟨mp,hmp_mem,c41⟩:=hself
      have hvp:=k4 (ws.map g3.val) w36 _ (p35 i hi) mp hmp_mem
      exact absurd run (g38 hvp hNd c41 k (by simpa [nat_add_eq] using hk))
    rw [hsf] at hck
    dsimp only at hck
    cases k with
    | zero =>
     obtain ⟨heq,_⟩:=run
     have hmem : goal ∈ (ws.map g3.val).toFinset:=by rw [heq]; simp
     exact p71 (List.mem_toFinset.mp hmem)
    | succ k' =>
     obtain ⟨U,x,y,d0,hd0,hSeq,hpx,hpy,hxy,hfresh0,tail0⟩:=run
     have hx_mem : x ∈ ws.map g3.val:=List.mem_toFinset.mp (hSeq ▸ Finset.mem_insert_self _ _)
     have hy_mem : y ∈ ws.map g3.val:=List.mem_toFinset.mp (hSeq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
     have hidx_ne : (ws.map g3.val).idxOf x ≠ (ws.map g3.val).idxOf y:=by
      intro heq
      have h1 : (ws.map g3.val)[(ws.map g3.val).idxOf x]'(List.idxOf_lt_length_of_mem hx_mem) = x :=
       List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_mem)
      have h2 : (ws.map g3.val)[(ws.map g3.val).idxOf y]'(List.idxOf_lt_length_of_mem hy_mem) = y :=
       List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_mem)
      have h12 : (ws.map g3.val)[(ws.map g3.val).idxOf x]'(List.idxOf_lt_length_of_mem hx_mem) =
       (ws.map g3.val)[(ws.map g3.val).idxOf y]'(List.idxOf_lt_length_of_mem hy_mem):=by
       congr 1
      exact hxy (h1.symm.trans (h12.trans h2))
     have p48 : ∃ (w38 w39 d : Nat),w38 < w39 /\ w39 < ws.length /\ d < 4 ∧
      let wa:=ws.getD w38 ⟨0,0,0,0⟩
      let wb:=ws.getD w39 ⟨0,0,0,0⟩
      wa.val ≠ wb.val ∧
      (ws.map g3.val).toFinset = insert wa.val (insert wb.val U) ∧
      d1 mask d wa.val wb.val ∉ ws.map g3.val ∧
      r4 mask (d1 mask d wa.val wb.val) ∧
      x7 mask goal k' (insert (d1 mask d wa.val wb.val) U):=by
      have hix:=List.idxOf_lt_length_of_mem hx_mem
      have hiy:=List.idxOf_lt_length_of_mem hy_mem
      have hgx : (ws.getD ((ws.map g3.val).idxOf x) ⟨0,0,0,0⟩).val = x:=by
       have h1 : (ws.map g3.val)[(ws.map g3.val).idxOf x]'hix = x:=List.getElem_idxOf hix
       have hix' : (ws.map g3.val).idxOf x < ws.length:=by simpa using hix
       simp only [List.getD_eq_getElem?_getD,hix',getElem?_pos,Option.getD_some]
       rw [← List.getElem_map (f:=g3.val)]; exact h1
      have hgy : (ws.getD ((ws.map g3.val).idxOf y) ⟨0,0,0,0⟩).val = y:=by
       have h1 : (ws.map g3.val)[(ws.map g3.val).idxOf y]'hiy = y:=List.getElem_idxOf hiy
       have hiy' : (ws.map g3.val).idxOf y < ws.length:=by simpa using hiy
       simp only [List.getD_eq_getElem?_getD,hiy',getElem?_pos,Option.getD_some]
       rw [← List.getElem_map (f:=g3.val)]; exact h1
      have p43' : d1 mask d0 x y ∉ ws.map g3.val:=fun hm =>
       hfresh0 (hSeq ▸ List.mem_toFinset.mpr hm)
      have c35:=z99 tail0 _ (Finset.mem_insert_self _ _)
      rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
      · refine ⟨(ws.map g3.val).idxOf x,(ws.map g3.val).idxOf y,d0,hlt,by simpa using hiy,hd0, ?_⟩
        simp only [hgx,hgy]
        exact ⟨hxy,hSeq,p43',c35,tail0⟩
      · refine ⟨(ws.map g3.val).idxOf y,(ws.map g3.val).idxOf x,g32 d0,hgt,by simpa using hix,s34 hd0, ?_⟩
        simp only [hgx,hgy, ← t78 hd0]
        exact ⟨hxy.symm,by rw [hSeq,Finset.insert_comm],p43',c35,tail0⟩
     obtain ⟨w38,w39,d,hab,hb,hd,hne,hSeq',p43,c35,tail⟩:=p48
     have ha : w38 < ws.length:=by omega
     let wa:=ws.getD w38 ⟨0,0,0,0⟩
     let wb:=ws.getD w39 ⟨0,0,0,0⟩
     let wz:=f8 mask d wa wb
     let ka:=decide (wa.val ∈ U)
     let kb:=decide (wb.val ∈ U)
     let child:=u5 ws wa wb wz ka kb
     have p20 : (child.map g3.val).toFinset = insert (d1 mask d wa.val wb.val) U:=by
      rw [f5,s9]
      simp only [List.toFinset_cons,d91]
      have he1 : ((ws.map g3.val).erase wa.val).toFinset = (ws.map g3.val).toFinset.erase wa.val:=by
       ext u; simp [hNd.mem_erase_iff]
      have he2 : (((ws.map g3.val).erase wa.val).erase wb.val).toFinset =
       ((ws.map g3.val).toFinset.erase wa.val).erase wb.val:=by
       ext u
       rw [List.mem_toFinset,(hNd.erase _).mem_erase_iff,Finset.mem_erase, ← List.mem_toFinset,he1]
      rw [he2,hSeq']
      exact congrArg (insert (d1 mask d wa.val wb.val)) (t24 U wa.val wb.val hne)
     have p77 : wa ∈ ws:=by
      simp only [wa,List.getD_eq_getElem?_getD,ha,getElem?_pos,Option.getD_some]
      exact List.getElem_mem ha
     have p78 : wb ∈ ws:=by
      simp only [wb,List.getD_eq_getElem?_getD,hb,getElem?_pos,Option.getD_some]
      exact List.getElem_mem hb
     have w72 : (child.map g3.val).Nodup:=by
      rw [f5,s9]
      let rest:=((ws.map g3.val).erase wa.val).erase wb.val
      have hrnd : rest.Nodup:=(hNd.erase _).erase _
      have har : wa.val ∉ rest:=fun hm => hNd.not_mem_erase (List.mem_of_mem_erase hm)
      have hbr : wb.val ∉ rest:=(hNd.erase _).not_mem_erase
      have hamid : wa.val ∉ s4 kb wb.val rest:=by
       cases kb
       · simp only [s4,Bool.false_eq_true,ite_false]; exact har
       · simp only [s4,ite_true,List.mem_cons,not_or]; exact ⟨hne,har⟩
      refine List.nodup_cons.mpr ⟨?_,z22 ka wa.val _ (z22 kb wb.val _ hrnd hbr) hamid⟩
      intro hm
      rcases r9 hm with hza | hm'
      · exact p43 (by rw [hza]; exact List.mem_map_of_mem p77)
      rcases r9 hm' with hzb | hm''
      · exact p43 (by rw [hzb]; exact List.mem_map_of_mem p78)
      · exact p43 (List.mem_of_mem_erase (List.mem_of_mem_erase hm''))
     have hchildLen : child.length <= z90 + 1:=by
      have hsz':=g15 tail
      rw [← p20] at hsz'
      rw [List.toFinset_card_of_nodup w72,List.length_map] at hsz'
      omega
     have hclen_eq : child.length = ws.length - 1 + (if ka then 1 else 0) + (if kb then 1 else 0):=by
      have p79 : wa.val ∈ ws.map g3.val:=List.mem_map_of_mem p77
      have p80 : wb.val ∈ (ws.map g3.val).erase wa.val :=
       (List.mem_erase_of_ne hne.symm).mpr (List.mem_map_of_mem p78)
      have hl : (child.map g3.val).length = child.length:=List.length_map _
      rw [← hl,f5]
      have h1:=List.length_erase_of_mem p79
      have h2:=List.length_erase_of_mem p80
      have hws2 : 2 <= ws.length:=by omega
      cases ka <;> cases kb <;> simp only [s4,List.length_cons,List.length_map,ite_true,ite_false,Bool.false_eq_true,h1,h2] at h1 h2 ⊢ <;> omega
     have p22 : ∀ w ∈ child,k0 pairs w:=by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact z24 p33 (hF wa p77) (hF wb p78) (hM wa p77) (hM wb p78) d hd
      rcases r9 hw' with rfl | hw''
      · exact hF wa p77
      rcases r9 hw'' with rfl | hw'''
      · exact hF wb p78
      · have hsub1 : ∀ x (l : List g3), ∀ u ∈ w3 x l,u ∈ l:=by
         intro x l; induction l with
         | nil => intro u hu; cases hu
         | cons y ys ihy =>
          intro u hu; simp only [w3] at hu
          cases hbeq : Nat.beq y.val x
          · rw [hbeq] at hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ihy u hu')
          · rw [hbeq] at hu
            exact List.mem_cons_of_mem _ hu
        exact hF w (hsub1 _ _ _ (hsub1 _ _ _ hw'''))
     have hsep:=e24 p33 p22 (p20.symm ▸ tail)
     have p27:=g31 (z:=wz) ws w38 w39 ha hb hab ka kb hNd
     have hwsA:=z87 ws w38 ha
     have hwsB:=z87 ws w39 hb
     have p28 : ((t5 ws).1.take w38).foldr (fun x acc => Nat.lor x.1.sep acc) 0 =
      (ws.take w38).foldr (fun w acc => Nat.lor w.sep acc) 0:=by
      have : ∀ (l : List g3) (m : Nat),((t5 l).1.take m).foldr (fun x acc => Nat.lor x.1.sep acc) 0 =
       (l.take m).foldr (fun w acc => Nat.lor w.sep acc) 0:=by
       intro l; induction l with
       | nil => intro m; simp [t5]
       | cons u us ihu =>
        intro m; cases m with
        | zero => simp [t5,g0]
        | succ m' => simp only [t5,g0,List.take_succ_cons,List.foldr_cons,ihu m']
      exact this ws w38
     have p29 : (((t5 ws).1.drop (w38 + 1)).take (w39 - w38 - 1)).foldr (fun x acc => Nat.lor x.1.sep acc) 0 =
      ((ws.drop (w38 + 1)).take (w39 - w38 - 1)).foldr (fun w acc => Nat.lor w.sep acc) 0:=by
      have hmap : ∀ l : List g3,(t5 l).1.map Prod.fst = l:=by
       intro l
       induction l with
       | nil => rfl
       | cons u us ihu =>
        simp only [t5,g0,List.map_cons]
        exact congrArg (u :: ·) ihu
      have h1 : ∀ (l : List (g3 × Nat)),l.foldr (fun x acc => Nat.lor x.1.sep acc) 0 =
       (l.map Prod.fst).foldr (fun w acc => Nat.lor w.sep acc) 0:=by
       intro l; induction l with
       | nil => rfl
       | cons x xs ihx =>
        change Nat.lor x.1.sep (xs.foldr (fun x acc => Nat.lor x.1.sep acc) 0) =
         Nat.lor x.1.sep ((xs.map Prod.fst).foldr (fun w acc => Nat.lor w.sep acc) 0)
        rw [ihx]
      rw [h1,List.map_take,List.map_drop,hmap ws]
     have h0lor : ∀ x,Nat.lor 0 x = x:=fun x => by
      apply Nat.eq_of_testBit_eq; intro j; simp [nat_lor_eq,Nat.testBit_or]
     have p72 : (ka = true \/ kb = true) -> Nat.ble ws.length (Nat.add z90 1) = true:=by
      intro hor; rw [Nat.ble_eq]; simp only [nat_add_eq]
      rcases hor with hka | hkb
      · simp only [hka,ite_true] at hclen_eq
        cases hkb' : kb <;> simp only [hkb',ite_true,ite_false,Bool.false_eq_true] at hclen_eq <;> omega
      · simp only [hkb,ite_true] at hclen_eq
        cases hka' : ka <;> simp only [hka',ite_true,ite_false,Bool.false_eq_true] at hclen_eq <;> omega
     have p73 : (ka = true /\ kb = true) -> Nat.ble (Nat.add ws.length 1) (Nat.add z90 1) = true:=by
      rintro ⟨hka,hkb⟩; rw [Nat.ble_eq]; simp only [nat_add_eq]
      simp only [hka,hkb,ite_true] at hclen_eq; omega
     have p26 : Nat.lor (Nat.lor (Nat.lor (Nat.lor ((ws.take w38).foldr (fun w acc => Nat.lor w.sep acc) 0)
      (((ws.drop (w38 + 1)).take (w39 - w38 - 1)).foldr (fun w acc => Nat.lor w.sep acc) 0))
      ((ws.drop (w39 + 1)).foldr (fun w acc => Nat.lor w.sep acc) 0))
      (Nat.lor (if ka then wa.sep else 0) (if kb then wb.sep else 0))) wz.sep =
      Nat.sub (Nat.shiftLeft 1 pairs.length) 1:=by
      rw [← p27]; exact hsep
     have hlor_comm : ∀ x y,Nat.lor x y = Nat.lor y x:=fun x y => by
      apply Nat.eq_of_testBit_eq; intro j; simp [nat_lor_eq,Nat.testBit_or,Bool.or_comm]
     have hlor_assoc : ∀ x y z,Nat.lor (Nat.lor x y) z = Nat.lor x (Nat.lor y z):=fun x y z => by
      apply Nat.eq_of_testBit_eq; intro j; simp [nat_lor_eq,Nat.testBit_or,Bool.or_assoc]
     have p74 : ∀ x,Nat.lor x 0 = x:=fun x => by
      apply Nat.eq_of_testBit_eq; intro j; simp [nat_lor_eq,Nat.testBit_or]
     have p21 : ∀ v ∈ child.map g3.val,z4 mask v:=by
      intro v hv
      rw [f5,s9] at hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact x5 (hM wa p77) (hM wb p78)
      · rcases r9 hv' with rfl | hv''
        · exact hM wa p77
        · rcases r9 hv'' with rfl | hv'''
          · exact hM wb p78
          · have hmem:=List.mem_of_mem_erase (List.mem_of_mem_erase hv''')
            obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hmem
            exact hM w hw
     have p70:=t30 (hM wa p77) (hM wb p78) hd
     have p23:=g27 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1)
     have p68:=d46 w38 (r5 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1))
     have p67 : ∀ q ∈ x0 (Nat.shiftLeft 1 w38) (r5 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1)),
      q.1.dom = q.1.pool.dom ∧
      q.1.bank = q.1.pool.bank ∧
      q.1.wsConstMask = q.1.pool.wsConstMask ∧
      Nat.add z90 q.1.pool.paid <= Nat.add q.1.pool.bound q.1.pool.wsConstCnt ∧
      (q.1.isS1 = true -> Nat.add z90 q.1.pool.paid < Nat.add q.1.pool.bound q.1.pool.wsConstCnt) ∧
      q.1.domOdd = Nat.beq (Nat.land q.1.pool.dom 1) 1 ∧
      q.2 = Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w38) 1) 1:=by
      intro q hq
      obtain ⟨hfp,haC⟩:=p68 q hq
      obtain ⟨_,hd1,hb1,hw1,h1,h2,h3⟩:=p23 q.1 hfp
      exact ⟨hd1,hb1,hw1,h1,h2,h3,hw1 ▸ haC⟩
     have p24 : ∀ q ∈ x0 (Nat.shiftLeft 1 w38) (r5 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1)),
      q.2 = true -> Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w39) 1) 1 = true →
      (Nat.beq (Nat.land (d1 mask d wa.val wb.val) q.1.pool.dom) 0 || Nat.beq (Nat.land (d1 mask d wa.val wb.val) q.1.pool.dom) q.1.pool.dom) = true:=by
      intro q hq haC hbC
      obtain ⟨hfp,c17⟩:=p68 q hq
      have hvp:=k4 (ws.map g3.val) w36 _ (p35 i hi) q.1.pool (p23 q.1 hfp).1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,hcm,_⟩:=hvp
      have p75 : (ws.map g3.val).getD w38 0 = wa.val:=by simp [wa,List.getD_eq_getElem?_getD,ha]
      have p76 : (ws.map g3.val).getD w39 0 = wb.val:=by simp [wb,List.getD_eq_getElem?_getD,hb]
      have hca : e4 q.1.pool.dom wa.val = true:=by
       have h1:=hcm w38 (by simpa using ha)
       rw [p75] at h1
       rw [← h1]
       have h2 : Nat.beq (Nat.land (Nat.shiftRight q.1.pool.wsConstMask w38) 1) 1 = true:=(p67 q hq).2.2.2.2.2.2 ▸ haC
       rw [s7,g29] at h2
       exact h2
      have hcb : e4 q.1.pool.dom wb.val = true:=by
       have h1:=hcm w39 (by simpa using hb)
       rw [p76] at h1
       rw [← h1]
       rw [s7,g29] at hbC
       exact hbC
      rw [← z50]
      exact e14 hd (hM wa p77) (hM wb p78) hca hcb
     have hres : (z90 = 0 /\ d1 mask d wa.val wb.val ≠ goal) ∨
      (0 < z90 ∧
       ((∃ q ∈ x0 (Nat.shiftLeft 1 w38) (r5 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1)),
        d2 q.1.pool z90 w38 w39 ka kb (d1 mask d wa.val wb.val)) ∨
       m8 z9 mask goal sym count g16 (c40.map g3.val) dag p10
        (g6 (0, [], []) p10 dag i).2.2 i z90 (ws.map g3.val) w39
        (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul w38 16) w39) 4) d) 4) ka kb wa.val wb.val (d1 mask d wa.val wb.val) = true)):=by
      have p69:=(d18 mask d wa wb).symm
      have c33 : cond (Nat.ble (Nat.add ws.length 1) (Nat.add z90 1))
       (k9 z9 mask goal (Nat.sub (Nat.shiftLeft 1 pairs.length) 1) sym count g16 (c40.map g3.val) dag p10
        (g6 (0, [], []) p10 dag i).2.2 (r5 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1))
        i z90 (Nat.beq z90 0) (ws.map g3.val) (t5 ws).1 0 0 1)
       (u6 z9 mask goal (Nat.sub (Nat.shiftLeft 1 pairs.length) 1) sym count g16 (c40.map g3.val) dag p10
        (g6 (0, [], []) p10 dag i).2.2 (r5 z90 (e7 f98 f99 (ws.map g3.val) w36 (g6 (0, [], []) p10 dag i).2.1))
        i z90 (Nat.beq z90 0) (Nat.ble ws.length (Nat.add z90 1)) (ws.map g3.val) (t5 ws).1 0 0 1) = true:=by
       cases hzf : Nat.beq z90 0 <;>
        cases hb2 : Nat.ble (Nat.add ws.length 1) (Nat.add z90 1) <;>
        cases hb1 : Nat.ble ws.length (Nat.add z90 1) <;>
        (simp only [hzf,hb2,hb1,cond_true,cond_false] at hck ⊢; exact hck)
      cases c34 : Nat.ble (Nat.add ws.length 1) (Nat.add z90 1) with
      | true =>
       rw [c34] at c33
       have hvz:=g59 (t5 ws).1 0 0 c33 w38 w39 hab (by rw [z92]; exact hb) d hd
       simp only [Nat.zero_add,hwsA.1,hwsB.1,hwsB.2,p28,p29,h0lor] at hvz
       rw [p69,p70] at hvz
       apply z16 p67 p24 hvz c35.2.1 c35.2.2 p43 ka kb
       by_cases hka : ka = true <;> by_cases hkb : kb = true
       · simp [hka,hkb]
       · have hkb' : kb = false:=Bool.eq_false_iff.mpr hkb
         simp only [hka,hkb',ite_true,ite_false,Bool.false_eq_true,p74] at p26 ⊢
         exact Nat.beq_eq.mpr p26
       · have hka' : ka = false:=Bool.eq_false_iff.mpr hka
         simp only [hka',hkb,ite_true,ite_false,Bool.false_eq_true,h0lor] at p26 ⊢
         exact Nat.beq_eq.mpr p26
       · have hka' : ka = false:=Bool.eq_false_iff.mpr hka
         have hkb' : kb = false:=Bool.eq_false_iff.mpr hkb
         simp only [hka',hkb',ite_false,Bool.false_eq_true,p74] at p26 ⊢
         exact Nat.beq_eq.mpr p26
      | false =>
       rw [c34] at c33
       have hop:=e11 (t5 ws).1 0 0 c33 w38 w39 hab (by rw [z92]; exact hb) d hd
       simp only [Nat.zero_add,hwsA.1,hwsB.1,hwsB.2,p28,p29,h0lor] at hop
       rw [p69,p70] at hop
       have hnot2 : ¬ (ka = true /\ kb = true):=fun ⟨hka,hkb⟩ => by
        have hc2:=p73 ⟨hka,hkb⟩; rw [c34] at hc2; cases hc2
       rcases hop with ⟨_,hvz⟩ | hop'
       · exact z16 p67 p24 hvz c35.2.1 c35.2.2 p43 ka kb (by
          cases hka : ka <;> cases hkb : kb
          · rfl
          · exact p72 (Or.inr hkb)
          · exact p72 (Or.inl hka)
          · exact absurd ⟨hka,hkb⟩ hnot2)
       · apply d94 p67 p24 hop' c35.2.1 c35.2.2 p43 ka kb
         by_cases hka : ka = true <;> by_cases hkb : kb = true
         · exact absurd ⟨hka,hkb⟩ hnot2
         · have hkb' : kb = false:=Bool.eq_false_iff.mpr hkb
           have hc1:=p72 (Or.inl hka)
           simp only [hka,hkb',hc1,ite_true,ite_false,Bool.false_eq_true,p74] at p26 ⊢
           exact Nat.beq_eq.mpr p26
         · have hka' : ka = false:=Bool.eq_false_iff.mpr hka
           have hc1:=p72 (Or.inr hkb)
           simp only [hka',hkb,hc1,ite_true,ite_false,Bool.false_eq_true,h0lor] at p26 ⊢
           exact Nat.beq_eq.mpr p26
         · have hka' : ka = false:=Bool.eq_false_iff.mpr hka
           have hkb' : kb = false:=Bool.eq_false_iff.mpr hkb
           simp only [hka',hkb',ite_false,Bool.false_eq_true,p74] at p26 ⊢
           exact Nat.beq_eq.mpr p26
     rcases hres with ⟨hcf0,hzg⟩ | ⟨_,(⟨q,hq_mem,c41⟩ | hlink)⟩
     · subst hcf0
       have hk0 : k' = 0:=by omega
       subst hk0
       obtain ⟨heq,_⟩:=tail
       have hmem : goal ∈ insert (d1 mask d wa.val wb.val) U:=by rw [heq]; simp
       rcases Finset.mem_insert.mp hmem with h1 | hgu
       · exact hzg h1.symm
       · have hgu' : goal ∈ (ws.map g3.val).toFinset:=by
          rw [hSeq']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hgu)
         exact p71 (List.mem_toFinset.mp hgu')
     · have hvp:=k4 (ws.map g3.val) w36 _ (p35 i hi) q.1.pool (p23 q.1 (p68 q hq_mem).1).1
       have p75 : (ws.map g3.val).getD w38 0 = wa.val:=by
        simp [wa,List.getD_eq_getElem?_getD,ha]
       have p76 : (ws.map g3.val).getD w39 0 = wb.val:=by
        simp [wb,List.getD_eq_getElem?_getD,hb]
       have p81 : ∀ v ∈ ws.map g3.val,z4 mask v:=by
        intro v hv; obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hv; exact hM w hw
       rw [← p75, ← p76] at p43 c41
       have himp:=g72 hvp hNd (by simpa using ha) (by simpa using hb) hab hd p81 p43 c41
       dsimp only at himp
       have p82 : (d1 mask d ((ws.map g3.val).getD w38 0) ((ws.map g3.val).getD w39 0) ::
        s4 ka ((ws.map g3.val).getD w38 0) (s4 kb ((ws.map g3.val).getD w39 0)
         (((ws.map g3.val).erase ((ws.map g3.val).getD w38 0)).erase ((ws.map g3.val).getD w39 0)))).toFinset =
        insert (d1 mask d wa.val wb.val) U:=by
        rw [p75,p76]
        rw [← s9 (mask:=mask) (d:=d) (a:=wa) (b:=wb)]
        rw [← f5 ws wa wb wz ka kb]
        rw [s9]
        exact p20
       rw [p82] at himp
       exact himp k' (by omega) tail
     · unfold m8 at hlink
       simp only [g65] at hlink
       cases hnl : (g6 (0, [], []) p10 dag i).2.2 with
       | nil => rw [hnl] at hlink; cases hlink
       | cons e es =>
        rw [hnl] at hlink
        dsimp only at hlink
        let p62:=match ka with | true => (match kb with | true => 3 | false => 2) | false => (match kb with | true => 1 | false => 0)
        let p63:=Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul w38 16) w39) 4) d) 4) p62
        cases hfl : t14 p63 (e :: es) with
        | none => simp only [p62,p63] at hfl; rw [hfl] at hlink; cases hlink
        | some p =>
         obtain ⟨tid,si⟩:=p
         simp only [p62,p63] at hfl
         rw [hfl] at hlink
         dsimp only at hlink
         cases hro : tid.testBit 18 with
         | true =>
          rw [hro] at hlink
          have hcv : (d1 mask d wa.val wb.val :: s4 ka wa.val (s4 kb wb.val
           (x2 wb.val (x2 wa.val (ws.map g3.val))))) = child.map g3.val:=by
           rw [f5,s9,z15,z15]
          rw [hcv] at hlink
          exact d49 w72 hlink k' (by omega) (p20 ▸ tail)
         | false =>
          rw [hro] at hlink
          cases htid : Nat.blt tid count with
          | false => rw [htid] at hlink; cases hlink
          | true =>
           rw [htid] at hlink
           have p84 : tid < count:=Nat.blt_eq.mp htid
           cases htree : (Nat.blt w39 16 && Nat.blt i tid &&
            Nat.beq (g6 (0, [], []) p10 dag tid).1 (Nat.add (Nat.mul i 4096) p63)) with
           | true =>
            simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at htree
            obtain ⟨⟨hb16,hilt⟩,hpt⟩:=htree
            have hkeep_lt : p62 < 4:=by unfold p62; cases ka <;> cases kb <;> decide
            have htok_lt : p63 < 4096:=by
             simp only [p63,nat_add_eq,nat_mul_eq]; omega
            cases tid with
            | zero => omega
            | succ tid' =>
             have p83 : Nat.div (g6 (0, [], []) p10 dag (Nat.add tid' 1)).1 4096 = i:=by
              rw [show Nat.add tid' 1 = tid' + 1 from rfl,hpt]
              simp only [nat_div_eq,nat_add_eq,nat_mul_eq]; omega
             have htok_eq : Nat.mod (g6 (0, [], []) p10 dag (Nat.add tid' 1)).1 4096 = p63:=by
              rw [show Nat.add tid' 1 = tid' + 1 from rfl,hpt]
              simp only [nat_mod_eq,nat_add_eq,nat_mul_eq]; omega
             obtain ⟨hle_rf,hmono⟩:=z36 mask g16 c40 dag p10 _ _ _ htr
             dsimp only at hle_rf hmono
             have htr_i_rf : d7 mask g16 c40 dag p10 g16 i = some (z90 + 1,ws,w36) :=
              hmono g16 (by omega)
             have hka_eq : Nat.beq (Nat.div (Nat.mod p63 4) 2) 1 = ka:=by
              have : Nat.mod p63 4 = p62:=by simp only [p63,nat_mod_eq,nat_add_eq,nat_mul_eq]; omega
              rw [this]; unfold p62; cases ka <;> cases kb <;> rfl
             have hkb_eq : Nat.beq (Nat.mod (Nat.mod p63 4) 2) 1 = kb:=by
              have : Nat.mod p63 4 = p62:=by simp only [p63,nat_mod_eq,nat_add_eq,nat_mul_eq]; omega
              rw [this]; unfold p62; cases ka <;> cases kb <;> rfl
             have hd_eq : Nat.mod (Nat.div p63 4) 4 = d:=by
              simp only [p63,nat_mod_eq,nat_div_eq,nat_add_eq,nat_mul_eq]; omega
             have hb_eq : Nat.mod (Nat.div p63 16) 16 = w39:=by
              simp only [p63,nat_mod_eq,nat_div_eq,nat_add_eq,nat_mul_eq]; omega
             have ha_eq : Nat.div p63 256 = w38:=by
              simp only [p63,nat_div_eq,nat_add_eq,nat_mul_eq]; omega
             have htr_tid : d7 mask g16 c40 dag p10 (Nat.add g16 1) (tid' + 1) =
              some (z90,child,(wz.val,wa.val,wb.val) :: w36):=by
              unfold d7
              dsimp only
              rw [p83,htok_eq,show Nat.blt i (Nat.add tid' 1) = true from Nat.blt_eq.mpr hilt,htr_i_rf]
              unfold n7
              dsimp only
              rw [ha_eq,hb_eq,hd_eq,hka_eq,hkb_eq]
              have w74 : (Nat.blt w38 w39 && Nat.blt w39 ws.length) = true:=by
               simp [Nat.blt_eq,hab,hb]
              rw [w74]
              have p25 : (Nat.beq wz.val 0 || Nat.beq wz.val mask || g1 wz.val (ws.map g3.val)) = false:=by
               have hvz : wz.val = d1 mask d wa.val wb.val:=s9 _ _ _ _
               rw [hvz]
               have b1 : Nat.beq (d1 mask d wa.val wb.val) 0 = false:=by
                cases h : Nat.beq (d1 mask d wa.val wb.val) 0
                · rfl
                · exact absurd (Nat.beq_eq.mp h) c35.2.1
               have b2 : Nat.beq (d1 mask d wa.val wb.val) mask = false:=by
                cases h : Nat.beq (d1 mask d wa.val wb.val) mask
                · rfl
                · exact absurd (Nat.beq_eq.mp h) c35.2.2
               have b3 : g1 (d1 mask d wa.val wb.val) (ws.map g3.val) = false:=by
                cases h : g1 (d1 mask d wa.val wb.val) (ws.map g3.val)
                · rfl
                · exact absurd ((w9 _ _).mp h) p43
               simp [b1,b2,b3]
              change (match Nat.beq wz.val 0 || Nat.beq wz.val mask || g1 wz.val (ws.map g3.val) with
               | true => none | false => some (z90,child,(wz.val,wa.val,wb.val) :: w36)) = _
              rw [p25]
             have himp:=ih z90 (by omega) (tid' + 1) _ p84 htr_tid rfl
             rw [p20] at himp
             exact himp k' (by omega) tail
           | false =>
            rw [htree] at hlink
            dsimp only at hlink
            have p85:=p34 tid (Nat.zero_le tid) (by omega)
            unfold t2 at p85
            cases p86 : d7 mask g16 c40 dag p10 (Nat.add g16 1) tid with
            | none => simp [p86] at p85
            | some stT =>
             have htv:=e22 mask g16 c40 dag p10 _ _ _ p86
             rw [htv] at hlink
             dsimp only at hlink
             cases htf : Nat.beq stT.1 z90 with
             | false => rw [htf] at hlink; cases hlink
             | true =>
              rw [htf] at hlink
              dsimp only at hlink
              have htf_eq : stT.1 = z90:=Nat.beq_eq.mp htf
              have himp:=ih z90 (by omega) tid stT p84 p86 htf_eq
              obtain ⟨_,_,w73⟩:=z93 p33 p30 p31 p32 _ _ _ p86
              have hcv : (d1 mask d wa.val wb.val :: s4 ka wa.val (s4 kb wb.val (x2 wb.val (x2 wa.val (ws.map g3.val))))) = child.map g3.val:=by
               rw [f5,s9,z15,z15]
              cases si with
              | zero =>
               dsimp only at hlink
               rw [hcv] at hlink
               have p88:=z58 w72 w73 hlink
               rw [p20] at p88
               exact himp k' (by omega) (p88 ▸ tail)
              | succ n =>
               dsimp only at hlink
               rw [hcv] at hlink
               have p54 : ((child.map g3.val).map (sym (n + 1))).Nodup :=
                w72.map_on (fun u hu v hv eq => r41 hm (w68 (n + 1)) u v (p21 u hu) (p21 v hv) eq)
               have p88:=g66 p54 w73 hlink
               have p87 : ∀ (l : List z0),(l.map (sym (n + 1))).toFinset = l.toFinset.image (sym (n + 1)):=by
                intro l; ext x; simp
               rw [p87,p20] at p88
               exact himp k' (by omega) (p88 ▸ r31 hm (w68 (n + 1)) tail)
theorem e84 {z9 : g5 Nat} {mask goal : z0} {pairs : List (r8 × r8)} {sym : Nat -> z0 -> z0} {count g16 p10 f99 : Nat} {c40 : List g3} {dag : g5 g8} {f98 : g5 e6} (hm : z4 z6 mask) (hm0 : mask.testBit 0 = true) (hp : r4 mask goal) (nT : r0 mask goal = true) (nR : (c40.map g3.val).all (r0 mask) = true) (p33 : pairs.all (m3 mask goal) = true) (w68 : ∀ n,d4 mask goal (sym n)) (p31 : c40.all (m1 pairs) = true) (p32 : (c40.map g3.val).Nodup) (w88 : 0 < count) (w69 : ∀ a ∈ c40.map g3.val,d6 mask goal (c40.map g3.val) a) (p35 : ∀ i < count, ∀ ci ∈ (g6 (0, [], []) p10 dag i).2.1,t8 mask (c40.map g3.val) goal (g6 ⟨0,0, []⟩ f99 f98 ci)) (p34 : m0 (t2 z9 mask goal (Nat.sub (Nat.shiftLeft 1 pairs.length) 1) sym count g16 c40 dag p10 f98 f99) 0 count) : s0 mask (c40.map g3.val) goal (g16 + 1):=by
 have p30 : ∀ w ∈ c40,z4 mask w.val:=by
  intro w hw
  have hp':=List.all_eq_true.mp nR w.val (List.mem_map_of_mem hw)
  simp only [r0,Bool.and_eq_true,Nat.beq_eq] at hp'
  exact hp'.1
 have p89:=t16 hm (fun p hp' => List.all_eq_true.mp p33 p hp') w68 p30
  (fun w hw => z80 (List.all_eq_true.mp p31 w hw)) p32 p35 p34
  g16 0 (g16,c40, []) w88 rfl rfl
 exact g89 hm hm0 hp nT nR w69 p89
def isNot (g : Gate) : Bool:=match g.op with | .not => true | _ => false
def gv (w : List z0) (g : Gate) : z0 :=
 let xs:=g.inputs.map (fun i => w.getD i 0)
 match g.op with
 | .and => xs.foldr (u3 false) z6
 | .or => xs.foldr (u3 true) 0
 | .not => Nat.xor z6 (xs.headD 0)
 | _ => 0
def u0 (gs : List Gate) (w : List z0) : List z0 :=
 gs.foldl (fun l g => l ++ [gv l g]) w
theorem e19 {w : List z0} (hw : ∀ a ∈ w,z4 z6 a) (g : Gate) : z4 z6 (gv w g):=by
 have hget : ∀ i,z4 z6 (w.getD i 0):=by
  intro i; simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact s5 z6
  | some a => exact hw a (List.mem_of_getElem? h)
 unfold gv
 cases g.op <;> dsimp only
 · induction g.inputs with
   | nil => exact s8 z6
   | cons i is ih => exact n6 false (hget i) ih
 · induction g.inputs with
   | nil => exact s5 z6
   | cons i is ih => exact n6 true (hget i) ih
 · cases g.inputs with
   | nil => exact z43 (s5 z6)
   | cons i _ => exact z43 (hget i)
 · exact s5 z6
 · exact s5 z6
theorem d92 (gs : List Gate) {w : List z0} (hw : ∀ a ∈ w,z4 z6 a) : ∀ a ∈ u0 gs w,z4 z6 a:=by
 induction gs generalizing w with
 | nil => exact hw
 | cons g gs ih =>
  apply ih
  intro a ha
  rcases List.mem_append.mp ha with h1 | h2
  · exact hw a h1
  · rw [List.mem_singleton.mp h2]; exact e19 hw g
theorem r42 (r : r8) (g : Gate) (w : List z0) (hg : g.op = GateOp.and \/ g.op = GateOp.or \/ g.op = GateOp.not) : e5 r (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (e5 r)).getD j false):=by
 have p90 : ∀ j,(w.map (e5 r)).getD j false = e5 r (w.getD j 0):=by
  intro j; simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? <;> simp [e5]
 have hfm : z6.testBit r.val = true:=by
  have : z6 = 2 ^ 256 - 1:=by decide +kernel
  rw [this,Nat.testBit_two_pow_sub_one]; exact decide_eq_true r.isLt
 obtain ⟨o,l⟩:=g
 simp only [p90]
 rcases hg with rfl | rfl | rfl
 · induction l with
   | nil => simp [gv,e5,hfm,GateOp.eval]
   | cons a l ih =>
    simp only [gv,List.map_cons,List.foldr_cons,u3,Bool.false_eq_true,ite_false,e5,nat_land_eq,Nat.testBit_and,
     GateOp.eval,List.all_cons,id_eq] at ih ⊢
    rw [ih]
 · induction l with
   | nil => simp [gv,e5,GateOp.eval]
   | cons a l ih =>
    simp only [gv,List.map_cons,List.foldr_cons,u3,ite_true,e5,nat_lor_eq,Nat.testBit_or,
     GateOp.eval,List.any_cons,id_eq] at ih ⊢
    rw [ih]
 · cases l with
   | nil => simp [gv,e5,nat_xor_eq,Nat.testBit_xor,hfm,GateOp.eval]
   | cons a l => simp [gv,e5,nat_xor_eq,Nat.testBit_xor,hfm,GateOp.eval]
theorem e87 (gs : List Gate) (r : r8) (w : List z0) (hg : ∀ g ∈ gs,g.op = GateOp.and \/ g.op = GateOp.or \/ g.op = GateOp.not) : (u0 gs w).map (e5 r) = gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (e5 r)):=by
 induction gs generalizing w with
 | nil => rfl
 | cons g gs ih =>
  change (u0 gs (w ++ [gv w g])).map _ = _
  rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
  simp only [List.foldl_cons,List.map_append,List.map_singleton,r42 r g w (hg g (List.mem_cons_self))]
theorem r32 (w : List z0) (hw : ∀ a ∈ w,z4 z6 a) (g : Gate) (hg : (g.op = GateOp.and \/ g.op = GateOp.or \/ g.op = GateOp.not) /\ g.inputs.length <= 2) : d20 z6 (w.map (nrm z6)) (gv w g) \/ (isNot g = false /\ z18 z6 (w.map (nrm z6)) (nrm z6 (gv w g))):=by
 have hm0 : z6.testBit 0 = true:=by decide
 have hget : ∀ i,z4 z6 (w.getD i 0) /\ d20 z6 (w.map (nrm z6)) (w.getD i 0):=by
  intro i; simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ⟨s5 z6,z41 (s5 z6) (Or.inl rfl)⟩
  | some a => exact ⟨hw a (List.mem_of_getElem? h),Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))⟩
 obtain ⟨o,l⟩:=g
 obtain ⟨ho,hl⟩:=hg
 have prim (d : Bool) : d20 z6 (w.map (nrm z6)) ((l.map (fun i => w.getD i 0)).foldr (u3 d) (if d then 0 else z6)) ∨
  z18 z6 (w.map (nrm z6)) (nrm z6 ((l.map (fun i => w.getD i 0)).foldr (u3 d) (if d then 0 else z6))):=by
  have unit (v : z0) (mv : z4 z6 v) : u3 d v (if d then 0 else z6) = v:=by
   cases d
   · exact mv
   · apply Nat.eq_of_testBit_eq; intro k; simp [u3,nat_lor_eq,Nat.testBit_or]
  cases l with
  | nil =>
   left; cases d
   · exact z41 (s8 z6) (Or.inr rfl)
   · exact z41 (s5 z6) (Or.inl rfl)
  | cons i l =>
   cases l with
   | nil =>
    simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit _ (hget i).1]
    exact Or.inl (hget i).2
   | cons j l =>
    cases l with
    | cons _ _ => simp at hl
    | nil =>
     simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit _ (hget j).1]
     exact d52 hm0 d (hget i).1 (hget j).1 (hget i).2 (hget j).2
 rcases ho with rfl | rfl | rfl
 · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
 · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
 · left
   cases l with
   | nil =>
    have : gv w ⟨.not, []⟩ = z6:=by
     apply Nat.eq_of_testBit_eq; intro k; simp [gv,Nat.testBit_xor]
    rw [this]; exact z41 (s8 z6) (Or.inr rfl)
   | cons i _ =>
    change d20 z6 (w.map (nrm z6)) (Nat.xor z6 (w.getD i 0))
    unfold d20
    rw [t79 hm0 (hget i).1]
    exact (hget i).2
theorem e86 (gs : List Gate) (w : List z0) (hw : ∀ a ∈ w,z4 z6 a) (w63 : ∀ g ∈ gs,(g.op = GateOp.and \/ g.op = GateOp.or \/ g.op = GateOp.not) /\ g.inputs.length <= 2) {w65 : z0} (hp : r4 z6 w65) (hout : w65 ∈ (u0 gs w).map (nrm z6)) : ∃ k S,k <= gs.countP (fun g => !isNot g) /\ x7 z6 w65 k S /\ ∀ a ∈ S,a ∈ w.map (nrm z6):=by
 induction gs generalizing w with
 | nil => exact ⟨0, {w65},by simp,x7.stop hp,by simpa [u0] using hout⟩
 | cons g gs ih =>
  have hw' : ∀ a ∈ w ++ [gv w g],z4 z6 a:=by
   intro a ha
   rcases List.mem_append.mp ha with h1 | h2
   · exact hw a h1
   · rw [List.mem_singleton.mp h2]; exact e19 hw g
  obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) hw'
   (fun a ha => w63 a (List.mem_cons_of_mem _ ha)) hout
  have rep:=r32 w hw g (w63 g (List.mem_cons_self))
  rw [List.map_append] at hs
  have rep' : y2 z6 (w.map (nrm z6)) (nrm z6 (gv w g)) ∨
   ((if isNot g then 0 else 1) = 1 /\ z18 z6 (w.map (nrm z6)) (nrm z6 (gv w g))) :=
   rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
  obtain ⟨l,T,hl,hu,hT⟩:=e16 ht rep' hs
  refine ⟨l,T, ?_,hu,hT⟩
  rw [List.countP_cons]
  cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
theorem d53 {vars8 : List z0} {goal8 : z0} {L : Nat} {z73 : (Fin 8 -> Bool) -> Bool} (hp : r4 z6 goal8) (nT : goal8.testBit 0 = false) (nR : vars8.all (r0 z6) = true) (hlow : s0 z6 vars8 goal8 L) (p91 : ∀ r : r8,vars8.map (e5 r) = List.ofFn (fun i : Fin 8 => r.val.testBit i.val)) (p92 : ∀ r : r8,e5 r goal8 = z73 (fun i : Fin 8 => r.val.testBit i.val)) (gates : List Gate) (o : Nat) (w63 : ∀ g ∈ gates,(g.op = GateOp.and \/ g.op = GateOp.or \/ g.op = GateOp.not) /\ g.inputs.length <= 2) (w64 : ∀ x : Fin 8 -> Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn x) = z73 x) : L <= gates.countP (fun g => !isNot g):=by
 have hw : ∀ a ∈ vars8,z4 z6 a:=by
  intro a ha
  have h:=List.all_eq_true.mp nR a ha
  simp only [r0,Bool.and_eq_true,Nat.beq_eq] at h; exact h.1
 have heq : (u0 gates vars8).getD o 0 = goal8:=by
  refine w1 (s8 z6) ?_ hp.1 ?_
  · simp only [List.getD_eq_getElem?_getD]
    cases h : (u0 gates vars8)[o]? with
    | none => exact s5 z6
    | some a => exact d92 gates hw a (List.mem_of_getElem? h)
  · intro r
    have p90 : e5 r ((u0 gates vars8).getD o 0) = ((u0 gates vars8).map (e5 r)).getD o false:=by
     simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
     cases (u0 gates vars8)[o]? <;> simp [e5]
    rw [p90,e87 gates r vars8 (fun g hg => (w63 g hg).1),p91 r]
    exact (w64 (fun i : Fin 8 => r.val.testBit i.val)).trans (p92 r).symm
 have hmem : goal8 ∈ (u0 gates vars8).map (nrm z6):=by
  rw [← t29 nT, ← heq]
  simp only [List.getD_eq_getElem?_getD]
  cases h : (u0 gates vars8)[o]? with
  | none =>
   rw [List.getD_eq_getElem?_getD,h] at heq
   exact absurd heq.symm hp.2.1
  | some a =>
   exact List.mem_map_of_mem (List.mem_of_getElem? h)
 obtain ⟨k,S,hk,run,sub⟩:=e86 gates vars8 hw w63 hp hmem
 rw [t80 nR] at sub
 have hnd:=Finset.nodup_toList S
 have hrun:=g10 run S.toList hnd (by simp)
 have w67 : z67 (vars8.map (r3 z6)) (S.toList.map (r3 z6)):=by
  intro v hv
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hv
  exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
 obtain ⟨q,bank,p38,hav,hq⟩:=d14 (z95 (s8 z6) hp) hrun
  (vars8.map (r3 z6)) f6.start w67
 have hL:=hlow q bank p38 hav
 omega
def f22 (x : Fin 8 -> Bool) : Fin 256 :=
 ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
  (if x 4 then 16 else 0) + (if x 5 then 32 else 0) + (if x 6 then 64 else 0) + (if x 7 then 128 else 0),
  by cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> cases x 6 <;> cases x 7 <;> decide⟩
theorem t89 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (i : Fin 8) : ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)).testBit i.val = match i.val with
 | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7:=by
 revert b0 b1 b2 b3 b4 b5 b6 b7 i; decide +kernel
theorem z91 {P : (Fin 8 -> Bool) -> Prop} (h : ∀ r : Fin 256,P (fun i : Fin 8 => r.val.testBit i.val)) : ∀ x : Fin 8 -> Bool,P x:=by
 intro x
 have heq : (fun i : Fin 8 => (f22 x).val.testBit i.val) = x:=by
  funext i
  have hb:=t89 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) i
  exact hb.trans (by fin_cases i <;> rfl)
 rw [← heq]; exact h (f22 x)
abbrev N {α : Type}:=@g5.node α
abbrev L {α : Type}:=@g5.leaf α
abbrev E {α : Type}:=@g5.empty α
abbrev u (x : Nat) : g5 g8:=L (x,[],[])
abbrev z (x : Nat) : g5 g8:=L (x,[0],[])
abbrev v (x c : Nat) : g5 g8:=L (x,[c],[])
abbrev w (x c : Nat) : g5 g8:=L (x,upC c,[])
abbrev y (x l : Nat) : g5 g8:=L (x,[],upL l)
abbrev f (x l : Nat) : g5 g8:=L (x,[0],upL l)
abbrev j (x c l : Nat) : g5 g8:=L (x,[c],upL l)
abbrev k (x c l : Nat) : g5 g8:=L (x,upC c,upL l)
abbrev mc (r : List z0) (d b : Nat) : g5 e6:=L (f72 r d b)
abbrev ac:=m0
abbrev Q {α : Type} (a b c d : g5 α) : g5 α:=N (N a b) (N c d)
abbrev T {α : Type} (a b c d e f g h : g5 α) : g5 α:=N (Q a b c d) (Q e f g h)
abbrev S {α : Type} (a b c d e f g h i j k l m n o p : g5 α) : g5 α:=N (T a b c d e f g h) (T i j k l m n o p)
abbrev U (x : Nat) : g5 g8:=N (u x) E
abbrev Z (x : Nat) : g5 g8:=N (z x) E
abbrev V (x c : Nat) : g5 g8:=N (v x c) E
abbrev W (x c : Nat) : g5 g8:=N (w x c) E
abbrev Y (x l : Nat) : g5 g8:=N (y x l) E
abbrev J (x c l : Nat) : g5 g8:=N (j x c l) E
abbrev K (x c l : Nat) : g5 g8:=N (k x c l) E
def z9 : g5 Nat:=(S (S (N (L 0x140501100411) (L 0x1c1a01801881)) (N (L 0x94140080148) E) (N (L 0x713180c031c) (L 0x880a02800882)) (N (L 0x581800c0184) E) (N (L 0x90c040108050) (L 0x405181c)) (N (L 0x880901800881) E) (N (L 0x41050c100114) (L 0x128280100290)) (N (L 0x8182060c800e) E) (N (L 0x811110800150) (L 0x191c04011805)) (N (L 0x31b080013081) E) (N (L 0x22280c06200e) (L 0xc092124)) (N (L 0xe8c80020c82) E) (N (L 0x23290c06210e) (L 0x220a18300238)) (N (L 0x830704800384) E) (N (L 0x70e08400648) E) (N (L 0x282401802081) E)) (S (N (L 0x9050408010c0) (L 0x70e80010681)) (N (L 0x82a020028022) E) (N (L 0xa2820020822) (L 0x8c1c10020c12)) (N (L 0x8882060c800e) E) (N (L 0x810510800190) (L 0x860708800688)) (N (L 0x88810208800a) E) (N (L 0x424808014009) (L 0x1112024)) (N (L 0xa12302802182) E) (N (L 0x581804001c0) (L 0x8c0d01800c81)) (N (L 0x82a021038023) E) (N (L 0x72320080328) (L 0x168680100690)) (N (L 0x2c0e02200c22) E) (N (L 0x1c0d01100c11) (L 0x78680080688)) (N (L 0x849010048014) E) (N (L 0x484101084009) E) (N (L 0x8882060c8005) E)) (S (N (L 0x415010014011) (L 0x849010028012)) (N (L 0x501101401041) E) (N (L 0x383101083009) (L 0x24a080042084)) (N (L 0x90a021038023) E) (N (L 0xc08101408041) (L 0x29a180082188)) (N (L 0x1c3821061805) E) (N (L 0x41480802400a) (L 0x8481180c801c)) (N (L 0xe0780080688) E) (N (L 0x8141408001c0) (L 0x880a02200822)) (N (L 0x222918102114) E) (N (L 0x1c0e02100c12) (L 0x28a080082088)) (N (L 0x829030218031) E) (N (L 0x2331180c211c) (L 0xa0280c06200e)) (N (L 0x829018048014) E) (N (L 0x125040021042) E) (N (L 0x82880802800a) E)) (S (N (L 0x818404018005) (L 0xe0701000609)) (N (L 0x312302102112) E) (N (L 0xb2320080328) (L 0x60e8082)) (N (L 0x98880010881) E) (N (L 0x160701100611) (L 0x8222208002a0)) (N (L 0x232508802188) E) (N (L 0x110504100114) (L 0x901103061005)) (N (L 0x8081181c) E) (N (L 0x411110400150) (L 0x21231838)) (N (L 0x908406038007) E) (N (L 0x21310607) (L 0x1c3821031823)) (N (L 0xe8680080688) E) (N (L 0xd1c10010c11) (L 0x60780a0)) (N (L 0xd8c80010c81) E) (N (L 0x415010024012) E) (N (L 0x841410800490) E)) (S (N (L 0x440501400441) (L 0x901404800084)) (N (L 0x501202401042) E) (N (L 0x607181c) (L 0x981901801881)) (N (L 0x8190180c801c) E) (N (L 0x4484804004c0) (L 0x40520a0)) (N (L 0x860701800681) E) (N (L 0x501406011005) (L 0x149080041084)) (N (L 0x242880022082) E) (N (L 0x511408001c0) (L 0x8607208006a0)) (N (L 0x819030218031) E) (N (L 0x71310040314) (L 0x80843031)) (N (L 0xa08406038007) E) (N (L 0x1c3820041824) (L 0x82810c06800e)) (N (L 0x810908800188) E) (N (L 0x48410208400a) E) (N (L 0x199880011881) E)) (S (N (L 0x811110800190) (L 0x80882123)) (N (L 0x908121308031) E) (N (L 0xe1c10010c11) (L 0x818808018009)) (N (L 0xa08202208022) E) (N (L 0x313808013009) (L 0x1c9803061807)) (N (L 0x829010028012) E) (N (L 0x42480c06400e) (L 0x90810c18801c)) (N (L 0x88820208800a) E) (N (L 0xc09001048005) (L 0x2307802003a0)) (N (L 0xa2821030823) E) (N (L 0x72320040124) (L 0x81a030188038)) (N (L 0x901101801081) E) (N (L 0x23290802210a) (L 0x21318081)) (N (L 0x90840c18801c) E) (N (L 0x74640100650) E) (N (L 0x811110040114) E)) (S (N (L 0x840501800481) (L 0x1c1980041884)) (N (L 0x280a02200822) E) (N (L 0x31380802300a) (L 0x848803068007)) (N (L 0x91110040114) E) (N (L 0x410504400144) (L 0xe2c20020c22)) (N (L 0x818406038007) E) (N (L 0x48420218400a) (L 0x90a020048024)) (N (L 0x88a021038023) E) (N (L 0x54140040144) (L 0x882821030823)) (N (L 0xa02404802084) E) (N (L 0x230704200324) (L 0x1110607)) (N (L 0x888201108011) E) (N (L 0xa2220080228) (L 0x2124060a)) (N (L 0x1a3821031823) E) (N (L 0xe4c40010c41) E) (N (L 0x313404003005) E)) (S (N (L 0x8111408001c0) (L 0x71318040314)) (N (L 0x81880c06800e) E) (N (L 0x253110042114) (L 0x723208003a0)) (N (L 0xe0701800681) E) (N (L 0x230b18300338) (L 0x1c0e01800c81)) (N (L 0x72620080628) E) (N (L 0x484101184009) E) (N (L 0x240580080488) E) (N (L 0x114140100150) (L 0x820a08800288)) (N (L 0x23250c18211c) E) (N (L 0x70e08010409) (L 0x90840c188009)) (N (L 0x6078084) E) (N (L 0x1c1901041805) (L 0x80812028)) (N (L 0x8323208003a0) E) (N (L 0x70e08010609) E) (N (L 0x832320080328) E)) (S (N (L 0x111404011005) (L 0x848803068005)) (N (L 0x480901400841) E) (N (L 0xe2c21030c23) (L 0x860e08800688)) (N (L 0x8111180c011c) E) (N (L 0x4181804001c0) (L 0x4052024)) (N (L 0x1c1903061807) E) (N (L 0x42440c104014) (L 0x8c0e02800c82)) (N (L 0xa8280080288) E) (N (L 0x840510400450) (L 0xa08406018005)) (N (L 0x71630210631) E) (N (L 0x111406031005) (L 0x8c1c10010c11)) (N (L 0x78380040384) E) (N (L 0x31380c06300e) (L 0x908103108012)) (N (L 0x84a021038023) E) (N (L 0x504101104011) E) (N (L 0x819010048014) E)) (S (N (L 0xc09010408050) (L 0x82a020088028)) (N (L 0x141103061007) E) (N (L 0x280a03210823) (L 0x841410010411)) (N (L 0x2c0e03210c23) E) (N (L 0x233110042114) (L 0x849010018011)) (N (L 0x8881060c800e) E) (N (L 0x4c0e02400c42) (L 0x983820041824)) (N (L 0x908201088009) E) (N (L 0xc08401108011) (L 0x1c9803061805)) (N (L 0xa08203218023) E) (N (L 0x72320040224) (L 0x901202801082)) (N (L 0xa08404208024) E) (N (L 0x383406033007) (L 0x8c0e03210c22)) (N (L 0x8490180c801c) E) (N (L 0x425010024012) E) (N (L 0x848201088009) E)) (S (N (L 0x51410010411) (L 0x819010028012)) (N (L 0x444101044005) E) (N (L 0x381c04201824) (L 0x832330180338)) (N (L 0xb03406033007) E) (N (L 0x410510400150) (L 0x888406038007)) (N (L 0x88a030188038) E) (N (L 0x48420208400a) (L 0x110580100190)) (N (L 0x981c06031807) E) (N (L 0x54440010441) (L 0x141203801082)) (N (L 0x98180080188) E) (N (L 0xe0701080609) (L 0x58180080188)) (N (L 0x908221308031) E) (N (L 0x233110022112) (L 0xd1c10020c12)) (N (L 0x23a180022182) E) (N (L 0x94140180148) E) (N (L 0x313404013005) E)) (S (N (L 0x810504800184) (L 0x6072028)) (N (L 0x908404108014) E) (N (L 0x51430210431) (L 0x1091012)) (N (L 0x25a180042184) E) (N (L 0xe2421030423) (L 0x81050c18011c)) (N (L 0x58180040184) E) (N (L 0x410918400148) E) (N (L 0x981c04801884) E) (N (L 0x51110040114) (L 0x383102803082)) (N (L 0x901406031007) E) (N (L 0x230b08200328) (L 0x58180100190)) (N (L 0x70e08200628) E) (N (L 0x71610010611) (L 0xa08808208028)) (N (L 0x78680010681) E) (N (L 0x484201184009) E) (N (L 0xa123060c210e) E)) (S (N (L 0x414404014005) (L 0x121480031082)) (N (L 0x460e08010609) E) (N (L 0x60e2123) (L 0x1c0d02100c12)) (N (L 0x810504100114) E) (N (L 0x5090804010c0) (L 0xb8380080388)) (N (L 0x888101088009) E) (N (L 0x42480802400a) (L 0x148480100490)) (N (L 0x908202108012) E) (N (L 0x440510400450) (L 0xa0220208200a)) (N (L 0x82880c06800e) E) (N (L 0x1c0e01100c11) (L 0x80840828)) (N (L 0x84a003068007) E) (N (L 0xe1c10020c12) (L 0x8290180c801c)) (N (L 0x822220080228) E) (N (L 0x504202104012) E) (N (L 0x220a08200228) E)) (S (N (L 0x908101108011) (L 0x70e08800688)) (N (L 0xb03101803081) E) (N (L 0x313406033007) (L 0x1a9880021882)) (N (L 0x2282802002a0) E) (N (L 0xe2620080628) (L 0x292302802182)) (N (L 0x810508800188) E) (N (L 0x115040021042) (L 0xb2330180338)) (N (L 0x80812022) E) (N (L 0x848101048005) (L 0x81880802800a)) (N (L 0x38310208300a) E) (N (L 0x312504102114) (L 0x819010018011)) (N (L 0x191c06031807) E) (N (L 0x111406031007) (L 0xa08102108012)) (N (L 0x118180100190) E) (N (L 0x444808014009) E) (N (L 0xe86800c0688) E)) (S (N (L 0x141101041005) (L 0x81880c02800a)) (N (L 0x908202208022) E) (N (L 0x11050c18011c) (L 0x2383802003a0)) (N (L 0x21240607) E) (N (L 0x840510800490) (L 0x860704800684)) (N (L 0x2923060c210e) E) (N (L 0xe4c40020c42) (L 0x119080011081)) (N (L 0x1c9880041884) E) (N (L 0x584804004c0) (L 0x60e8081)) (N (L 0xa12501802181) E) (N (L 0x343101043005) (L 0x230704100314)) (N (L 0x260e08200628) E) (N (L 0x72320040324) (L 0x8084080a)) (N (L 0x848103068007) E) (N (L 0x6071014) E) (N (L 0x21281811) E)) (S (N (L 0x8444408004c0) (L 0x233118042114)) (N (L 0x58480010481) E) (N (L 0x29230208210a) (L 0x381902801882)) (N (L 0x6078088) E) (N (L 0x381c06031807) (L 0x84a020048024)) (N (L 0xa8880020882) E) (N (L 0x410908400148) E) (N (L 0x888203218023) E) (N (L 0xc05010804090) (L 0x818404008005)) (N (L 0x232980022182) E) (N (L 0x504406014005) (L 0x232580102190)) (N (L 0x848203218023) E) (N (L 0x511180c011c) (L 0x23290c02210a)) (N (L 0x818808208028) E) (N (L 0x1410c1c) E) (N (L 0x88a020088028) E)))
theorem tm {c : Nat -> Bool} (s l r : Nat) (a : ac c s l) (b : ac c (s + l) r) : ac c s (l + r):=r33 s l r a b
def z96 (raw : List z0) (pn : List (Nat × Nat)) : List g3:=List.zipWith (fun a p => ⟨a,p.1,p.2,Nat.xor p.1 p.2⟩) raw pn
def mrB (b0 b1 b2 b3 b4 b5 b6 b7 ones : Nat) (r : r8) : r8 :=
 ⟨Nat.land (Nat.lor ones
  (Nat.lor (cond (r.val.testBit 0) b0 0)
  (Nat.lor (cond (r.val.testBit 1) b1 0)
  (Nat.lor (cond (r.val.testBit 2) b2 0)
  (Nat.lor (cond (r.val.testBit 3) b3 0)
  (Nat.lor (cond (r.val.testBit 4) b4 0)
  (Nat.lor (cond (r.val.testBit 5) b5 0)
  (Nat.lor (cond (r.val.testBit 6) b6 0)
   (cond (r.val.testBit 7) b7 0))))))))) 255,
  by rw [nat_land_eq]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
def mr (p0 p1 p2 p3 p4 p5 p6 p7 ones : Nat) : r8 -> r8 :=
 mrB (Nat.shiftLeft 1 p0) (Nat.shiftLeft 1 p1) (Nat.shiftLeft 1 p2) (Nat.shiftLeft 1 p3)
  (Nat.shiftLeft 1 p4) (Nat.shiftLeft 1 p5) (Nat.shiftLeft 1 p6) (Nat.shiftLeft 1 p7) ones
def mrP (code : Nat) : r8 -> r8 :=
 z5 (Nat.shiftLeft 1 (Nat.land code 7)) fun b0 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 3) 7)) fun b1 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 6) 7)) fun b2 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 9) 7)) fun b3 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 12) 7)) fun b4 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 15) 7)) fun b5 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 18) 7)) fun b6 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 21) 7)) fun b7 =>
 z5 (Nat.shiftRight code 24) fun ones =>
  mrB b0 b1 b2 b3 b4 b5 b6 b7 ones
theorem m7 (code : Nat) {mask : z0} {raw : List z0} {T dom c39 : z0} {roots : List z0} {p19 : z0} {L need : Nat} (hL : s0 c39 roots p19 L) (ess : ∀ a ∈ raw,d6 mask T raw a) (hnd : raw.Nodup) (hc : (Nat.beq (Nat.land c39 z6) c39 && Nat.beq (Nat.land p19 c39) p19 && !Nat.beq p19 0 && !Nat.beq p19 c39 && z85 (mrP code) mask raw T dom c39 roots p19 && Nat.beq (Nat.land mask z6) mask && mask.testBit 0 && Nat.beq (Nat.land T mask) T && !Nat.beq T 0 && !Nat.beq T mask && r0 mask T && raw.all (r0 mask) && Nat.beq (L + raw.countP (e4 dom)) need) = true) : s0 mask raw T need:=by
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at hc
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩,h13⟩:=hc
 have h3' : p19 ≠ 0:=fun e => by rw [e] at h3; cases h3
 have h4' : p19 ≠ c39:=fun e => by rw [e] at h4; exact absurd (Nat.beq_eq.mpr rfl) (by rw [h4]; decide)
 have h9' : T ≠ 0:=fun e => by rw [e] at h9; cases h9
 have h10' : T ≠ mask:=fun e => by rw [e] at h10; exact absurd (Nat.beq_eq.mpr rfl) (by rw [h10]; decide)
 rw [← h13]
 exact t23 h6 h7 ⟨h8,h9',h10'⟩ h11 h12 hnd ess (z78 h1 ⟨h2,h3',h4'⟩ hL h5)
theorem k8 {mask goal : z0} {raw : List z0} {pairs : List (r8 × r8)} {sym : Nat -> z0 -> z0} {count g16 p10 f99 ncuts : Nat} {c40 : List g3} {dag : g5 g8} {f98 : g5 e6} (w11 : c40.map g3.val = raw) (hnd : (c40.map g3.val).Nodup) (w68 : ∀ i,d4 mask goal (sym i)) (w69 : ∀ a ∈ raw,d6 mask goal raw a) (hcv : ∀ ci < ncuts,t8 mask raw goal (g6 ⟨0,0,[]⟩ f99 f98 ci)) (hck : m0 (t2 z9 mask goal (Nat.sub (Nat.shiftLeft 1 pairs.length) 1) sym count g16 c40 dag p10 f98 f99) 0 count) (hb : (Nat.beq (Nat.land mask z6) mask && mask.testBit 0 && Nat.beq (Nat.land goal mask) goal && !Nat.beq goal 0 && !Nat.beq goal mask && r0 mask goal && (c40.map g3.val).all (r0 mask) && pairs.all (m3 mask goal) && c40.all (m1 pairs) && Nat.blt 0 count && z54 (fun r => r.2.1.all (fun ci => Nat.blt ci ncuts)) dag) = true) : s0 mask raw goal (g16 + 1):=by
 simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq,Nat.blt_eq] at hb
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩:=hb
 have h4' : goal ≠ 0:=fun e => by rw [e] at h4; cases h4
 have h5' : goal ≠ mask:=fun e => by rw [e] at h5; exact absurd (Nat.beq_eq.mpr rfl) (by rw [h5]; decide)
 rw [← w11]
 refine e84 h1 h2 ⟨h3,h4',h5'⟩ h6 h7 h8 w68 h9 hnd h10 (by rw [w11]; exact w69) (fun i _ ci hci => ?_) hck
 have hp:=e12 (p:=fun r : g8 => r.2.1.all (fun x => Nat.blt x ncuts)) (defv:=(0,[],[])) rfl h11 p10 i
 rw [w11]; exact hcv ci (Nat.blt_eq.mp (List.all_eq_true.mp hp ci hci))
def f26 (code src dst : Nat) : r8 -> r8 :=
 z5 (Nat.shiftLeft 1 (Nat.land code 7)) fun b0 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 3) 7)) fun b1 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 6) 7)) fun b2 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 9) 7)) fun b3 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 12) 7)) fun b4 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 15) 7)) fun b5 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 18) 7)) fun b6 =>
 z5 (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight code 21) 7)) fun b7 =>
 z5 (Nat.shiftRight code 24) fun ones =>
 z5 (Nat.shiftLeft 1 dst) fun bdst =>
  fun r => ⟨Nat.land (Nat.lor (mrB b0 b1 b2 b3 b4 b5 b6 b7 ones r).val (cond (r.val.testBit src) bdst 0)) 255,
   by rw [nat_land_eq]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)⟩
structure t3 where
 mask : z0
 raw : List z0
 goal : z0
 bound : Nat
 ok : s0 mask raw goal bound
def y1 (raw : List z0) (dom v : z0) : Bool :=
 List.rec false (fun a _ ih => cond (Nat.beq (Nat.land a dom) v) true ih) raw
theorem g11 (raw : List z0) (dom v : z0) (h : y1 raw dom v = true) : z4 dom v /\ ∃ a ∈ raw,Nat.land a dom = v:=by
 induction raw with
 | nil => cases h
 | cons a as ih =>
  change cond (Nat.beq (Nat.land a dom) v) true (y1 as dom v) = true at h
  cases he : Nat.beq (Nat.land a dom) v with
  | true =>
   have hv : Nat.land a dom = v:=Nat.beq_eq.mp he
   exact ⟨hv ▸ k5 (s8 dom),a,List.mem_cons_self,hv⟩
  | false =>
   rw [he] at h; simp only [cond_false] at h
   obtain ⟨hm,a',ha',hv⟩:=ih h
   exact ⟨hm,a',List.mem_cons_of_mem _ ha',hv⟩
def g34 (raw : List z0) (dom : z0) (stock : List z0) : Bool :=
 List.rec true (fun v _ ih => cond (y1 raw dom v) ih false) stock
theorem g91 (raw : List z0) (dom : z0) (stock : List z0) (h : g34 raw dom stock = true) : ∀ v ∈ stock,z4 dom v /\ ∃ a ∈ raw,Nat.land a dom = v:=by
 unfold g34 at h
 induction stock with
 | nil => intro v hv; cases hv
 | cons w ws ih =>
  intro v hv
  change cond (y1 raw dom w) (List.rec true (fun v _ ih => cond (y1 raw dom v) ih false) ws) false = true at h
  cases he : y1 raw dom w with
  | false => rw [he] at h; cases h
  | true =>
   rw [he] at h; simp only [cond_true] at h
   rcases List.mem_cons.mp hv with rfl | hv'
   · exact g11 raw dom v he
   · exact ih h v hv'
def z65 (mask : z0) (raw : List z0) (T : z0) (f98 : g5 e6) (f99 : Nat) (c38 : List t3) (ci w34 : Nat) : Bool :=
 match c38[Nat.land (Nat.shiftRight w34 30) 31]? with
 | none => false
 | some pk =>
  let c:=g6 ⟨0,0, []⟩ f99 f98 ci
  z5 c.dom fun c37 =>
  let code:=Nat.land w34 1073741823
  let ca:=Nat.shiftRight w34 35
  let f:=match ca with | 0 => mrP code | k + 1 => f26 code (Nat.shiftRight k 3) (Nat.land k 7)
  Nat.beq c.bound pk.bound &&
  Nat.beq (Nat.land pk.mask z6) pk.mask &&
  Nat.beq (Nat.land pk.goal pk.mask) pk.goal &&
  !Nat.beq pk.goal 0 && !Nat.beq pk.goal pk.mask &&
  z85 f mask raw T c37 pk.mask pk.raw pk.goal &&
  g34 raw c37 c.stock
theorem g57 {mask : z0} {raw : List z0} {T : z0} {f98 : g5 e6} {f99 : Nat} {c38 : List t3} {ci w34 : Nat} (h : z65 mask raw T f98 f99 c38 ci w34 = true) : t8 mask raw T (g6 ⟨0,0, []⟩ f99 f98 ci):=by
 unfold z65 at h
 cases hp : c38[Nat.land (Nat.shiftRight w34 30) 31]? with
 | none => rw [hp] at h; cases h
 | some pk =>
  rw [hp] at h
  dsimp only at h
  rw [g0] at h
  simp only [Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hb,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩:=h
  have h3' : pk.goal ≠ 0:=fun e => by rw [e] at h3; cases h3
  have h4' : pk.goal ≠ pk.mask:=fun e => by rw [e] at h4; exact absurd (Nat.beq_eq.mpr rfl) (by rw [h4]; decide)
  unfold t8
  rw [hb]
  exact ⟨z78 h1 ⟨h2,h3',h4'⟩ pk.ok h5,g91 raw _ _ h6⟩
def m9 (mask : z0) (raw : List z0) (T : z0) (f98 : g5 e6) (f99 : Nat) (c38 : List t3) (ci : Nat) : List Nat -> Bool
 | [] => true
 | e :: es => cond (z65 mask raw T f98 f99 c38 ci e)
  (m9 mask raw T f98 f99 c38 (Nat.add ci 1) es) false
def g60 (mask : z0) (raw : List z0) (T : z0) (f98 : g5 e6) (f99 : Nat) (c38 : List t3) (es : List Nat) : Bool :=
 z5 mask fun mask =>
 z5 T fun T =>
 k1 raw fun raw =>
  m9 mask raw T f98 f99 c38 0 es
theorem g14 {mask : z0} {raw : List z0} {T : z0} {f98 : g5 e6} {f99 : Nat} {c38 : List t3} : ∀ (es : List Nat) (ci : Nat),m9 mask raw T f98 f99 c38 ci es = true -> ∀ j < es.length,t8 mask raw T (g6 ⟨0,0, []⟩ f99 f98 (ci + j)):=by
 intro es
 induction es with
 | nil => intro ci _ j hj; cases hj
 | cons e es ih =>
  intro ci h j hj
  unfold m9 at h
  cases h1 : z65 mask raw T f98 f99 c38 ci e with
  | false => rw [h1] at h; cases h
  | true =>
   rw [h1] at h; simp only [cond_true] at h
   cases j with
   | zero => simpa using g57 h1
   | succ j' =>
    have heq : ci + (j' + 1) = Nat.add ci 1 + j':=by simp [nat_add_eq]; omega
    rw [heq]
    exact ih (Nat.add ci 1) h j' (by simp at hj; omega)
theorem d8 {mask : z0} {raw : List z0} {T : z0} {f98 : g5 e6} {f99 n : Nat} (c38 : List t3) (es : List Nat) (w14 : es.length = n) (h : g60 mask raw T f98 f99 c38 es = true) : ∀ ci < n,t8 mask raw T (g6 ⟨0,0, []⟩ f99 f98 ci):=by
 unfold g60 at h
 simp only [g0,z76] at h
 intro ci hci
 simpa using g14 es 0 h ci (w14 ▸ hci)
structure g64 where
 rows : r8 -> r8
 word : z0 -> z0
 sound : Function.Bijective rows /\ ∀ w,z4 z6 (word w) ∧
  ∀ r : r8,e5 r (word w) = e5 (rows r) w
def sw (eq l r sh : Nat) (f : r8 -> r8) (h : g24 eq l r sh f = true) : g64 :=
 ⟨f,g37 eq l r sh,d96 h⟩
def cp (a b : g64) : g64 :=
 ⟨fun r => a.rows (b.rows r),fun w => b.word (a.word w),d95 a.sound b.sound⟩
theorem n4 (a : g64) {mask goal : z0} (hm : z4 z6 mask) (hs : (Nat.beq (a.word mask) mask && Nat.beq (a.word goal) goal) = true) : d4 mask goal a.word:=by
 rw [Bool.and_eq_true] at hs
 refine t22 hm a.sound.1 a.sound.2 ?_ hs.2
 rw [List.all_eq_true]; intro r _
 rw [beq_iff_eq, ← (a.sound.2 mask).2 r,Nat.beq_eq.mp hs.1]
abbrev e89:=sw 0x9999999999999999999999999999999999999999999999999999999999999999 0x4444444444444444444444444444444444444444444444444444444444444444 0x2222222222222222222222222222222222222222222222222222222222222222 1 (mr 1 0 2 3 4 5 6 7 0) (by decide +kernel)
abbrev z23:=sw 0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5 0x5050505050505050505050505050505050505050505050505050505050505050 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a 3 (mr 2 1 0 3 4 5 6 7 0) (by decide +kernel)
abbrev t87:=sw 0xaa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55aa55 0x5500550055005500550055005500550055005500550055005500550055005500 0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa 7 (mr 3 1 2 0 4 5 6 7 0) (by decide +kernel)
abbrev z57:=sw 0xaaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555aaaa5555 0x5555000055550000555500005555000055550000555500005555000055550000 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa 15 (mr 4 1 2 3 0 5 6 7 0) (by decide +kernel)
abbrev t86:=sw 0xaaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555aaaaaaaa55555555 0x5555555500000000555555550000000055555555000000005555555500000000 0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa 31 (mr 5 1 2 3 4 0 6 7 0) (by decide +kernel)
abbrev t20:=sw 0xaaaaaaaaaaaaaaaa5555555555555555aaaaaaaaaaaaaaaa5555555555555555 0x5555555555555555000000000000000055555555555555550000000000000000 0xaaaaaaaaaaaaaaaa0000000000000000aaaaaaaaaaaaaaaa 63 (mr 6 1 2 3 4 5 0 7 0) (by decide +kernel)
abbrev tr07:=sw 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa55555555555555555555555555555555 0x5555555555555555555555555555555500000000000000000000000000000000 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa 127 (mr 7 1 2 3 4 5 6 0 0) (by decide +kernel)
abbrev r40:=sw 0xc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3 0x3030303030303030303030303030303030303030303030303030303030303030 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c 2 (mr 0 2 1 3 4 5 6 7 0) (by decide +kernel)
abbrev e23:=sw 0xcc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33cc33 0x3300330033003300330033003300330033003300330033003300330033003300 0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc 6 (mr 0 3 2 1 4 5 6 7 0) (by decide +kernel)
abbrev r39:=sw 0xcccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333cccc3333 0x3333000033330000333300003333000033330000333300003333000033330000 0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc 14 (mr 0 4 2 3 1 5 6 7 0) (by decide +kernel)
abbrev t85:=sw 0xcccccccc33333333cccccccc33333333cccccccc33333333cccccccc33333333 0x3333333300000000333333330000000033333333000000003333333300000000 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc 30 (mr 0 5 2 3 4 1 6 7 0) (by decide +kernel)
abbrev r38:=sw 0xf00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00f 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0 4 (mr 0 1 3 2 4 5 6 7 0) (by decide +kernel)
abbrev g23:=sw 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0ff0f00f0f 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0000 0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0 12 (mr 0 1 4 3 2 5 6 7 0) (by decide +kernel)
abbrev t84:=sw 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f 0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f00000000 0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0 28 (mr 0 1 5 3 4 2 6 7 0) (by decide +kernel)
abbrev g36:=sw 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0000000000000000 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0 60 (mr 0 1 6 3 4 5 2 7 0) (by decide +kernel)
abbrev t19:=sw 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000000000000000000 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0 124 (mr 0 1 7 3 4 5 6 2 0) (by decide +kernel)
abbrev r37:=sw 0xff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ff 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00 8 (mr 0 1 2 4 3 5 6 7 0) (by decide +kernel)
abbrev f71:=sw 0xff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ffff00ff0000ff00ff 0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00000000 0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00 24 (mr 0 1 2 5 4 3 6 7 0) (by decide +kernel)
abbrev f70:=sw 0xff00ff00ff00ff0000ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff 0xff00ff00ff00ff000000000000000000ff00ff00ff00ff0000000000000000 0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00 56 (mr 0 1 2 6 4 5 3 7 0) (by decide +kernel)
abbrev f69:=sw 0xffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffff 0xffff000000000000ffff000000000000ffff000000000000ffff00000000 0xffff000000000000ffff000000000000ffff000000000000ffff0000 16 (mr 0 1 2 3 5 4 6 7 0) (by decide +kernel)
abbrev e88:=sw 0xffff0000ffff00000000ffff0000ffffffff0000ffff00000000ffff0000ffff 0xffff0000ffff00000000000000000000ffff0000ffff0000000000000000 0xffff0000ffff00000000000000000000ffff0000ffff0000 48 (mr 0 1 2 3 6 5 4 7 0) (by decide +kernel)
abbrev s37:=sw 0xffff0000ffff0000ffff0000ffff00000000ffff0000ffff0000ffff0000ffff 0xffff0000ffff0000ffff0000ffff00000000000000000000000000000000 0xffff0000ffff0000ffff0000ffff0000 112 (mr 0 1 2 3 7 5 6 4 0) (by decide +kernel)
abbrev r36:=sw 0xffffffffffffffff00000000000000000000000000000000ffffffffffffffff 0xffffffffffffffff00000000000000000000000000000000 0xffffffffffffffff0000000000000000 64 (mr 0 1 2 3 4 5 7 6 0) (by decide +kernel)
def v0 : z0:=0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def v1 : z0:=0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
def v2 : z0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
def v3 : z0:=0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
def v4 : z0:=0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
def v5 : z0:=0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
def v6 : z0:=0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
def v7 : z0:=0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
def f67 : List z0:=[v0,v1,v2,v3,v4,v5,v6,v7]
def e92 : List z0 -> Nat -> Nat -> z0
 | [],_,_ => z6
 | w :: ws,free,ones =>
  z5 (e92 ws (Nat.shiftRight free 1) (Nat.shiftRight ones 1)) fun rest =>
  if free.testBit 0 then rest else
   Nat.land rest (if ones.testBit 0 then w else Nat.xor z6 w)
def dm (code : Nat) : z0 :=
 z5 (e92 f67 (Nat.land code 255) (Nat.land (Nat.shiftRight code 8) 255)) fun cube =>
 z5 (Nat.shiftRight code 16) fun pair =>
 if pair == 0 then cube else
  let a:=f67.getD (Nat.land pair 7) 0
  let b:=f67.getD (Nat.shiftRight pair 3) 0
  Nat.land cube (Nat.xor z6 (Nat.xor a b))
def mkR (m : z0) (vs : List z0) : List z0:=vs.map (fun v => Nat.land v m)
def t6 : Nat -> Nat -> List (r8 × r8)
 | 0,_ => []
 | n + 1,code =>
  (z88 code 8,z88 code 0) :: t6 n (Nat.shiftRight code 16)
def z63 : z0:=0x330033
def z82 : z0:=0x320020
def g79 : List z0:=mkR z63 [v0,v2,v4]
theorem f53 : ∀ a ∈ g79,d6 z63 z82 g79 a :=
 g4 (ps:=[1029,261,273]) (by decide +kernel)
def d74 : List (r8 × r8):=t6 16 0x1500140111040510151015041501140011000500141014041110110105040501
def s77 : List g3:=z96 g79 [(0xbecf,0x4205),(0xdf73,0x2412),(0xefbc,0x1828)]
def e48 : g5 e6:=E
theorem e99 : ∀ ci < 0,t8 z63 g79 z82 (g6 ⟨0,0,[]⟩ 0 e48 ci):=by
 intro ci hci
 omega
def f54 : g5 g8:=(u 0)
def d73 : List (z0 -> z0):=[]
abbrev e47:=f9 d73
theorem s78 : ∀ i,d4 z63 z82 (e47 i):=by
 apply t7
 intro f hf
 simp only [d73,List.mem_cons,List.not_mem_nil,or_false] at hf
def s79 : Nat -> Bool:=t2 z9 z63 z82 (Nat.sub (Nat.shiftLeft 1 d74.length) 1) e47 1 3 s77 f54 0 e48 0
def f80 : Nat -> Nat -> Bool:=t9 z9 z63 z82 (Nat.sub (Nat.shiftLeft 1 d74.length) 1) e47 1 3 s77 f54 0 e48 0
theorem m21S (s n : Nat) (h : f80 s n = true) : ac s79 s n:=w6 h
theorem q0 : ac s79 0 1:=m21S 0 1 (by decide +kernel)
theorem f55 : ac s79 0 1:=q0
theorem t43 : s0 z63 g79 z82 4 :=
 k8 (pairs:=d74) (sym:=e47) (ncuts:=0) (c40:=s77) (dag:=f54) (p10:=0) (f99:=0) (count:=1) (by decide +kernel) (by decide +kernel) s78 f53 e99 f55 (by decide +kernel)
def g88 : t3:=⟨z63,g79,z82,4,t43⟩
def z64 : z0:=0xffff
def z83 : z0:=0xeea0
def g83 : List z0:=mkR z64 [v0,v1,v2,v3]
theorem f60 : ∀ a ∈ g83,d6 z64 z83 g83 a :=
 g4 (ps:=[1029,2058,261,265]) (by decide +kernel)
def d81 : List (r8 × r8):=t6 64 0xf000e010d020b04070809060f080f040f020f010e000d000b0007000e030d060d030b0c0b06070c0a040a0109040902050805020f0c0f060f030e080e040e020d080d040d010b080b020b010704070207010a00090005000a0c0a060a03090c0903050c050605030e0c0e060d0c0b03070607030a080a020908090105040501
def r13 : List g3:=z96 g83 [(0xbfddf3f8ffb1f3cf,0x4042840824829145),(0xdbee7c3f1fce0df0,0x2483a1590906b5d0),(0xebf790ffe3907ec3,0x15017a32420d6e82),(0xf7fbef3ffc6f8f3c,0xa0050a490094a28)]
def e77 : g5 e6:=E
theorem t10 : ∀ ci < 0,t8 z64 g83 z83 (g6 ⟨0,0,[]⟩ 0 e77 ci):=by
 intro ci hci
 omega
def f61 : g5 g8:=(u 0)
def d80 : List (z0 -> z0):=[]
abbrev e76:=f9 d80
theorem r14 : ∀ i,d4 z64 z83 (e76 i):=by
 apply t7
 intro f hf
 simp only [d80,List.mem_cons,List.not_mem_nil,or_false] at hf
def r15 : Nat -> Bool:=t2 z9 z64 z83 (Nat.sub (Nat.shiftLeft 1 d81.length) 1) e76 1 3 r13 f61 0 e77 0
def f83 : Nat -> Nat -> Bool:=t9 z9 z64 z83 (Nat.sub (Nat.shiftLeft 1 d81.length) 1) e76 1 3 r13 f61 0 e77 0
theorem m15S (s n : Nat) (h : f83 s n = true) : ac r15 s n:=w6 h
theorem q1 : ac r15 0 1:=m15S 0 1 (by decide +kernel)
theorem f62 : ac r15 0 1:=q1
theorem f59 : s0 z64 g83 z83 4 :=
 k8 (pairs:=d81) (sym:=e76) (ncuts:=0) (c40:=r13) (dag:=f61) (p10:=0) (f99:=0) (count:=1) (by decide +kernel) (by decide +kernel) r14 f60 t10 f62 (by decide +kernel)
def t13 : t3:=⟨z64,g83,z83,4,f59⟩
def d22 : z0:=0x555500005555
def e40 : z0:=0x555400004400
def e39 : List z0:=mkR d22 [v1,v2,v3,v5]
theorem f46 : ∀ a ∈ e39,d6 d22 e40 e39 a :=
 g4 (ps:=[2058,8228,522,546]) (by decide +kernel)
theorem s69 : s0 d22 e39 e40 5 :=
 m7 (dom:=0x50500000505) 20673 t43 f46 (by decide +kernel) (by decide +kernel)
def t76 : t3:=⟨d22,e39,e40,5,s69⟩
def x8 : z0:=0x3300330000000000330033
def y5 : z0:=0x3300320000000000320020
def z70 : List z0:=mkR x8 [v0,v2,v4,v6]
theorem f34 : ∀ a ∈ z70,d6 x8 y5 z70 a :=
 g4 (ps:=[1029,261,273,321]) (by decide +kernel)
def d60 : List (r8 × r8):=t6 55 0x5500540151044510154055405510550455015400510045001500500450014410440141104104144014011140110405400510544054105404514051105101454045044501151015041501500044004100140011000500504050104440440441404101141014041110110105040501
def s42 : List g3:=z96 z70 [(0x5fdc33c7fcb0cf,0x20414401240045),(0x6fecccf8fd5333,0x10821108480112),(0x77f70f3f1e6c3c,0x900a052100428),(0x7bfbf03fe38fc0,0x6000aa4800a80)]
def e34 : g5 e6:=(Q (mc z70 (dm 21) 4) (mc z70 (dm 81) 4) (mc z70 (dm 69) 4) (mc z70 (dm 84) 4))
theorem e95 : ∀ ci < 4,t8 x8 z70 y5 (g6 ⟨0,0,[]⟩ 2 e34 ci) :=
 d8 [g88] [0x4080,0x6080,0x6100,0x6102] rfl (by decide +kernel)
def f35 : g5 g8:=(Q (k 0 0x4030201 0x95237000911370008d1270008903700085027002017) (k 4405 0x302 0x6134) (k 23 0x2010403 0x1212450011d235001191450041350191f049010970450091f03900097035) (w 8500 0x302))
abbrev s51:=g23
theorem r51 : d4 x8 y5 s51.word:=n4 s51 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s50:=cp (g23) g36
theorem r50 : d4 x8 y5 s50.word:=n4 s50 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s49:=cp (z57) z23
theorem r49 : d4 x8 y5 s49.word:=n4 s49 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s48:=cp (cp (z57) z23) g36
theorem r48 : d4 x8 y5 s48.word:=n4 s48 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s47:=cp (z57) g36
theorem r47 : d4 x8 y5 s47.word:=n4 s47 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s46:=e88
theorem r46 : d4 x8 y5 s46.word:=n4 s46 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s45:=z23
theorem r45 : d4 x8 y5 s45.word:=n4 s45 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s44:=cp (z23) e88
theorem r44 : d4 x8 y5 s44.word:=n4 s44 (by unfold z4; decide +kernel) (by decide +kernel)
def d59 : List (z0 -> z0):=[s51.word,s50.word,s49.word,s48.word,s47.word,s46.word,s45.word,s44.word]
abbrev e32:=f9 d59
theorem s43 : ∀ i,d4 x8 y5 (e32 i):=by
 apply t7
 intro f hf
 simp only [d59,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact r51
 · exact r50
 · exact r49
 · exact r48
 · exact r47
 · exact r46
 · exact r45
 · exact r44
def s52 : Nat -> Bool:=t2 z9 x8 y5 (Nat.sub (Nat.shiftLeft 1 d60.length) 1) e32 4 6 s42 f35 2 e34 2
def f74 : Nat -> Nat -> Bool:=t9 z9 x8 y5 (Nat.sub (Nat.shiftLeft 1 d60.length) 1) e32 4 6 s42 f35 2 e34 2
theorem m85S (s n : Nat) (h : f74 s n = true) : ac s52 s n:=w6 h
theorem q2 : ac s52 0 4:=m85S 0 4 (by decide +kernel)
theorem f36 : ac s52 0 4:=q2
theorem e33 : s0 x8 z70 y5 7 :=
 k8 (pairs:=d60) (sym:=e32) (ncuts:=4) (c40:=s42) (dag:=f35) (p10:=2) (f99:=2) (count:=4) (by decide +kernel) (by decide +kernel) s43 f34 e95 f36 (by decide +kernel)
def d90 : t3:=⟨x8,z70,y5,7,e33⟩
def g55 : z0:=0x505000005050000050500000505
def d89 : z0:=0x504000005040000050400000400
def d44 : List z0:=mkR g55 [v1,v3,v5,v6]
theorem f18 : ∀ a ∈ d44,d6 g55 d89 d44 a :=
 g4 (ps:=[2058,522,546,578]) (by decide +kernel)
theorem e83 : s0 g55 d44 d89 5 :=
 m7 (dom:=0x5050000000000000505) 24769 t43 f18 (by decide +kernel) (by decide +kernel)
def e18 : t3:=⟨g55,d44,d89,5,e83⟩
def d23 : z0:=0xffffffff
def e42 : z0:=0xfefeeea0
def e41 : List z0:=mkR d23 [v0,v1,v2,v3,v4]
theorem f48 : ∀ a ∈ e41,d6 d23 e42 e41 a :=
 g4 (ps:=[1029,2058,261,265,273]) (by decide +kernel)
theorem f47 : s0 d23 e41 e42 6 :=
 m7 (dom:=0x33333333) 2256 s69 f48 (by decide +kernel) (by decide +kernel)
def r23 : t3:=⟨d23,e41,e42,6,f47⟩
def z62 : z0:=0xffff000000000000ffff
def z81 : z0:=0xfffe000000000000eea0
def z98 : List z0:=mkR z62 [v0,v1,v2,v3,v6]
theorem f38 : ∀ a ∈ z98,d6 z62 z81 z98 a :=
 g4 (ps:=[1029,2058,261,265,321]) (by decide +kernel)
def d62 : List (r8 × r8):=t6 128 0x450043000e000d000b0007004c064a0c4a064a03490c4903460c4603450c4506450343060e030d060d030b0c0b06070c4804480248014408440244014208420442014108410441020a400a040a010940090409020540050805024e0c4e064d0c4b03470647030f0c0f060f034c404c084c044a404a084a024940490849014640460446024540450445014340430243010e080e040e020d080d040d010b080b020b0107040702070148004400420041000a0009000500480c440c44064206420341030a0c0a060a03090c0903050c050605034c0c460643030e0c0e060d0c0b0307060703484048084440440442404202414041010a080a020908090105040501
def s53 : List g3:=z96 z98 [(0xdc33df0071f9fc0e3f1ff1608f93c0cf,0x54a8248200a4020904900194914045),(0x6dcc67038e06fc71c7e3f283703dc330,0x2d5fa48104aec1042212007b5b5c110),(0xb60fb91c003f7f81f8fc742c03eecc03,0x3ab5781248758809048401e6b6e8402),(0x3bf03ee00fc79ffe00ff88d07c4f303c,0x12a051240151124009200184a4a1028),(0xc3ffc0fff007e3ffff000f1f80703fc0,0x92002492400000000002a80)]
def e36 : g5 e6:=(N (mc z98 (dm 69) 4) (mc z98 (dm 74) 4))
theorem e96 : ∀ ci < 2,t8 z62 z98 z81 (g6 ⟨0,0,[]⟩ 1 e36 ci) :=
 d8 [g88] [0x6080,0x60c1] rfl (by decide +kernel)
def f39 : g5 g8:=(w 0 0x201)
def d61 : List (z0 -> z0):=[]
abbrev e35:=f9 d61
theorem s54 : ∀ i,d4 z62 z81 (e35 i):=by
 apply t7
 intro f hf
 simp only [d61,List.mem_cons,List.not_mem_nil,or_false] at hf
def s55 : Nat -> Bool:=t2 z9 z62 z81 (Nat.sub (Nat.shiftLeft 1 d62.length) 1) e35 1 6 s53 f39 0 e36 1
def f75 : Nat -> Nat -> Bool:=t9 z9 z62 z81 (Nat.sub (Nat.shiftLeft 1 d62.length) 1) e35 1 6 s53 f39 0 e36 1
theorem m79S (s n : Nat) (h : f75 s n = true) : ac s55 s n:=w6 h
theorem q3 : ac s55 0 1:=m79S 0 1 (by decide +kernel)
theorem f40 : ac s55 0 1:=q3
theorem f37 : s0 z62 z98 z81 7 :=
 k8 (pairs:=d62) (sym:=e35) (ncuts:=2) (c40:=s53) (dag:=f39) (p10:=0) (f99:=1) (count:=1) (by decide +kernel) (by decide +kernel) s54 f38 e96 f40 (by decide +kernel)
def t11 : t3:=⟨z62,z98,z81,7,f37⟩
def d21 : z0:=0xf0f0f0f000000000f0f0f0f
def e31 : z0:=0xf0f0f0e000000000e0e0e00
def e30 : List z0:=mkR d21 [v0,v1,v3,v4,v6]
theorem f33 : ∀ a ∈ e30,d6 d21 e31 e30 a :=
 g4 (ps:=[2057,2058,265,273,321]) (by decide +kernel)
theorem f32 : s0 d21 e30 e31 6 :=
 m7 (dom:=0x50505050000000005050505) 1149960 e83 f33 (by decide +kernel) (by decide +kernel)
def f19 : t3:=⟨d21,e30,e31,6,f32⟩
def g54 : z0:=0x5555000055550000555500005555
def d88 : z0:=0x5554000055540000555400004400
def d43 : List z0:=mkR g54 [v1,v2,v3,v5,v6]
theorem f17 : ∀ a ∈ d43,d6 g54 d88 d43 a :=
 g4 (ps:=[2058,8228,522,546,578]) (by decide +kernel)
theorem f16 : s0 g54 d43 d88 6 :=
 m7 (dom:=0x505000005050000050500000505) 1738248 e83 f17 (by decide +kernel) (by decide +kernel)
def r30 : t3:=⟨g54,d43,d88,6,f16⟩
def z32 : z0:=0xf000f000f000f000f000f000f000f
def z49 : z0:=0xf000e000f000e000e000c000e0000
def z21 : List z0:=mkR z32 [v0,v1,v4,v5,v6]
theorem f11 : ∀ a ∈ z21,d6 z32 z49 z21 a :=
 g4 (ps:=[4113,4114,273,546,321]) (by decide +kernel)
def g86 : List (r8 × r8):=t6 128 0x62216203613061035260523052035160513051215103436043213260322132033160310323602330133013215020500250014220421042014120411041022240221022011240122012011140112011027260723071607130712163606321630353033330332133037040702070106240622062026140612061015240521052025140511051014340430243013220321032023120311031012320230223011310130213015000420041002200120011005060503042604203416041214103226022302221220312301203113011211103706070306260616061214303323031303121232123031303504050104240420241404101222022021210120211101101
def t71 : List g3:=z96 z21 [(0x31f8fc0e073ff038fc7fc90e071df0c3,0xd26b4490480bb008241240166b0cf041),(0xce1f3c71f8c7f1c71f8fd631f826733c,0x52214102010190410884801229043114),(0xfe7cf803ff8fe07e3f1e3c01fc39c0f,0x2480182480504202412100409443040a),(0xf007f001c0ff7ff803fe0401e0fbe030,0xaddebe4812fe6490024800edd6fbc020),(0xfff803fe00ff8ffffc0038fe00fc0fc0,0x914a00124a40924900000a900b00a80)]
def d86 : g5 e6:=(Q (mc z21 (dm 8273) 4) (mc z21 (dm 51) 4) (mc z21 (dm 82) 4) (mc z21 (dm 99) 4))
theorem e81 : ∀ ci < 4,t8 z32 z21 z49 (g6 ⟨0,0,[]⟩ 2 d86 ci) :=
 d8 [g88,t13] [0x20006100,0x6101,0x40000941,0x40000d41] rfl (by decide +kernel)
def r19 : g5 g8:=(N (k 0 0x4030201 0x2247) (k 583 0x10302 0x200f038))
def d12 : List (z0 -> z0):=[]
abbrev d41:=f9 d12
theorem s32 : ∀ i,d4 z32 z49 (d41 i):=by
 apply t7
 intro f hf
 simp only [d12,List.mem_cons,List.not_mem_nil,or_false] at hf
def t72 : Nat -> Bool:=t2 z9 z32 z49 (Nat.sub (Nat.shiftLeft 1 g86.length) 1) d41 2 6 t71 r19 1 d86 2
def f65 : Nat -> Nat -> Bool:=t9 z9 z32 z49 (Nat.sub (Nat.shiftLeft 1 g86.length) 1) d41 2 6 t71 r19 1 d86 2
theorem f85 (s n : Nat) (h : f65 s n = true) : ac t72 s n:=w6 h
theorem q4 : ac t72 0 2:=f85 0 2 (by decide +kernel)
theorem f12 : ac t72 0 2:=q4
theorem f10 : s0 z32 z21 z49 7 :=
 k8 (pairs:=g86) (sym:=d41) (ncuts:=4) (c40:=t71) (dag:=r19) (p10:=1) (f99:=2) (count:=2) (by decide +kernel) (by decide +kernel) s32 f11 e81 f12 (by decide +kernel)
def r28 : t3:=⟨z32,z21,z49,7,f10⟩
def g53 : z0:=0x330033003300330033003300330033
def d85 : z0:=0x330032003300320032003000320020
def d40 : List z0:=mkR g53 [v0,v2,v4,v5,v6]
theorem r99 : ∀ a ∈ d40,d6 g53 d85 d40 a :=
 g4 (ps:=[1029,261,273,1060,321]) (by decide +kernel)
theorem t83 : s0 g53 d40 d85 8 :=
 m7 (dom:=0x3300330000000000330033) 1589376 e33 r99 (by decide +kernel) (by decide +kernel)
def f25 : t3:=⟨g53,d40,d85,8,t83⟩
def g51 : z0:=0x55550000555500000000000000000000555500005555
def d79 : z0:=0x55550000555400000000000000000000555400004400
def d36 : List z0:=mkR g51 [v1,v2,v3,v5,v7]
theorem r90 : ∀ a ∈ d36,d6 g51 d79 d36 a :=
 g4 (ps:=[2058,8228,522,546,642]) (by decide +kernel)
theorem r89 : s0 g51 d36 d79 8 :=
 m7 (dom:=0x5050000050500000000000000000000050500000505) 1855681 e33 r90 (by decide +kernel) (by decide +kernel)
def t12 : t3:=⟨g51,d36,d79,8,r89⟩
def e0 : z0:=0x330033000000000033003300000000003300330000000000330033
def e2 : z0:=0x330033000000000033003200000000003300320000000000320020
def x9 : List z0:=mkR e0 [v0,v2,v4,v6,v7]
theorem r81 : ∀ a ∈ x9,d6 e0 e2 x9 a :=
 g4 (ps:=[1029,261,273,321,385]) (by decide +kernel)
def g80 : List (r8 × r8):=t6 128 0x54805401518051044580451015801540d480d440d410d404d180d140d110d101c580c540c504c50195809510950495015540551055045501d000c400c1009400910085005400510045001500c010c004c001904090049001844084108401814081108104508050045001448044104401418041104104148014401401118011401104058005400510d080d040d010c480c440c404c180c140c101948094109404918091109101858085048501544054105404514051105101454045044501151015041501c000900084008100500044004100140011000500c080c040908090108480840481808101504050104440440441404101141014041110110105040501
def t44 : List g3:=z96 x9 [(0x3f0ffff2dc01c0e3f038fc7fc4b030cf,0x40011110009209040008241240001045),(0xcff0fff56c0e071c71c71f8fc950c333,0x10102220012050208041088480004112),(0xf3ff0ff9b470381f8e07e3f1d2630c3c,0x4220440020482401202412100010428),(0xfcfff0fe3b803fe00ff803fe238c0fc0,0x1444080004900092490024800040a80),(0xffff0fc3ffc0000ffffc003c0ff000,0xaa8888000000249249249000000aa000)]
def d76 : g5 e6:=(S (mc x9 (dm 85) 7) (mc x9 (dm 133) 4) (mc x9 (dm 212) 7) E (mc x9 (dm 197) 7) E (mc x9 (dm 193) 4) E (mc x9 (dm 149) 7) (mc x9 (dm 145) 4) (mc x9 (dm 208) 4) E (mc x9 (dm 209) 7) E (mc x9 (dm 196) 4) E)
theorem e71 : ∀ ci < 10,t8 e0 x9 e2 (g6 ⟨0,0,[]⟩ 4 d76 ci) :=
 d8 [d90,g88] [0x184080,0x1c4080,0x1c6080,0x1c6100,0x1c6102,0x40007184,0x40007180,0x40007182,0x40007080,0x40007100] rfl (by decide +kernel)
def s89 : g5 g8:=(S (N (N (k 0 0x504030201 0xa5347000a12470009d2370009914700095137000911270008d0470008903700085027002017) (v 122936 8)) (W 61780 0x8070206)) (N (K 28980 0x608070402 0x38173450291f2490309724500017149000171450281704902817045) (K 86341 0x609040208 0xe194550622f359030a7355059272590509725503815503414400729135004291340491f059040970550075904600465044032030)) (N (Z 12368) (K 78148 0x30906 0x689724500817149008171450381704903817045)) (N (W 45364 0x40302) (Y 98645 0x989f254090171540889f144080971340789705407097044)) (N (K 4149 0x608070201050403 0x22f457003c935500385345003c525500391245003bd15500e145001a705b0033d059001a7057001bd055001a704b00c049001a7047006045) (K 69701 0x2010306 0xb01f4550a81f35501027155011270590a097055)) (N (K 36953 0x8040702 0xc02f1540b82f1440109f124) (K 98628 0x6080a09 0xd92734906897345059a72490509f2450d11f1490409714500d851300c92704907897045036020)) (N (K 8265 0x504030102 0xe8274550282735500027255001a70590509f0550e097016) (K 86324 0x6080302010507 0x2e34700a2d2490082d2470040d24500a29239008292370040923500a55149008551470047914500a51139008511370047513500a71049008710470046d04500a690390086903700465035)) (N (W 53572 0x60802) (K 4935 0x6090105030402 0xeb956500ead465062b7369030af36500ee126500c3525400c29244006a9235003a923400edd16500c3115403014401a13500e1341011f0690f897065006d9056003d90540069d0460039d04400a2f03e0101d03c0f11f03904003800a2f0360f11f03500603403e030)) (N (K 23 0x60302010504 0xf4145700f3d35703c34700ab925500ab524500ab123500aad15500aa914502a135008ad059004ad0570012d055008a9049004a904700129045022039012037004035) (K 4153 0x2010306 0xab7457009cd355009b1345009bd2550262450093d055024045)) (N (K 4151 0x4080702010306 0x7cd465007b1455007bd36501e355006bd26501a255005bd1650161550053d0690509f0650140590e09f055) (V 98352 8)) (N (U 12376) (K 4405 0x60802010403 0x3a45700c4935500c05345009ad259007ad25700399255009a9249007a92470039524500c3d15503014502c134009d5059007d5057003a1055009d1049007d10470039d045)) (N (K 37461 0x804060702 0x73115401c144018134) (K 87127 0x10403 0x2e46400e492640309f25400e3d2440509f23400e051640109f1540381440e09f134110970641189705c10897054118970441109703c10897034)) (N (K 8261 0x504030201 0xb01f4550a81f3550f01f2550e01f1550e11f05a0e11f05900a0580a0970550e11f0520080500b01704a0a81703a0f01702a0e01701a) (K 70213 0x9030206 0x3817455030972550092f1550281441211f0590a097055)) (N (K 37205 0x40302 0x181340101f12c0001f038) (V 106528 9)) (N (K 8517 0x60807050402 0xe81745502817355001272590509725500127155004311440101340011f12d0491f05904097055) (K 90951 0x40103 0x689f2541409f2441389f2341309f1541289f1440989f1341189705c108970541109704c108970441089703c11097034)) (N (K 37717 0x8070206 0x2015401c1440b8af12c) (V 122928 8)))
abbrev t53:=g23
theorem s88 : d4 e0 e2 t53.word:=n4 t53 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t52:=cp (g23) g36
theorem s87 : d4 e0 e2 t52.word:=n4 t52 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t51:=cp (cp (g23) g36) t19
theorem s86 : d4 e0 e2 t51.word:=n4 t51 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t50:=cp (z57) z23
theorem s85 : d4 e0 e2 t50.word:=n4 t50 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t49:=cp (cp (z57) z23) g36
theorem s84 : d4 e0 e2 t49.word:=n4 t49 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t48:=cp (cp (cp (z57) z23) g36) t19
theorem s83 : d4 e0 e2 t48.word:=n4 t48 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t47:=cp (z57) g36
theorem s82 : d4 e0 e2 t47.word:=n4 t47 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t46:=cp (cp (z57) g36) t19
theorem s81 : d4 e0 e2 t46.word:=n4 t46 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t45:=cp (cp (cp (z57) g36) tr07) z23
theorem s80 : d4 e0 e2 t45.word:=n4 t45 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e69:=e88
theorem s25 : d4 e0 e2 e69.word:=n4 e69 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e68:=cp (e88) s37
theorem s24 : d4 e0 e2 e68.word:=n4 e68 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e67:=z23
theorem s23 : d4 e0 e2 e67.word:=n4 e67 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e66:=cp (z23) e88
theorem s22 : d4 e0 e2 e66.word:=n4 e66 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e65:=cp (cp (z23) e88) s37
theorem s21 : d4 e0 e2 e65.word:=n4 e65 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e64:=r36
theorem s20 : d4 e0 e2 e64.word:=n4 e64 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e63:=cp (s37) e88
theorem s19 : d4 e0 e2 e63.word:=n4 e63 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e62:=cp (cp (z57) z23) r36
theorem s18 : d4 e0 e2 e62.word:=n4 e62 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e61:=cp (g23) r36
theorem s17 : d4 e0 e2 e61.word:=n4 e61 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e60:=cp (z23) r36
theorem s16 : d4 e0 e2 e60.word:=n4 e60 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e59:=cp (g36) g23
theorem s15 : d4 e0 e2 e59.word:=n4 e59 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e58:=cp (cp (g36) g23) s37
theorem s14 : d4 e0 e2 e58.word:=n4 e58 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e57:=cp (cp (t20) g23) z23
theorem s13 : d4 e0 e2 e57.word:=n4 e57 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e56:=cp (cp (cp (t20) t19) z57) g23
theorem s12 : d4 e0 e2 e56.word:=n4 e56 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e55:=cp (cp (t20) t19) g23
theorem s11 : d4 e0 e2 e55.word:=n4 e55 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e54:=cp (t20) z23
theorem s10 : d4 e0 e2 e54.word:=n4 e54 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e53:=cp (cp (t20) z23) g23
theorem t99 : d4 e0 e2 e53.word:=n4 e53 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e52:=cp (cp (t20) z23) t19
theorem t98 : d4 e0 e2 e52.word:=n4 e52 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e51:=cp (cp (cp (t20) z23) g23) s37
theorem t97 : d4 e0 e2 e51.word:=n4 e51 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e50:=g36
theorem t96 : d4 e0 e2 e50.word:=n4 e50 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e49:=cp (g36) t19
theorem t95 : d4 e0 e2 e49.word:=n4 e49 (by unfold z4; decide +kernel) (by decide +kernel)
def g97 : List (z0 -> z0):=[t53.word,t52.word,t51.word,t50.word,t49.word,t48.word,t47.word,t46.word,t45.word,e69.word,e68.word,e67.word,e66.word,e65.word,e64.word,e63.word,e62.word,e61.word,e60.word,e59.word,e58.word,e57.word,e56.word,e55.word,e54.word,e53.word,e52.word,e51.word,e50.word,e49.word]
abbrev d33:=f9 g97
theorem t94 : ∀ i,d4 e0 e2 (d33 i):=by
 apply t7
 intro f hf
 simp only [g97,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact s88
 · exact s87
 · exact s86
 · exact s85
 · exact s84
 · exact s83
 · exact s82
 · exact s81
 · exact s80
 · exact s25
 · exact s24
 · exact s23
 · exact s22
 · exact s21
 · exact s20
 · exact s19
 · exact s18
 · exact s17
 · exact s16
 · exact s15
 · exact s14
 · exact s13
 · exact s12
 · exact s11
 · exact s10
 · exact t99
 · exact t98
 · exact t97
 · exact t96
 · exact t95
def t54 : Nat -> Bool:=t2 z9 e0 e2 (Nat.sub (Nat.shiftLeft 1 g80.length) 1) d33 33 9 t44 s89 6 d76 4
def f56 : Nat -> Nat -> Bool:=t9 z9 e0 e2 (Nat.sub (Nat.shiftLeft 1 g80.length) 1) d33 33 9 t44 s89 6 d76 4
theorem f81 (s n : Nat) (h : f56 s n = true) : ac t54 s n:=w6 h
theorem q5 : ac t54 0 33:=f81 0 33 (by decide +kernel)
theorem r82 : ac t54 0 33:=q5
theorem e70 : s0 e0 x9 e2 10 :=
 k8 (pairs:=g80) (sym:=d33) (ncuts:=10) (c40:=t44) (dag:=s89) (p10:=6) (f99:=4) (count:=33) (by decide +kernel) (by decide +kernel) t94 r81 e71 r82 (by decide +kernel)
def r25 : t3:=⟨e0,x9,e2,10,e70⟩
def g49 : z0:=0x50500000505000005050000050500000505000005050000050500000505
def d72 : z0:=0x50500000505000005050000050400000504000005040000050400000400
def d31 : List z0:=mkR g49 [v1,v3,v5,v6,v7]
theorem r78 : ∀ a ∈ d31,d6 g49 d72 d31 a :=
 g4 (ps:=[2058,522,546,578,642]) (by decide +kernel)
theorem t82 : s0 g49 d31 d72 8 :=
 m7 (dom:=0x505000000000000050500000000000005050000000000000505) 1859777 e33 r78 (by decide +kernel) (by decide +kernel)
def r24 : t3:=⟨g49,d31,d72,8,t82⟩
def c2 : z0:=0xffffffffffffffff
def c8 : z0:=0xfffefffcfefeeea0
def s6 : List z0:=mkR c2 [v0,v1,v2,v3,v4,v5]
theorem f43 : ∀ a ∈ s6,d6 c2 c8 s6 a :=
 g4 (ps:=[1029,2058,261,265,273,546]) (by decide +kernel)
def d64 : List (r8 × r8):=t6 128 0x290829012620260426022520250425012320230223011c101c081c041a101a081a021910190819011610160416021510150415011310130213010e080e040e020d080d040d010b080b020b010704070207012800240022001400120011000a0009000500283028212818280c24302421240c2406223022212206220314301418140c1406123012181206120311301121111811030a180a0c0a060a0309210918090c09030521050c050605033830381834303230313031212c0c292126062521232123031c181c0c1a181918160613030e0c0e060d0c0b03070607032820280824202404222022021410140412101202111011010a080a020908090105040501
def s56 : List g3:=z96 s6 [(0xc7e071f8ff82c00003c3fc35c53c00cf,0x412010482480111405466415c1140045),(0x38e38e3f1f95003c3c3c0042cbdc3330,0x84082110900004c4c4c4c02435c1110),(0x3f1c0fc7e3a843c3c0003c8b32eccc03,0x12040482420004c8c818980a12e84402),(0xc01ff007fc41bc00003fc30c3cf3003c,0x8009200490000c8190b191083ca10028),(0x1ffff8000e0003ffc003f03f000fc0,0x12492000002a2332a103e02c000a80),(0xffe0000000703ffc000003ffc003f000,0x2480000000003332230222f58002a000)]
def e38 : g5 e6:=(S (N (mc s6 (dm 21) 4) (mc s6 (dm 29) 5)) (N (mc s6 (dm 1114158) 4) (mc s6 (dm 524351) 7)) (N (mc s6 (dm 51) 4) (mc s6 (dm 1703965) 4)) (N (mc s6 (dm 46) 5) (mc s6 (dm 31) 6)) (N (mc s6 (dm 60) 4) (mc s6 (dm 43) 5)) (N (mc s6 (dm 2293820) 4) (mc s6 (dm 2621491) 4)) (N (mc s6 (dm 524347) 5) (mc s6 (dm 15) 4)) (N (mc s6 (dm 2621501) 5) (mc s6 (dm 1703967) 5)) (N (mc s6 (dm 42) 4) (mc s6 (dm 524311) 4)) (N (mc s6 (dm 58) 5) (mc s6 (dm 1703999) 7)) (N (mc s6 (dm 57) 4) (mc s6 (dm 55) 6)) (N (mc s6 (dm 524319) 5) (mc s6 (dm 524327) 4)) (N (mc s6 (dm 30) 4) (mc s6 (dm 61) 6)) (N (mc s6 (dm 524343) 5) (mc s6 (dm 2621493) 4)) (N (mc s6 (dm 1114174) 5) (mc s6 (dm 39) 4)) (N (mc s6 (dm 53) 5) E))
theorem e97 : ∀ ci < 31,t8 c2 s6 c8 (g6 ⟨0,0,[]⟩ 5 e38 ci) :=
 d8 [g88,t13,t76,e18,r23,t11] [0x4080,0x50c1,0x40000b1a,0x400008d1,0x40000941,0x40000728,0x15080000b18,0x15880008b18,0x18000050c1,0x80008b18,0xa8000050c2,0x50c0160400,0x80028688,0x150800008d0,0x170800008d0,0x80010940,0x800008d0,0x1000004080,0x80018a08,0x100002728,0xa000004080,0x100004a0a,0x40000688,0x40000a0a,0x19140000b1a,0x1a140080941,0x3000004040,0x3000004080,0x100004688,0x1000005080,0x60c0040810] rfl (by decide +kernel)
def f44 : g5 g8:=(S (Q (N (y 0 0xe2d45f00e1545b001154570009545301a2d35f01a2935b017a93570122935300e2534f00e2934b00129347000a93430201925f0200925b01f1925701d9925301a2524f01a2124b017a52470122524300e0d23f00e2123b0010d2370008d23301a1915f01a0515b01785157012051530201514f0200514b01f0514701d8514301a0d13f01a1d13b0178d1370120d13300e0912f00e1d12b001091270008912300e1905f00e1105b001110570009105301a1504f01a1104b01791047012110430200d03f08003b07c03707603301a0902f06802b05e02704802300e0501f03801b004017002013) (k 59 0x102 0xa9116502a13502111065084035082025)) (V 127301 1) (K 37172 0x30613 0x151a71550060915401c14414927135018134) (V 192573 24)) (Q (K 8265 0x20301 0x16a371451609f05515937045) (V 147517 19) (K 8549 0xf0e0201 0xa0536518a2f3451822f2491822f2451792f16500a19145008051301713706917137065) (V 213069 21)) (Q (U 12376) (K 35 0x6050402 0x19b3f46715237367192bf347004892350121350160906d0158906c015090650148906405c05c05a05405804d05604c05404505204405003d04e03c04c03504a034) (K 74565 0xa10 0x1a0a7134) (K 43 0x30402 0x19b3f46b19b3f467019993671a8b734f192bf3470088923500b9116507406d07206507004d06e04506c03d06a035)) (Q (U 45364) (V 147533 21) (K 27 0x102 0xc9116504614504406c04206503e06403c04503a025) (W 241716 0xd01)) (Q (N (k 23 0x30201 0xd055671bb3f4570363670343470088526d0048526100a852591babf2570090525500b8524900b0524500c852391b2bf23700c052350321690eabf16703016502e15902c15502a1490eab714702414502213d012131002850690eabf06700185065004050591babf057003850550100490eab704700e04500a0391b2bf037006035) (w 262197 0x201)) (W 114796 0xd01) (K 8517 0xc0b0a01 0x1bab73550283451c92f1550261451c09f055) (K 193351 0xa10 0x1d097034)) (Q (V 36924 19) (K 147525 0x150502 0x1e22f3451e02f2451e1b71651e1af1451e1b70651d9a7045) (K 9031 0xa10 0x2180325c02624416a3723c1a02f1542100314820a37134200af0541f8af048190b703c1f8af0381f09f0341e9af030) (V 213101 28)) (Q (V 20516 24) (K 147509 0x120602 0x1d9a71651d9a71451d9a70651d9a7045) (K 8533 0x302 0x2323736d228af3611bab73591bab73551bab7155170b70652209f055) (V 213053 19)) (Q (U 53556) (K 147548 0x6181702 0x1a7457001a7357001a7347) (W 114757 0x102) (K 55 0x201 0xd9556719b3f4671bb3f35700d89347011a9259242bf257009292550118d24919ab72470090d2450119116919abf167009111650461390eab713702413519abf06b01f910692492f06700391065242bf05b01fa905923937057003a905519ab704b01f8d0491f9370470038d0450eab703b07e0390eab703700e035)) (Q (N (w 19 0x201) (w 262181 0x201)) (W 114789 0x201) (K 8509 0x30602 0x1522f36d2522f34521013145151af0651f92f04500c02c) (V 192589 25)) (Q (K 8497 0x4030d06 0x2522f345020134151af06501e06401a0541e1af04501604401403c) (K 147524 0x51502 0x7892350161351e1b70571e1af037) (W 8553 0x201) (K 213093 0x1c0402 0x27037345269b715526097055259a7045)) (Q (K 8249 0x10a09 0x1822f2652822f065278a704500c024) (K 147508 0x61202 0x289a7057289a7037) (W 8521 0x201) (K 213045 0x120302 0x292372652922f145259a706527897045)) (Q (K 36948 0x3040d06 0x2992734501c134) (K 147540 0x6050402 0x2a1b745715237357192b73470068923501a135) (W 114725 0x201) (W 241724 0xd01)) (Q (K 8245 0x8070102 0x1822f26520a371452b91f0692b0970651822f05a0080581f11f0492a89f045) (K 115013 0x102 0x40264) (K 74053 0xa10 0x1a027144) (K 193355 0xa14 0x2c03725418097034)) (Q (K 36932 0x1f1303 0x181341e1a7036) (W 147532 0x1301) (K 9063 0xa11 0xa1924400a091542d0970582c8970481909703c1b8970381b89703419097030) (K 51 0x201 0x1e9106c01e1106401ea905c01e2905401e8d04c01e0d04407a03c078034)) (Q (K 8261 0xc0b0201 0x2a81f1551609f0552a91f0491f09f045) (W 147516 0x1301) (K 8537 0x40302 0x1bab73552e0131652d92f0651bab7055) (K 213061 0x1b0102 0x1903734519ab72652e8970652a91f0491d097045)) (Q (K 36964 0x1c040d06 0x609134) (J 39 1 0x19b3f46f19b3f46b19b3f46719b3f463198bf36f0198936b01919367198bf3631a8b734f06634b0643471a8b734300b2124500b111650188906d0039906506204d0038d04506003d006035) (K 114788 0x121002 0x40145259a7027) (K 254009 0xa1e1012 0x2f1a71451f09f045)))
abbrev s68:=cp (cp (e89) t84) r37
theorem r60 : d4 c2 c8 s68.word:=n4 s68 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s65:=cp (z23) f71
theorem r59 : d4 c2 c8 s65.word:=n4 s65 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s64:=cp (cp (t87) r40) f69
theorem r58 : d4 c2 c8 s64.word:=n4 s64 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s63:=cp (t85) g23
theorem r57 : d4 c2 c8 s63.word:=n4 s63 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s62:=cp (cp (cp (z23) e23) z57) t85
theorem r56 : d4 c2 c8 s62.word:=n4 s62 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s61:=cp (cp (cp (cp (e89) z23) t87) z57) t86
theorem r55 : d4 c2 c8 s61.word:=n4 s61 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s60:=cp (cp (cp (cp (t86) e89) r40) r38) r37
theorem r54 : d4 c2 c8 s60.word:=n4 s60 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s59:=cp (cp (cp (z57) t85) z23) e23
theorem r53 : d4 c2 c8 s59.word:=n4 s59 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev s58:=cp (z57) e23
theorem r52 : d4 c2 c8 s58.word:=n4 s58 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t32:=cp (cp (t87) r39) t84
theorem s67 : d4 c2 c8 t32.word:=n4 t32 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t31:=cp (cp (t86) r39) r38
theorem s66 : d4 c2 c8 t31.word:=n4 t31 (by unfold z4; decide +kernel) (by decide +kernel)
def d63 : List (z0 -> z0):=[s68.word,s65.word,s64.word,s63.word,s62.word,s61.word,s60.word,s59.word,s58.word,t32.word,t31.word]
abbrev e37:=f9 d63
theorem s57 : ∀ i,d4 c2 c8 (e37 i):=by
 apply t7
 intro f hf
 simp only [d63,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact r60
 · exact r59
 · exact r58
 · exact r57
 · exact r56
 · exact r55
 · exact r54
 · exact r53
 · exact r52
 · exact s67
 · exact s66
def e98 : Nat -> Bool:=t2 z9 c2 c8 (Nat.sub (Nat.shiftLeft 1 d64.length) 1) e37 67 9 s56 f44 7 e38 5
def f76 : Nat -> Nat -> Bool:=t9 z9 c2 c8 (Nat.sub (Nat.shiftLeft 1 d64.length) 1) e37 67 9 s56 f44 7 e38 5
theorem f41 (s n : Nat) (h : f76 s n = true) : ac e98 s n:=w6 h
theorem q6 : ac e98 0 32:=f41 0 32 (by decide +kernel)
theorem q7 : ac e98 32 32:=f41 32 32 (by decide +kernel)
theorem q8 : ac e98 64 3:=f41 64 3 (by decide +kernel)
theorem f45 : ac e98 0 67:=(tm 0 32 35 q6 (tm 32 32 3 q7 q8))
theorem f42 : s0 c2 s6 c8 10 :=
 k8 (pairs:=d64) (sym:=e37) (ncuts:=31) (c40:=s56) (dag:=f44) (p10:=7) (f99:=5) (count:=67) (by decide +kernel) (by decide +kernel) s57 f43 e97 f45 (by decide +kernel)
def f87 : t3:=⟨c2,s6,c8,10,f42⟩
def z38 : z0:=0xffffffff00000000ffffffff
def z61 : z0:=0xfffffffe00000000fefeeea0
def r6 : List z0:=mkR z38 [v0,v1,v2,v3,v4,v6]
theorem f29 : ∀ a ∈ r6,d6 z38 z61 r6 a :=
 g4 (ps:=[1029,2058,261,265,273,321]) (by decide +kernel)
def d58 : List (r8 × r8):=t6 128 0x521052025140511051014c404c084c044a404a084a024940490849014640460446024540450445014340430243011c101c081c041a101a081a021910190819011610160416021510150415011310130213010e080e040e020d080d040d010b080b020b01070407020701500048004400420041001400120011000a000900050050184818480c440c44064206420341031418140c1406121812061203111811030a180a0c0a060a030918090c0903050c0506050358184c0c460643031c181c0c1a181918160613030e0c0e060d0c0b030706070350405010484048084440440442404202414041011410140412101202111011010a080a020908090105040501
def s39 : List g3:=z96 r6 [(0x381c7e071f8ff84b01030fc453c030cf,0x8041201048248000305124411401045),(0xc0e38e38e3f1f894061cf00cbdc0c330,0x40208408211090000f2d32cc35c04110),(0x703f1c0fc7e392118e001db2ec30c03,0x1012040482420003c6865992e810402),(0x7fc01ff007fc2066000fe33cf0c003c,0x248009200490000f0d2cd33ca040028),(0xf80001ffff80043880ff0023f0300fc0,0x9000012492000000c0928822c0100a80),(0xfffffe00000007c0ff00003c003ff000,0x249248000000000000000000002aa000)]
def e29 : g5 e6:=(S (N (mc r6 (dm 85) 7) (mc r6 (dm 69) 4)) (N (mc r6 (dm 30) 4) (mc r6 (dm 71) 5)) (N (mc r6 (dm 92) 5) (mc r6 (dm 1114199) 7)) (N (mc r6 (dm 77) 5) E) (N (mc r6 (dm 94) 7) (mc r6 (dm 23) 5)) (N (mc r6 (dm 84) 4) E) (N (mc r6 (dm 82) 4) (mc r6 (dm 83) 5)) (N (mc r6 (dm 93) 8) E) (N (mc r6 (dm 79) 7) (mc r6 (dm 15) 4)) (N (mc r6 (dm 21) 4) (mc r6 (dm 78) 5)) (N (mc r6 (dm 73) 4) (mc r6 (dm 90) 5)) (N (mc r6 (dm 29) 5) E) (N (mc r6 (dm 74) 4) (mc r6 (dm 1114207) 8)) (N (mc r6 (dm 89) 5) E) (N (mc r6 (dm 31) 6) (mc r6 (dm 87) 8)) (N (mc r6 (dm 75) 5) E))
theorem e93 : ∀ ci < 26,t8 z38 r6 z61 (g6 ⟨0,0,[]⟩ 5 e29 ci) :=
 d8 [d90,t11,g88,t76,r23,t13,e18,t12,r24] [0x184080,0x40180688,0x401808d1,0x800060c1,0xc00308d0,0x800060c0,0x80006101,0x100004688,0x1400008d1,0x80004080,0x80006102,0x180118c00,0x1800d0c00,0xc00008d0,0x1c0c008d0,0x180040c18,0x80006080,0x140000688,0xc0020440,0xda00d18200,0x9800184040,0x180118c08,0x180040c20,0x1c0c20440,0xc0030440,0xc0030688] rfl (by decide +kernel)
def f30 : g5 g8:=(S (Q (N (k 0 0x30201 0x258545f02205457000853450ae25f0aa25b0a625709e25301d0524b01a0524709605f08805707c04707402f068027002016) (v 258136 25)) (K 127061 0x90104 0x422540e11f04a) (N (k 57957 0xe02 0x300af1642f827144012134) (w 323636 0x1304)) (K 4933 0xb1104 0x5635503625f0282570158515504413401412500d8505f00a05057005050360b2b7027)) (Q (N (j 29029 1 0x309af364012134) (k 279113 0xa04 0x4e344)) (K 147797 0x9051804 0x52154311a7135) (N (y 86629 0x31027244300af1642f827144) (k 356405 0xa04 0x5e144)) (W 225588 0x80104)) (Q (N (k 8805 0xc05 0xa144) (k 87 0x903080401 0x188556509426931abf26709226509024931ab724708e24508416506e14504813408c06931abf06707e06508a04931ab704706a045)) (K 4437 0x5090401 0x5645501a25700c2370541593223715705015504e1393222f13704c13504a059322370570400553222f037) (N (k 58725 0xe02 0x261543002f1443082f134330971243281702c131af020) (k 340025 0x104 0x5a14431a2f13501897016)) (K 39 0x104 0x7226506e16506c06d06a065)) (Q (N (k 29285 0x50d 0x31027144012134) (w 307269 0xa04)) (K 4695 0x5080104 0x3222f24604c24403c1480081353422f04a05a0480b11f0393389f035) (K 4397 0x50110 0x250b725f02225703c15503a055) (V 237677 7)) (Q (N (k 4135 0xc0b04 0xc3650082650061651993706d3512f0693489706519937061) (k 254309 0x90104 0x118536431a37136086134)) (K 127300 0x1051904 0x3424f02624704214500d0504f00985047) (N (k 58213 0xe0b02 0x3281f2680261642f8a71443591f12c) (v 323652 19)) (K 5215 0x50a04 0x54244361af2350660443612f035)) (Q (N (k 29268 0x5011104 0x16355309af2553311f15936897155) (k 279145 0xa04 0x54344)) (W 147801 0x50413) (J 102756 1 0x37097124) (K 47 0x706 0x7a26503813407806d076065)) (Q (N (k 9061 0x5160c 0xa144380a712c3109f120378a7020) (k 278633 0x90104 0x4a244)) (K 147765 0x9051804 0xa135) (N (k 86068 0x905160a 0x3901f4553112725538897055) (w 348197 0xa04)) (V 213101 7)) (Q (N (k 4183 0xf040e0b 0x2856502436502234d360af2690202650101650061453a11f069398970650eab705a01e0583391f0490b09f045) (w 307781 0xa04)) (K 4703 0x50a04 0x4e24405e0440e937035) (W 115029 0x9051810) (K 71 0x104 0x210526500f8525408416503e13408206d07e065)) (Q (N (k 22 0x5030104 0x6445f06245706034505c25f05825704815503e14503812d02a05f01c05700e047004027) (v 254061 7)) (J 131668 3 0x3a91f14a) (N (k 58189 0xf17 0x3c01f2583b80b12c3b11f02c) (v 323644 2)) (K 5207 0x5080104 0x3223724605024403023902023501585164046144018135322370460400440f11f0393c897035)) (Q (N (u 33076) (k 279141 0x912080104 0x5034401405164086134)) (U 164180) (J 86885 1 0x341642f8a71443d09f12438897024) (K 213605 0x80104 0x31a2f1360701343d9af03a)) (Q (N (v 16708 4) (w 278601 0x90104)) (W 147545 0xd180904) (N (k 4191 0x4050a 0x36565032365251b734d03026502e0651993704502c034) (k 603 0x80104 0xac025)) (K 213093 0x90104 0xa81702a)) (Q (N (k 29541 0x50d 0x16464310a71443e11f12c1991f1201991f020) (k 307301 0xa04 0x1985164)) (W 180296 0x104) (W 114773 0x51810) (K 238181 0x90104 0x3c344)) (Q (N (k 8549 0x315 0x198af120) (w 270644 0x80104)) (K 127317 0x51804 0x2f9a71392f9a7135) (N (y 74084 0x3e81702c131a7020) (k 599 0x80401 0x1605565058346027052693f2bf2670238526509c23931ab723708e23501e8516901c8516507a1390721353f2bf06b02a050693f2bf06701a8506531ab703b0a803931ab703706a035)) (W 204868 0xa04)) (Q (N (k 41813 0x50d 0x3f80313c) (k 95 0x3040a 0x19055650250526509c24509a065098045)) (K 148565 0xb04 0x161453912713505213439127125042124311af03e311af036409a702e4009f026) (J 87397 1 0x3909f2540341543002f1443a89f124) (K 237669 0x104 0x3a244)) (Q (N (k 4167 0xd0b04 0x1a3650182650142540101651991f06d3c91f069410970651991f061) (k 279109 0x9080104 0x4c344070134419af03a)) (W 147769 0x51304) (N (j 86117 1 0x3a81f1643d01f14438897044) (k 607 0x40a 0x170556505c3460240526509023502c050650b00350ac015)) (K 213349 0x90104 0x31a2f136070134)) (Q (N (k 57432 0xe0f05 0x3291f3553c11f34d3281705932817055) (k 595 0x80104 0x288506c02805064029050540a40440a203c0a0034)) (W 188484 0xa04) (K 4421 0x50104 0x3225f024257046155044144040055) (K 254053 0x9120104 0x10053640402444211f05a080058)))
abbrev s41:=cp (z57) e23
theorem r43 : d4 z38 z61 s41.word:=n4 s41 (by unfold z4; decide +kernel) (by decide +kernel)
def d57 : List (z0 -> z0):=[s41.word]
abbrev e28:=f9 d57
theorem s40 : ∀ i,d4 z38 z61 (e28 i):=by
 apply t7
 intro f hf
 simp only [d57,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl
 · exact r43
def e94 : Nat -> Bool:=t2 z9 z38 z61 (Nat.sub (Nat.shiftLeft 1 d58.length) 1) e28 89 9 s39 f30 7 e29 5
def f73 : Nat -> Nat -> Bool:=t9 z9 z38 z61 (Nat.sub (Nat.shiftLeft 1 d58.length) 1) e28 89 9 s39 f30 7 e29 5
theorem f27 (s n : Nat) (h : f73 s n = true) : ac e94 s n:=w6 h
theorem q9 : ac e94 0 32:=f27 0 32 (by decide +kernel)
theorem q10 : ac e94 32 32:=f27 32 32 (by decide +kernel)
theorem q11 : ac e94 64 25:=f27 64 25 (by decide +kernel)
theorem f31 : ac e94 0 89:=(tm 0 32 57 q9 (tm 32 32 25 q10 q11))
theorem f28 : s0 z38 r6 z61 10 :=
 k8 (pairs:=d58) (sym:=e28) (ncuts:=26) (c40:=s39) (dag:=f30) (p10:=7) (f99:=5) (count:=89) (by decide +kernel) (by decide +kernel) s40 f29 e93 f31 (by decide +kernel)
def r22 : t3:=⟨z38,r6,z61,10,f28⟩
def z14 : z0:=0xffff0000ffff0000ffff0000ffff
def z33 : z0:=0xfffe0000fffe0000fffc0000eea0
def n9 : List z0:=mkR z14 [v0,v1,v2,v3,v5,v6]
theorem f14 : ∀ a ∈ n9,d6 z14 z33 n9 a :=
 g4 (ps:=[1029,2058,261,265,546,321]) (by decide +kernel)
def g87 : List (r8 × r8):=t6 128 0x4c044a404a084a024940490849014640460446024540450445014340430243012c202c082c042a202a082a022920290829012620260426022520250425012320230223010e080e040e020d080d040d010b080b020b0107040702070148004400420041002800240022000a00090005004860480c4460440c440642604206420341604121410328602821280c24602421240c240622602221220622030a0c0a060a030921090c09030521050c05060503686064606260616061214c0c460643032c0c292126062521232123030e0c0e060d0c0b0307060703484048084440440442404202414041012820280824202404222022020a080a020908090105040501
def t73 : List g3:=z96 n9 [(0xe3f038fc7fc4300e0007f195cf0300f,0x2090082412400016914d9095c501005),(0x71c71c71f8fc8c07003f80232f70c0f0,0x104204108848000b204d930325704050),(0x81f8e07e3f1d113803c00f46b3b30303,0x809020241210005a04cb2606a3a10102),(0xfe00ff803fe226c01c03f084c3cc0c3c,0x24004900248000500482240482840428),(0xffffc00038001ffc00f8fc000fc0,0x9249000000a4db3048f858000a80),(0xffff00000003c0ffe00000ff000ff000,0x49240000000000a4922000f0000aa000)]
def d87 : g5 e6:=(T (mc n9 (dm 42) 4) (mc n9 (dm 99) 4) (mc n9 (dm 1114191) 7) E (mc n9 (dm 69) 4) (mc n9 (dm 39) 4) (mc n9 (dm 107) 7) E)
theorem e82 : ∀ ci < 6,t8 z14 n9 z33 (g6 ⟨0,0,[]⟩ 3 d87 ci) :=
 d8 [g88,d90,t11,t13] [0x50c1,0x6080,0x9840183040,0x800c0d41,0xc0000d41,0xc0000a0a] rfl (by decide +kernel)
def r21 : g5 g8:=(T (N (k 0 0x4030201 0x20545501035700823500105157004037002017) (k 855 0x20106 0x28526400a154)) (K 565 0x50102 0xe45500a155006125242b70572422f027) (K 55 0x201 0x6244) (U 20820) (W 23 0x201) (K 16725 0x5010206 0xc154) (W 8772 0x50201) (K 17493 0x20106 0xc1344312f125429a7036))
abbrev t74:=cp (cp (e89) t84) f70
theorem r20 : d4 z14 z33 t74.word:=n4 t74 (by unfold z4; decide +kernel) (by decide +kernel)
def d13 : List (z0 -> z0):=[t74.word]
abbrev d42:=f9 d13
theorem s33 : ∀ i,d4 z14 z33 (d42 i):=by
 apply t7
 intro f hf
 simp only [d13,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl
 · exact r20
def t75 : Nat -> Bool:=t2 z9 z14 z33 (Nat.sub (Nat.shiftLeft 1 g87.length) 1) d42 9 8 t73 r21 4 d87 3
def f66 : Nat -> Nat -> Bool:=t9 z9 z14 z33 (Nat.sub (Nat.shiftLeft 1 g87.length) 1) d42 9 8 t73 r21 4 d87 3
theorem f86 (s n : Nat) (h : f66 s n = true) : ac t75 s n:=w6 h
theorem q12 : ac t75 0 9:=f86 0 9 (by decide +kernel)
theorem f15 : ac t75 0 9:=q12
theorem f13 : s0 z14 n9 z33 9 :=
 k8 (pairs:=g87) (sym:=d42) (ncuts:=6) (c40:=t73) (dag:=r21) (p10:=4) (f99:=3) (count:=9) (by decide +kernel) (by decide +kernel) s33 f14 e82 f15 (by decide +kernel)
def r29 : t3:=⟨z14,n9,z33,9,f13⟩
def g52 : z0:=0xff00ff00ff00ff00ff00ff00ff00ff
def d84 : z0:=0xff00fe00ff00fe00fe00fc00fe00a0
def d39 : List z0:=mkR g52 [v0,v1,v2,v4,v5,v6]
theorem r98 : ∀ a ∈ d39,d6 g52 d84 d39 a :=
 g4 (ps:=[1029,4114,261,273,546,321]) (by decide +kernel)
theorem r97 : s0 g52 d39 d84 9 :=
 m7 (dom:=0x330033003300330033003300330033) 1753216 t83 r98 (by decide +kernel) (by decide +kernel)
def f96 : t3:=⟨g52,d39,d84,9,r97⟩
def z31 : z0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def z48 : z0:=0xf0f0f0e0f0f0f0e0f0e0f0c0e0e0e00
def m6 : List z0:=mkR z31 [v0,v1,v3,v4,v5,v6]
theorem r95 : ∀ a ∈ m6,d6 z31 z48 m6 a :=
 g4 (ps:=[2057,2058,265,273,546,321]) (by decide +kernel)
def g85 : List (r8 × r8):=t6 128 0x5840581058085240521052025140511051014a404a084a024940490849014340430243013820381038083220321032023120311031012a202a082a022920290829012320230223011a101a081a021910190819011310130213010b080b020b01500048004200410028002200120011000a00090050605030501848604818426042034160412141032860283028212818226022302221220312301218120311301121111811030a180a0309210918090370607030686062606160612158184303383038183230313031212921232123031a18191813030b0350405010484048084240420241404101282028082220220212101202111011010a080a0209080901
def t69 : List g3:=z96 m6 [(0x38fc0e3f1ff11407001e70d1f703033,0x82402090490000b232ad050f301011),(0x1c71c71c7e3f268180fe181123b0c3cc,0x4108104221200009012290101304144),(0xe07e381f8fc748c60f001f22c4d30c0f,0x202408090484000a0104520240c1040a),(0xff803fe00ff88338000fe0c2f8ec00f0,0x490012400920001a054d5242f0c400a0),(0x3ffff0000c000ff000fcff000f00,0x2492400000356ee984fcbe000a00),(0xffffc0000000f03ff00000ff000ff000,0x9249000000000025488000b8000aa000)]
def d83 : g5 e6:=(T (mc m6 (dm 42) 4) (mc m6 (dm 91) 6) (mc m6 (dm 2621555) 7) (mc m6 (dm 81) 4) (mc m6 (dm 8273) 4) (mc m6 (dm 43) 5) (mc m6 (dm 2883705) 7) E)
theorem e80 : ∀ ci < 7,t8 z31 m6 z48 (g6 ⟨0,0,[]⟩ 3 d83 ci) :=
 d8 [g88,d90,f19,t76] [0x50c1,0x20006100,0x3040184040,0x130401840c0,0x80184608,0xc0018a08,0x6100] rfl (by decide +kernel)
def r18 : g5 g8:=(N (N (k 0 0x504030201 0x4459002455) (w 1113 0x607)) (W 1109 0x602))
def d11 : List (z0 -> z0):=[]
abbrev d38:=f9 d11
theorem s31 : ∀ i,d4 z31 z48 (d38 i):=by
 apply t7
 intro f hf
 simp only [d11,List.mem_cons,List.not_mem_nil,or_false] at hf
def t70 : Nat -> Bool:=t2 z9 z31 z48 (Nat.sub (Nat.shiftLeft 1 g85.length) 1) d38 3 8 t69 r18 2 d83 3
def f64 : Nat -> Nat -> Bool:=t9 z9 z31 z48 (Nat.sub (Nat.shiftLeft 1 g85.length) 1) d38 3 8 t69 r18 2 d83 3
theorem f84 (s n : Nat) (h : f64 s n = true) : ac t70 s n:=w6 h
theorem q13 : ac t70 0 3:=f84 0 3 (by decide +kernel)
theorem r96 : ac t70 0 3:=q13
theorem r94 : s0 z31 m6 z48 9 :=
 k8 (pairs:=g85) (sym:=d38) (ncuts:=7) (c40:=t69) (dag:=r18) (p10:=2) (f99:=3) (count:=3) (by decide +kernel) (by decide +kernel) s31 r95 e80 r96 (by decide +kernel)
def r27 : t3:=⟨z31,m6,z48,9,r94⟩
def z29 : z0:=0xffff000000000000ffff000000000000ffff000000000000ffff
def z47 : z0:=0xffff000000000000fffe000000000000fffe000000000000eea0
def z20 : List z0:=mkR z29 [v0,v1,v2,v3,v6,v7]
theorem r84 : ∀ a ∈ z20,d6 z29 z47 z20 a :=
 g4 (ps:=[1029,2058,261,265,321,385]) (by decide +kernel)
def g81 : List (r8 × r8):=t6 128 0xc880c840c808c480c440c404c280c240c202c180c140c1018c808c088c048a808a088a028980890889018680860486028580850485018380830283014c404c084c044a404a084a024940490849014640460446024540450445014340430243010e080e040e020d080d040d010b080b020b01070407020701c000880084008200810048004400420041000a0009000500880c840c8406820682038103480c440c44064206420341030a0c0a060a03090c0903050c050605038c0c860683034c0c460643030e0c0e060d0c0b0307060703c080c04088808808848084048280820281808101484048084440440442404202414041010a080a020908090105040501
def t55 : List g3:=z96 z20 [(0x7038fc0e3f1ff08b0411f24f00c0cf,0x10082402090490000c329245004045),(0x381c71c71c7e3f114186e06f7030330,0x80410810422120003cf6b6d7010110),(0x1c0e07e381f8fc722161807dbb0c0c03,0x40202408090484000f3cd6dba040402),(0xe00ff803fe00ff8446820f893c30303c,0x200490012400920000c3094928101028),(0xfff00003ffff00087803f001c0c03fc0,0x49200002492400000000000000402a80),(0xfffffffc0000000f80fc000e00ffc000,0x92492490000000000000000000aa8000)]
def d77 : g5 e6:=(Q (mc z20 (dm 197) 7) (mc z20 (dm 79) 7) (mc z20 (dm 202) 7) (mc z20 (dm 143) 7))
theorem e72 : ∀ ci < 4,t8 z29 z20 z47 (g6 ⟨0,0,[]⟩ 2 d77 ci) :=
 d8 [d90,t11] [0x1c6080,0x1c60c1,0x40180688,0x401c0688] rfl (by decide +kernel)
def s90 : g5 g8:=(N (k 0 0x4030201 0x2457) (w 1111 0x4030201))
def g98 : List (z0 -> z0):=[]
abbrev d34:=f9 g98
theorem s26 : ∀ i,d4 z29 z47 (d34 i):=by
 apply t7
 intro f hf
 simp only [g98,List.mem_cons,List.not_mem_nil,or_false] at hf
def t56 : Nat -> Bool:=t2 z9 z29 z47 (Nat.sub (Nat.shiftLeft 1 g81.length) 1) d34 2 9 t55 s90 1 d77 2
def f57 : Nat -> Nat -> Bool:=t9 z9 z29 z47 (Nat.sub (Nat.shiftLeft 1 g81.length) 1) d34 2 9 t55 s90 1 d77 2
theorem f82 (s n : Nat) (h : f57 s n = true) : ac t56 s n:=w6 h
theorem q14 : ac t56 0 2:=f82 0 2 (by decide +kernel)
theorem r85 : ac t56 0 2:=q14
theorem r83 : s0 z29 z20 z47 10 :=
 k8 (pairs:=g81) (sym:=d34) (ncuts:=4) (c40:=t55) (dag:=s90) (p10:=1) (f99:=2) (count:=2) (by decide +kernel) (by decide +kernel) s26 r84 e72 r85 (by decide +kernel)
def r26 : t3:=⟨z29,z20,z47,10,r83⟩
def g50 : z0:=0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff
def d75 : z0:=0xff00ff0000000000ff00fe0000000000ff00fe0000000000fe00a0
def d32 : List z0:=mkR g50 [v0,v1,v2,v4,v6,v7]
theorem r80 : ∀ a ∈ d32,d6 g50 d75 d32 a :=
 g4 (ps:=[1029,4114,261,273,321,385]) (by decide +kernel)
theorem r79 : s0 g50 d32 d75 11 :=
 m7 (dom:=0x330033000000000033003300000000003300330000000000330033) 16269440 e70 r80 (by decide +kernel) (by decide +kernel)
def f93 : t3:=⟨g50,d32,d75,11,r79⟩
def g48 : z0:=0x555500005555000055550000555500005555000055550000555500005555
def d71 : z0:=0x555500005555000055550000555400005554000055540000555400004400
def d30 : List z0:=mkR g48 [v1,v2,v3,v5,v6,v7]
theorem r77 : ∀ a ∈ d30,d6 g48 d71 d30 a :=
 g4 (ps:=[2058,8228,522,546,578,642]) (by decide +kernel)
theorem r76 : s0 g48 d30 d71 9 :=
 m7 (dom:=0x50500000505000005050000050500000505000005050000050500000505) 16418312 t82 r77 (by decide +kernel) (by decide +kernel)
def f92 : t3:=⟨g48,d30,d71,9,r76⟩
def z11 : z0:=0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
def z27 : z0:=0xf000f000f000f000f000f000f000e000f000e000f000e000e000c000e0000
def c3 : List z0:=mkR z11 [v0,v1,v4,v5,v6,v7]
theorem r71 : ∀ a ∈ c3,d6 z11 z27 c3 a :=
 g4 (ps:=[4113,4114,273,546,321,385]) (by decide +kernel)
def g77 : List (r8 × r8):=t6 128 0xd010c280c240c202c180c140c101b080b020b010a280a220a202a180a120a101928092109202918091109101838083028301704070207010624062206202614061206101524052105202514051105101434043024301322032103202312031103101232023022301131013021301c000a000900082008100500042004100220012001100c060a060a030a02190308203812181035060503042604203416041214103226022302221220312301203113011211103e060b030a1218303706070306260616061214303323031303121232123031303c080c040a080a020908090108280820281808101504050104240420241404101222022021210120211101101
def t37 : List g3:=z96 c3 [(0xe071f81c7e3fe1240c381cc77c030c3,0x20104804120920005c59acc33c01041),(0x7038e38e38fc7e25810c7e0499c0c33c,0x100821020844240001448a4410c04114),(0x81c0fc703f1f8e48c23007d30e430c0f,0x80404810120908000a1025110c01040a),(0x1ff007fc01ff0811c00783bef8c0030,0x920024801240003ebb75bbef040020),(0xfe00007fffe0010e203f8023f0300fc0,0x2400004924800000302a4022c0100a80),(0xffffff80000001f03fc0003c003ff000,0x492492000000000000000000002aa000)]
def d69 : g5 e6:=(S (mc c3 (dm 209) 7) (mc c3 (dm 195) 5) (mc c3 (dm 227) 7) (mc c3 (dm 51) 4) (mc c3 (dm 115) 7) (mc c3 (dm 163) 5) (mc c3 (dm 162) 4) E (mc c3 (dm 242) 8) (mc c3 (dm 99) 4) (mc c3 (dm 8273) 4) E (mc c3 (dm 179) 7) (mc c3 (dm 193) 4) (mc c3 (dm 2621667) 7) E)
theorem e45 : ∀ ci < 13,t8 z11 c3 z27 (g6 ⟨0,0,[]⟩ 4 d69 ci) :=
 d8 [d90,t12,r28,t11,g88,e18,t13,t76] [0x1c6100,0x40e08d60,0x801ac008,0xc01c0941,0xc01c0d41,0x120006100,0x100007141,0x30001c6040,0x140040e30,0x180000d41,0x1c0038a08,0x100007180,0x180000941] rfl (by decide +kernel)
def s74 : g5 g8:=(S (N (k 0 0x504030201 0x7854570008534501e257010247002236) (w 61545 0xa0107)) (K 583 0x4030107 0x585265016165012065004054) (W 12885 0x90706) (K 45364 0x30107 0x1a254) (W 4165 0xb06) (W 36936 0xb01) (W 20821 0xa0706) (V 45668 5) (N (k 566 0x90208010706 0xe45700a155006049004045) (k 62053 0xa0d030107 0xc36400305164018134)) (K 32869 0xa0d0107 0xf91f04a014048) (K 4437 0xa0b0206 0x825900c15543a37057) (V 49748 5) (K 4169 0x70c 0x8255) (K 33125 0xa030107 0x1c264018134) (K 5207 0x706 0xc244) (K 599 0xa0502030701 0x38556502226501616500a1540200694433f067012065))
abbrev t38:=e88
theorem s73 : d4 z11 z27 t38.word:=n4 t38 (by unfold z4; decide +kernel) (by decide +kernel)
def g95 : List (z0 -> z0):=[t38.word]
abbrev d28:=f9 g95
theorem t92 : ∀ i,d4 z11 z27 (d28 i):=by
 apply t7
 intro f hf
 simp only [g95,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl
 · exact s73
def t39 : Nat -> Bool:=t2 z9 z11 z27 (Nat.sub (Nat.shiftLeft 1 g77.length) 1) d28 18 9 t37 s74 5 d69 4
def f51 : Nat -> Nat -> Bool:=t9 z9 z11 z27 (Nat.sub (Nat.shiftLeft 1 g77.length) 1) d28 18 9 t37 s74 5 d69 4
theorem f78 (s n : Nat) (h : f51 s n = true) : ac t39 s n:=w6 h
theorem q15 : ac t39 0 18:=f78 0 18 (by decide +kernel)
theorem r72 : ac t39 0 18:=q15
theorem r70 : s0 z11 c3 z27 10 :=
 k8 (pairs:=g77) (sym:=d28) (ncuts:=13) (c40:=t37) (dag:=s74) (p10:=5) (f99:=4) (count:=18) (by decide +kernel) (by decide +kernel) t92 r71 e45 r72 (by decide +kernel)
def f24 : t3:=⟨z11,c3,z27,10,r70⟩
def g47 : z0:=0x33003300330033003300330033003300330033003300330033003300330033
def d68 : z0:=0x33003300330033003300330033003200330032003300320032003000320020
def d27 : List z0:=mkR g47 [v0,v2,v4,v5,v6,v7]
theorem r69 : ∀ a ∈ d27,d6 g47 d68 d27 a :=
 g4 (ps:=[1029,261,273,1060,321,385]) (by decide +kernel)
theorem t81 : s0 g47 d27 d68 11 :=
 m7 (dom:=0x330033000000000033003300000000003300330000000000330033) 16269440 e70 r69 (by decide +kernel) (by decide +kernel)
def f90 : t3:=⟨g47,d27,d68,11,t81⟩
def z13 : z0:=0xffffffffffffffffffffffffffffffff
def z30 : z0:=0xfffffffefffffffefffefffcfefeeea0
def e8 : List z0:=mkR z13 [v0,v1,v2,v3,v4,v5,v6]
theorem r92 : ∀ a ∈ e8,d6 z13 z30 e8 a :=
 g4 (ps:=[1029,2058,261,265,273,546,321]) (by decide +kernel)
def g84 : List (r8 × r8):=t6 128 0x420041002800240022001400120011000a000900050050605030501848604818480c4460440c44064260420642034160412141032860283028212818280c246024302421240c24062260223022212206220314301418140c1406123012181206120311301121111811030a180a0c0a060a0309210918090c09030521050c05060503706070306860646062606160612158184c0c460643033830381834303230313031212c0c292126062521232123031c181c0c1a181918160613030e0c0e060d0c0b030706070350405010484048084440440442404202414041012820280824202404222022021410140412101202111011010a080a020908090105040501
def t67 : List g3:=z96 e8 [(0x416001c00000787f8310d714f00c00cf,0x2c84280a8cc8110570450040045),(0x8a800e000f87878004310b2f70303330,0x1640118989898030090d70101110),(0x14207001f078000788622ccbb0c0cc03,0xb402311903130060284ba0404402),(0x20c3803e000007f810cc30f3c303003c,0x5a0062032163200c420f281010028),(0x71c0000007ff800608fc0fc0c000fc0,0xd001484665420208f80b004000a80),(0x3800003fff8000007f0fff000003f000,0x1a49b9ce4460447f0bd6000002a000),(0xc01fffc0000000007ff000000ffc0000,0x124921080000005e0000000aa80000)]
def d82 : g5 e6:=(S (N (mc e8 (dm 85) 7) (mc e8 (dm 84) 4)) (N (mc e8 (dm 2883706) 7) (mc e8 (dm 2293887) 10)) (N (mc e8 (dm 126) 9) (mc e8 (dm 1114223) 8)) (N (mc e8 (dm 2883705) 7) (mc e8 (dm 121) 7)) (N (mc e8 (dm 111) 9) (mc e8 (dm 524415) 10)) (N (mc e8 (dm 1704062) 8) (mc e8 (dm 101) 5)) (N (mc e8 (dm 122) 7) (mc e8 (dm 82) 4)) (N (mc e8 (dm 1114238) 7) (mc e8 (dm 1114158) 4)) (N (mc e8 (dm 63) 10) (mc e8 (dm 109) 6)) (N (mc e8 (dm 114) 5) (mc e8 (dm 2621547) 7)) (N (mc e8 (dm 95) 10) (mc e8 (dm 107) 7)) (N (mc e8 (dm 105) 5) (mc e8 (dm 1114222) 5)) (N (mc e8 (dm 123) 9) (mc e8 (dm 110) 6)) (N (mc e8 (dm 42) 4) (mc e8 (dm 1704063) 10)) (N (mc e8 (dm 124) 6) (mc e8 (dm 117) 8)) (N (mc e8 (dm 120) 4) (mc e8 (dm 73) 4)))
theorem e78 : ∀ ci < 32,t8 z13 e8 z30 (g6 ⟨0,0,[]⟩ 5 d82 ci) :=
 d8 [d90,f87,r29,r27,r22,t11,r23,t76,t12,g88,t13,r30,f25,f24,r28,e18] [0x184080,0x4002c688,0x801a8688,0xc01ac608,0x80050d63,0x100184688,0x140040d63,0x180006b1a,0x130001840c1,0x1c0008d60,0x1e200408d60,0x2400050c1,0x130001840c0,0x1c0018d40,0x19940040d63,0x280000d63,0x240006102,0x2c00d0d40,0x19100006b1a,0x2c01a8688,0x15a00608d40,0x1400c0d41,0x240006101,0x3001ac080,0x1a9000c6a0a,0x3000183040,0x1c0010d40,0x1e3405ac008,0x3801a801c,0x5bc01a8608,0x1a400050c1,0x2400060c0] rfl (by decide +kernel)
def r17 : g5 g8:=(S (Q (k 0 0x60504030201 0x8534700f85247019852370140514706612705804705003703e027002017) (k 127045 0x19180217 0xd0515500185055) (w 58181 0x1e0812010c) (w 192581 0x10c)) (N (N (w 9045 0x100f1d010c) (k 55 0xb050a03070201 0x138545700e0525505624505405905205700705055040045)) (K 86853 0x81d010c 0x2e134)) (N (N (w 8281 0x10010c) (k 140117 0x18170c 0xb8513400305034)) (W 74565 0x110c)) (N (N (w 41557 0x110c) (k 71 0x406050302010c 0x190545706434700a852550110524504414502a13501705059016850570070505505e04904204505c03905a03701c035)) (K 4693 0x15080e03020c01 0x1a2491b33f247010245034045)) (Q (k 4149 0x100f0e020701 0x1035500e25500a155008059182b7057006055) (k 127317 0x1a010c 0x4835500e24500b05155046134) (k 4185 0x3020c11 0x28345026045) (k 181063 0x51d010c 0x120525406223c03014402013400e044006034)) (N (N (k 4153 0x4020c11 0x1a355018255016055) (w 163929 0x3180217)) (W 102485 0x18200c)) (N (N (w 20788 0x10010c) (k 127573 0x306010c 0xa24504613400285055)) (K 86341 0x804010c 0x2e1441b2b713500c134)) (N (N (k 4181 0x812020c01 0x20345161a704b01e04944927047006045) (w 180281 0x10c)) (V 118844 14)) (Q (k 23 0x4080503070201 0x3a35703825503223502a15502405902205701c055014039012037004035) (k 127061 0x6010c 0x185055006045) (k 4183 0x14130e0211 0x1b33f4551b33f1551b33f0590e89f055) (w 192837 0x10c)) (N (N (k 4151 0x70e021011 0x1b33f4651b33f3651b33f2651b33f1653609f065) (w 163927 0x1914181b0217)) (K 4661 0x3080502010d 0x303550282591b33f257020255036155034055)) (N (N (k 8533 0x1d10010c 0xc134) (k 127557 0x3180217 0x4835500d8515500285055)) (K 4437 0x40308020c01 0x303450182491b33f24700e24502c145)) (N (N (w 41813 0xf010c) (w 180279 0x812010c)) (K 4951 0x816010c 0x2c2440361541b33f13500a13403405403c03c0e91f035006034)) (Q (w 8277 0x101e0e010c) (k 139572 0x6010c 0xc23500305045) (w 73797 0x110c) (k 295 0x30502010d 0x64357012852550158515503213501005055004035)) (N (N (w 41045 0x4011f) (k 164421 0x31c180217 0x80525500405055)) (K 102741 0xf0e010c 0x2e144)) (N (N (k 8789 0xf10010c 0xc134) (k 127831 0xe010c 0x10134006034)) (W 90436 0xf180d0c)) (N (N (w 57417 0x4011f) (k 180297 0x6010c 0x188515506214501805055060045)) (K 39 0x603020109 0xe8545704e35704c25504a245044155042055040045004035)))
abbrev t68:=cp (z57) e23
theorem r16 : d4 z13 z30 t68.word:=n4 t68 (by unfold z4; decide +kernel) (by decide +kernel)
def d10 : List (z0 -> z0):=[t68.word]
abbrev d37:=f9 d10
theorem s30 : ∀ i,d4 z13 z30 (d37 i):=by
 apply t7
 intro f hf
 simp only [d10,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl
 · exact r16
def e79 : Nat -> Bool:=t2 z9 z13 z30 (Nat.sub (Nat.shiftLeft 1 g84.length) 1) d37 52 11 t67 r17 6 d82 5
def f63 : Nat -> Nat -> Bool:=t9 z9 z13 z30 (Nat.sub (Nat.shiftLeft 1 g84.length) 1) d37 52 11 t67 r17 6 d82 5
theorem f23 (s n : Nat) (h : f63 s n = true) : ac e79 s n:=w6 h
theorem q16 : ac e79 0 32:=f23 0 32 (by decide +kernel)
theorem q17 : ac e79 32 20:=f23 32 20 (by decide +kernel)
theorem r93 : ac e79 0 52:=(tm 0 32 20 q16 q17)
theorem r91 : s0 z13 e8 z30 12 :=
 k8 (pairs:=g84) (sym:=d37) (ncuts:=32) (c40:=t67) (dag:=r17) (p10:=6) (f99:=5) (count:=52) (by decide +kernel) (by decide +kernel) s30 r92 e78 r93 (by decide +kernel)
def f95 : t3:=⟨z13,e8,z30,12,r91⟩
def f4 : z0:=0xffffffffffffffff0000000000000000ffffffffffffffff
def p8 : z0:=0xfffffffffffffffe0000000000000000fffefffcfefeeea0
def g2 : List z0:=mkR f4 [v0,v1,v2,v3,v4,v5,v7]
theorem r87 : ∀ a ∈ g2,d6 f4 p8 g2 a :=
 g4 (ps:=[1029,2058,261,265,273,546,385]) (by decide +kernel)
def g82 : List (r8 × r8):=t6 128 0xb020b01070407020701a000900088008400820081002800240022001400120011000a0009000500a030a021903090188818880c840c84068206820381218103283028212818280c24302421240c2406223022212206220314301418140c1406123012181206120311301121111811030a180a0c0a060a0309210918090c09030521050c05060503b030a12198188c0c860683033830381834303230313031212c0c292126062521232123031c181c0c1a181918160613030e0c0e060d0c0b0307060703a080a02090809010888088088480840482808202818081012820280824202404222022021410140412101202111011010a080a020908090105040501
def t57 : List g3:=z96 g2 [(0xf820b00300000f0ff4435c53c00c00cf,0x480004074450151994415c1140040045),(0xf845400c00f0f0f000c42cbdc0303330,0x9000001d0131313130c02435c0101110),(0x388a10300f0f0000f188b32ec0c0cc03,0x20000078132320626180a12e80404402),(0xc11060c0f00000ff0330c3cf0303003c,0x1e0320642c6431083ca01010028),(0x2038300000fff000a3f03f00c000fc0,0xb80a88cca840a3e02c004000a80),(0x41c0c00fff000000c3ffc003003f000,0xe02ccc88c088c2f58001002a000),(0x7e00fff000000000fc000003ffc0000,0x2aa80000)]
def d78 : g5 e6:=(S (T (mc g2 (dm 63) 10) (mc g2 (dm 23) 5) (mc g2 (dm 42) 4) E (mc g2 (dm 2293948) 7) (mc g2 (dm 31) 6) (mc g2 (dm 174) 8) E) (T (mc g2 (dm 170) 7) (mc g2 (dm 1703966) 4) (mc g2 (dm 29) 5) E (mc g2 (dm 154) 5) (mc g2 (dm 1703998) 5) (mc g2 (dm 59) 6) E) (T (mc g2 (dm 187) 10) (mc g2 (dm 185) 7) (mc g2 (dm 178) 5) E (mc g2 (dm 524447) 8) (mc g2 (dm 47) 6) (mc g2 (dm 1114263) 7) E) (T (mc g2 (dm 1114302) 8) (mc g2 (dm 1703999) 7) (mc g2 (dm 2293820) 4) E (mc g2 (dm 146) 4) (mc g2 (dm 1114135) 4) (mc g2 (dm 61) 6) E) (T (mc g2 (dm 175) 10) (mc g2 (dm 182) 6) (mc g2 (dm 62) 6) E (mc g2 (dm 60) 4) (mc g2 (dm 1114175) 7) (mc g2 (dm 143) 7) E) (T (mc g2 (dm 184) 5) (mc g2 (dm 1114158) 4) (mc g2 (dm 21) 4) E (mc g2 (dm 524455) 7) (mc g2 (dm 138) 4) (mc g2 (dm 158) 7) E) (T (mc g2 (dm 190) 10) (mc g2 (dm 524319) 5) (mc g2 (dm 1114174) 5) E (mc g2 (dm 179) 7) (mc g2 (dm 2621615) 8) (mc g2 (dm 1114271) 8) E) (T (mc g2 (dm 1114286) 7) (mc g2 (dm 2621501) 5) (mc g2 (dm 142) 5) E (mc g2 (dm 181) 8) E (mc g2 (dm 55) 6) E) (T (mc g2 (dm 159) 10) (mc g2 (dm 162) 4) (mc g2 (dm 186) 8) E (mc g2 (dm 524471) 8) (mc g2 (dm 524311) 4) (mc g2 (dm 30) 4) E) (T (mc g2 (dm 188) 7) (mc g2 (dm 1704126) 8) (mc g2 (dm 46) 5) E (mc g2 (dm 58) 5) (mc g2 (dm 2883774) 8) (mc g2 (dm 524343) 5) E) (T (mc g2 (dm 189) 10) (mc g2 (dm 524463) 8) (mc g2 (dm 180) 5) E (mc g2 (dm 2621629) 8) (mc g2 (dm 155) 6) (mc g2 (dm 137) 4) E) (T (mc g2 (dm 168) 4) (mc g2 (dm 524331) 4) (mc g2 (dm 524327) 4) E (mc g2 (dm 148) 4) (mc g2 (dm 1703982) 4) (mc g2 (dm 2621491) 4) E) (T (mc g2 (dm 183) 10) (mc g2 (dm 2621619) 7) (mc g2 (dm 177) 5) E (mc g2 (dm 156) 5) (mc g2 (dm 2293823) 7) (mc g2 (dm 1114295) 8) E) (T (mc g2 (dm 524475) 8) (mc g2 (dm 145) 4) (mc g2 (dm 524351) 7) E (mc g2 (dm 53) 5) (mc g2 (dm 1704124) 5) (mc g2 (dm 57) 4) E) (T (mc g2 (dm 149) 7) (mc g2 (dm 2621503) 7) (mc g2 (dm 157) 8) E (mc g2 (dm 153) 5) (mc g2 (dm 2621627) 8) (mc g2 (dm 524347) 5) E) (T (mc g2 (dm 164) 4) (mc g2 (dm 2621493) 4) (mc g2 (dm 172) 5) E (mc g2 (dm 524439) 7) E (mc g2 (dm 51) 4) E))
theorem e75 : ∀ ci < 94,t8 f4 g2 p8 (g6 ⟨0,0,[]⟩ 7 d78 ci) :=
 d8 [f87,r22,d90,t11,t76,t12,g88,r24,t13,e18,r23,f19] [0x2c688,0x401c4688,0x401c5053,0x401c4a0a,0x401c3941,0x401c2728,0x401c58d1,0x801c4080,0x801c50c1,0xc01c0b1a,0x100038b18,0x15140e00b18,0x15940e08b18,0x180007143,0x18801c50c1,0x180007142,0xa8801c50c2,0x51c0f60400,0x200000b1a,0x1000388d0,0x15140e008d0,0x17140e008d0,0xc01c0941,0x240118e00,0x240118e08,0x100008b18,0x10801c5080,0x100010940,0x180007101,0x180007102,0x140e10940,0x10801c4080,0x1800050c1,0x140e08b18,0x2800058d1,0x100038940,0x240160e08,0x240160e10,0x15900008b18,0x140e008d0,0x1000008d0,0x100028688,0x180004080,0x190c0000b1a,0xa9800050c2,0x1180005080,0x100038688,0x2400d0e28,0x140e28688,0x2000008d1,0xc01c0688,0x15940e08940,0x98801c4040,0x1800070c0,0xd9c0f18200,0x15100000b18,0x280003941,0x5240160400,0xc01c08d1,0x200000728,0x280002728,0x3180004040,0x280004a0a,0x200000941,0x100020440,0x180007141,0x2c01c5811,0x30801c4040,0xc01c0728,0x51c0ed0a00,0x151000008d0,0x1b0c00008d1,0xa180004081,0xe1c0f60408,0x19800050c1,0x180007100,0x1a0c0080941,0x11800050c0,0x171000008d0,0x3180004080,0x280004688,0x1180004080,0x198c0040728,0x1a8c00c0a0a,0x280005053,0x2c01c4608,0x17140e00688,0x71c0f18200,0xe240160408,0x17140e20688,0x1800070c1,0x6240160e10,0x9980004040,0xa180005081] rfl (by decide +kernel)
def r12 : g5 g8:=(S (S (Q (k 0 0x7060504030201 0x1b0995671b0a1467000a14571b08d36714f9d3570009d3471b0892671799925714f952470008d2371b09116714f911571799114714f8d137000891276c20670008505714f850475e603753e027002017) (k 1962103 0x32142923010908 0xd1915854733f565468bf489460b74851833f4691833f46541038540e36540a28540626545a2f189450af1853d61693cc1653c615807d19128171c7089171c70854040691b89f065402058) (k 1044565 0x27010809 0x1d01705a) (k 3141749 0x3a4208 0x4781704a)) (Q (k 520309 0x1a01091e 0x4801703a) (k 2441861 0x5021a290908 0xec913640ae34505a34449abf26609489264152bf25a1833f24e1833f2463b215402b91145016911444a213419ac706a492c70560949905448ac704e48ac7046) (k 1569108 0x251a1c45010908 0x4a91f02d4a097021) (k 3665989 0x60821 0x1058537514d0d1551ad1907514b8d055)) (Q (v 258372 1) (k 2355236 0xe1d 0x280374754b897375282b72754b09717506897075) (v 1306672 54) (k 3330389 0x44011d041a0809 0x5c053756143594d14735716e35519b052794c93f277095192754c14725768817510b891550cd8d14417d0d13505a8d13467812d19bc707768605768204608f0d04419b3f037)) (Q (v 782392 83) (k 2875480 0x25044921 0x180a7455) (k 1811557 0x8010910 0x91113544e23712509a1d1244d92f025) (k 3543129 0x10904070821 0x13da16771ae995771ae9146713d894570f9052753e42451739d0791e2050771e0850751431d0691e2850651430d05978a0551738d04978804778204518c0d016)) (Q (v 127024 12) (k 1962341 0x20110062a0809 0xe311465044113794eabf377018913751dc3691703654102771bbc726710b211754481650cd911440659113505a911343fc12d4ea3f0774460694ea3f0670929d0654420464ea37037) (k 1172309 0x92e0810 0x4f92714d4f12f135234134) (k 3227723 0x2607011c0908 0x4a82f5754a82f5655022f2652fa2445022f1795022f1755122f169508af1654a82715a501a712613c1245022f0795022f0755022f0695022f065501a7026)) (Q (w 639081 0x8092d) (k 2748533 0x1a0604020109 0x5605771570947755c4570d7a53550d785275155890791540907704e1907555605955005704e0d05554c0495460470240451508903a54202a) (v 1699888 37) (w 3797081 0x60952)) (Q (k 389509 0xd0b 0xc21640b0154) (k 2478148 0x20a21 0x61a74550d81f2550601f1752b09f07551897055) (j 1438052 9 0x5209713c52097130) (k 3445365 0x1c2a090810 0x34e354174344532bf256095112543f2b72460d39d16405d1d14419f9113452ac706609515064152b7046)) (N (N (k 897909 0x2a08090110 0x1bc134) (k 3010628 0x2738010908 0x5391f06a5c2068)) (K 1962042 0xa0821 0xeb473770eb3f3573c82553c61753c41553c2055)) (Q (k 50037 0x1c01080e 0x1e144) (k 2158662 0xd0c2821 0x470374794703747518ab7375472b7275103252551b2bf245472b7175548af155424059540af0554722f02a422028) (v 1110104 43) (k 3203461 0x61c011b1d 0x5523f05a)) (Q (k 581705 0x1091e 0x12c47512a375124275122075) (k 2678836 0x1112b 0x511a7255) (k 1634628 0x10908104c 0x2da3691a1b736725a36531a2691a1b72673002650b68d1691a1b71670968d1651a1af1370b9090690b00906709c090651a0af027) (k 3723621 0x261c0821 0x3c4344)) (Q (k 315781 0x10a0c 0x560171640a215408c14455897054) (k 2326917 0x191a18010908 0xce19354122912684862582833f24e1b9272494a62482833f2461b9272450039924442e1544a213449abf06609809064152bf05a1833f04e1833f046) (k 1368388 0x101e13 0x5713f455568a7155) (k 3444793 0x5102b 0x57a2f565579a7165579a70656a40546a2044514014)) (N (N (k 791637 0x1080b10 0x19e58519848518e385590af2855894718558097085) (v 2945082 62)) (W 1892692 0x2a290a330908)) (Q (k 188507 0x601 0x5a2372545983f234) (v 2289756 21) (k 1225813 0x1a1c26010908 0x23e3545a92f34d5a92f14d25a134) (k 3330119 0x1c23262d010908 0x4c2475754c247565238bf4755c0bf4691f8bf4654c2473754c2473656643544c0472754c0472654c1c71794c1c71755122f1695b8af16565e15807d911285b1c70794609f075190c7069209c7065662058)) (Q (k 582005 0x11121c0710090108 0x4c912651242595092f25700e25516a1441681341620695d13f0671500655c93f057) (k 2753911 0x1a0108091d 0x5682f36a4782f35a0da852540daa516456203c2611f03504c05034) (k 1765418 0x60221 0x5d9274655d91f1755d81f065) (k 3830117 0x4250821 0x5e0374855e0374655e2b73655e2b72855e2b72655e2b70892e8970855eab70691d0970655e02f04a)) (Q (w 454980 0x1a091e) (k 2551848 0x1a2b4b 0x422244) (k 1458805 0x9011e 0xb7114752e84552d22552e61752e215501121075) (k 3601765 0x13290222 0x5f8373645f09f34457616410909154)) (N (N (k 979301 0x2a1c090810 0x1be134) (w 3076164 0x4059010908)) (K 2019941 0x2505061a 0x1a03716461037154608371446009f134))) (S (Q (w 28996 0xb262524090801) (k 2098053 0x2a295a0603 0x629b726862027164460af15440c144618b712c) (k 1077336 0x130a082e 0x1811f1591811f1555a827055) (k 3138165 0x1c2201081b 0x122a9355606255614155612144552bf05b552bf057)) (Q (k 553301 0x5131c091e 0xe2134) (w 2646117 0x92b) (k 1593449 0x1a0605 0x1483716463037144290b7068) (w 3694713 0x90832)) (Q (k 275301 0x4010b 0x9215408c1342c0bf12c158bf02c63823020) (w 2383944 0x6095d) (w 1327941 0xe2b) (w 3436661 0x4336)) (Q (k 791173 0x1c051210011e 0x198565539373651f8bf26519615419214418a1340eb3f0560eb3f046) (k 2904916 0x32013b020821 0x538b7465180b74554c8373654ca372654c0a725524a37169260a7165198bf159440a715516209148640b7065) (k 1762679 0x1090810 0x38c2642502540e0111643701440571d1341bbc70660da910644e23f046099950441c22f0360509d034) (w 3961684 0x1c0821)) (Q (k 8565 0xc061a0b080109 0x130937500809279649372770039927501c2595393725701425505a1750581341833f07705405920b4705703e05505203a) (v 2248796 12) (k 1135461 0x1c2a080910 0x2443545e92734d5e91f14d24c1345313712522e1240549d034) (k 3305541 0x51b011e 0x12709055)) (Q (k 684149 0x92d080110 0x154154152144) (k 2752599 0x4250821 0x4782f4850322f1851809f1650322f0892e89f0850322f0691d09f0655682705a5540584782704a552048) (k 1545335 0xa121a26010908 0x33e1640b21553221441f93f13535806609ba90645691f0595691f0553560460960d0445691f0393540385691f035352030) (k 3829845 0x2c0a05081321 0x292bf565292c7485292bf4657523544c89f2855e2b72652923f1656509708527897065)) (Q (k 421993 0xc050b 0x2180b154) (k 2441288 0x2390a06010809 0xe51145556a2f37756a2f3570fe251553b8079569a70774d6075354059569a70574d40554d2046569a70374b2036) (w 1462613 0xb080110) (k 3547194 0xa2c092b13 0x4c2c74754c2c74554c0473754c0473554c2472755b8972554c2471754c2471554c2470754c247055)) (N (N (k 946549 0x1a051701080e 0x1d2144) (v 3035194 62)) (V 1995076 25)) (Q (k 8311 0x1a08010e 0x1833f48520b47365648b7185538b71651833f0896589f0851833f07a03407820b470694a89f065182b704a00c89048182b703a032038) (w 2191448 0x1a085b) (w 1143364 0x90810) (k 3227690 0x92b 0xbe1d3650be0d355661a716b661a7167661a715b661a715763213a62c12a)) (Q (w 618613 0x2d2e100908) (v 2711628 12) (w 1663065 0xa12092b) (k 3744101 0x25040821 0x5e0374855e0374652b0a72855e2b72651498d1345e2b70892e8970855ba2f0691d0970655e02f04a5e22f03a554038)) (Q (v 356692 33) (k 2449528 0x90b08061a 0x12f3750012f2750012f265669a71755d11f165182b702a) (k 1392997 0x1a1c050a 0x1a03716408c144200b706467803058671270481f8b7044) (k 3444839 0x1a45221c 0x1a18d4743463643f2b73540d60d2745b92f1646892715c681a71545b92f05c152b70581f12f054152b7050)) (N (N (w 880964 0x1c080e) (k 2749255 0x10908 0x16b095855aa48555c38516a8d28516b291851570d085006034)) (K 1904964 0x114290908 0x692b73671043490c2347012893450410526903085267012a12656a2bf2473ae1696a92f167092211656a2bf1476922f137692370670eb8504969927047092090456912f027)) (Q (k 225365 0x2501241e0e 0x1fabf5851fabf4851f83f3851fa3f2851fa3f1851fa3f08959097085) (k 4967 0x190a18010908 0x114915854524852ee3892c638727e385128112850cf192444a01850cf0915449a08949608748c0851209105848204847e03e47c03c4780394760384abcf03747403607203500199034472030) (k 1274196 0xa18010908 0x5211f13d5211f131) (k 3371860 0x821 0x7c91234)) (Q (k 745829 0x2a08010910 0x15814413413427a2f12d2a81f046152044) (v 2846792 43) (k 1794421 0x1090810 0x37215424c1446b1af0560da11054) (k 3895624 0x232b42 0x62e238)) (Q (w 476021 0x1a01091e) (k 2441351 0x18290705281a 0x42a4640e9913741833f3543ba26449abf174669a71686c91f15c669a71544f40784f20686b93f05c3f2bf0586c1370546b93f050) (v 1536056 85) (k 3547513 0x4601081321 0x4c2c75750f5854854c2c74754c047375650a7285278a7275137211856f215415a851444c8a70854c247075)) (N (N (k 1008229 0x1309292e 0x1f2144) (k 3096965 0x1c0510011e 0x4d2c75651f8bf26518237069568970650eb3f05a0eb3f03a148038)) (K 1962089 0x2302100601081309 0xe211465034113773f81753f60796d22f0773f40753e80696d22f0673f2065360016))) (S (Q (k 12405 0x10908 0x5911f07a0028d0785911f06a00a0685781705a4781704a5681703a4a81702a5901701a) (v 2109764 25) (k 1045365 0x273b010809 0xd897236) (w 3158356 0x1c06091d)) (Q (k 442997 0x1a0105080f 0xf02750e425510c15510a0791833f0771000755c2bf057) (k 2629686 0x3a0705102b 0x6dabf2754d3472655d0bf1756e1a71651dabf079160af0754d3470691f0af0656da3702a50a028) (k 1553509 0x2e2a01090810 0x304144) (k 3666007 0x821 0x7b91134)) (Q (k 274569 0x370201 0x6e837154) (k 2371892 0x1a0836 0x6f01b1466f01b04a) (k 1323064 0x70e2b 0x29236529034528c26528a065) (k 3408245 0x8091a1d 0x702b72560900d2546f9371350901913404d05044)) (Q (k 790917 0x131c05010810 0x18e5651f8bf26518a13453a37069568970650eb3f05a146038) (v 2896200 76) (k 1843305 0x3d01090810 0x70897016) (w 3932231 0x821)) (Q (w 143684 0xb1a1c170809) (k 2228581 0x111b09082a10 0xdc9115415814405615054134044) (k 1192276 0x1c0a170908 0x7111f13d7111f131) (k 3285050 0x43092b 0x2434747519b3f465718b7279238bf2755c0bf2691f8bf26562c23824347179238bf17519b3f1691f8bf16519abf14a64a148)) (Q (k 663640 0x2e1e 0x1d127155) (k 2764872 0x3821 0xd8174556c09f075) (k 1712217 0x250a092b 0x34a03c) (w 3813465 0x60952)) (Q (k 405861 0x22040b26 0x7303f1640a2154538af1447292713472097054) (k 2502692 0xb21 0x182b7375182b72756e09f1552b0970752a8a7055) (k 4217 0x9080111 0xba916772ee4772ea4570b5913650b7913550b8113452e02752de2652d62550b2910750b5110652d40552ca045) (w 3551301 0x72b21)) (N (N (w 925801 0x13080e) (k 2749543 0x109081d 0x16b895855ae48556038516bad2850e08524416b9d1850e08d1541581d08504b85034)) (K 1966677 0xa0821 0xeab7145)) (Q (k 73817 0x10908 0x4a897016) (k 2158681 0xa0821 0xeb9125473827245056244) (k 1110612 0xa0813 0x5e82f465740173655a9271655a827055) (k 3092597 0x704010908 0x1232167719085577642467123094570bd9d3650bd8d3550bd852752f62451900507b18e0507918d0507704e050751901d06b18e1d06918d1d06704e1d0651900d05b18e0d05918d0d05704e0d05564004b63804963404713804518c0d03a63002a62a01a)) (Q (w 598356 0x51c0810) (k 2629718 0x510072b 0x1bbc75754343540eb3f3451bbc72750f38d26532e2540eb3f2455d0bf1756e1a71655261542a0af075200bf06552a028) (k 1646965 0x1080910 0x32a15409391144749af0560c111054) (k 3747909 0x3c21 0x1ea3745576013355758131756c09707575097055)) (Q (k 225925 0x1a04020c010e 0xb65650b44850b246501f91385538b73652b0972851f93f2650ae1850aa1447691f0696e0970651b3470561b34704a) (k 4983 0x5021a0a06010809 0xe4915653b44853504650461138903591387019993851e23691a436717636550028541e2444a0185117a51650e8911540a81350501344f60894f008748c0854e80694e406709e0d0654de05609b290544d804a4d00484c603e4c403c4ba0394b40381b3cf0374ac0360740350240344aa030) (k 1323621 0x13051f1c101e 0x2b256508a3650eb3f25a0a3112582b01652ae1542aa14418a1340eb3f056) (k 3485732 0x1008 0x1f0a7055)) (N (N (k 864325 0x1080e 0x1b44751b23751ae1751aa075) (k 2945397 0x1a410109081d 0x7822f35a612bf2560910d25477937135091051347711f12d04d99044)) (W 1904729 0xa1506092b)) (Q (v 208944 62) (k 2297913 0x1350e 0x1fa3f5851fa3f4851fa3f3851f83f285510af1857689f08546e05446c04446a014) (k 1257812 0x2d09080110 0x230144) (k 3355204 0x112e102108 0x591d3551f93734707c9112666a05908e1d0555c937047)) (Q (k 721204 0x1112101c0908 0x4d912551262495091f2470102451641595d1371571521555c937147279af05b279af057279af04b279af047) (k 2830421 0x42521 0x788374554c8b7275) (w 1782100 0x2a010908) (k 3878968 0x7212b 0x1db0536576c3551491d2651490d2551da8506576a055)) (Q (k 442469 0x1091e 0xf24750f03750ec1750ea075) (k 2441321 0xa07050821 0x4283540ea91264738272450542444ee0643540584ec04c569a70454ea044) (k 1508437 0x10e1e 0x2e4134) (k 3547493 0x23261c2d07010908 0x4c2c75754c2c75654c2c74754c2c74654c0473754c047365792b7279460a72755e2b72695e2b72654c2471754c24716563612c238bf0755eab70695b8af0650eb3f03a210038)) (N (N (v 995384 84) (k 3092535 0xa121f0501101e 0x4d2cf5875fa4850bd0d4555f63855f22855f01855ee1555ea08511d09055)) (W 2039913 0xa0821))) (S (Q (k 8265 0x1080e 0x2247502037501c27501a075) (k 2134613 0x821 0xeba915479a3714501589144) (w 1085541 0x13010908) (k 3138679 0x1a0601091d 0x6142541168914460213461a03849a37036600034)) (Q (k 444023 0x292801091e 0x1122641021540ec1341833f05610005411a0382833f0360ea034) (k 2658388 0x5102b 0x7a11f055) (k 1618517 0x1101d 0x31a154) (k 3666789 0x60821 0x1060547566c46510a21175111951651650514408d9d065)) (Q (k 275813 0x260b 0x730bf134) (k 2404456 0x1a0619 0x252bf3647b09f15c7a89f154) (k 1356116 0x4270e 0x1493f475149374551493f275658a71754a8a7155) (k 3452968 0x2e2b 0x6811f1551f0a7055)) (Q (k 820581 0x1f26 0x19436418c354) (k 2826548 0x10604021a09 0x59c4671668936759a34705a9926505a8d245058235594169590167090991655861475781371618906716509049164090470908d04515e09037) (k 1880421 0x1142f0908 0xe72d4752e637917abf3772723750ba052790b08527709d8527539c1750c8111440b9ad07917a3f07709cad07517a3703739a030) (k 3543637 0x107080904 0x140216771b0195771b0114671400945710c853751678536559e3554323451c88527b1c5052791be8527708a852751d90526b1cc8526776425b73225772224b7142496fa24722a2451679d17510c9d16510c8d1551678d14567c13479212d1d91d07b1cc9d0771c89d06b1c51d0691be9d06708a9d0651c88d05b1c50d0591be8d05708a8d0551d90d04b1cc8d0471e48d03a)) (Q (k 164148 0x6010b1a0809 0x7892696492f2670049926501e2495392f2470048d245182b716705614920abf14704214501589069182b70670108906520abf047) (v 2265180 21) (k 1225045 0x1a1c2617010809 0x25a1545b91f1355a82f0565e9a703d7b80b031) (w 3321914 0x1e21)) (Q (w 700740 0x2a0910) (w 2797653 0x2108) (k 1736806 0x1c451f1a 0x7c82f2547c22f154) (k 3842900 0x421 0x7d13f4757d1374554c8b73757d13f1792e89f1757d9a71591d09f1557d13714a75a148)) (Q (k 4153 0x60105080f 0x11867711447710e3751082750fe2650f40750e80650da045) (k 2441290 0xa0402220621 0x2533f565152bf385152bf2850ffa52650e9112541b347245052244669a71854dc1654da1544cc14c569a71454b2144152bf0851e2bf065) (k 1487189 0x1705080110 0x2da1547e2b7056) (k 3584340 0x1c0813 0x7f13f4657f13f455460a71657e9271556e11f0596e11f055)) (N (N (k 864885 0x1c130a010e08 0x1d43551c02651b22551dc1651da1557fac70677fac7057) (k 3035241 0x3f010809 0x709a70665dc06406a048709a70465da0447a097016)) (K 2007604 0x21321 0x8012f4557d13f375278af3557d13f2757d13f1757d137155)) (Q (w 110677 0x1080e) (w 2199641 0x1a0a092b) (w 1159748 0x92d10) (k 3227721 0x7012e0908 0xbf1d4651252915563e06963c065124090595122f05763a05513c016)) (Q (k 581749 0x261c010908 0x142265591a706b140069591a7067130065591a705b13e059591a705700805513c04a13a02a) (w 2732100 0x8092d) (k 1664085 0x1c01260809 0x2ac35523e3541a1371250968d1248092702980927025) (w 3780697 0x90813)) (Q (k 226133 0x22011e0e 0xbc5850b2485094385068af2850ba18509c14459097085) (w 2465909 0x821) (k 1418597 0x1a1c04050a 0x2ac364571bf34c148b714c1a0b7134) (w 3510356 0x27092b)) (N (N (w 897141 0x13080910) (w 2986040 0x92b)) (W 1941560 0x821)) (Q (k 237688 0x9041a02010b 0x5d91f5655d91f4755d91f4655d91f2755d91f2658112704a) (k 2326585 0x11e36 0x1ba2f5851ba2f4852b0273851b8272851b9a71854b09f08511e9105447a04411a99014) (k 1004631 0x1a1c0a0617010908 0x2582542462445122f23d21c23c09c911645b92f13502e1345a82f06600f8d0640322f03e5122f03d20203c5b92f03927c0380322f0365b92f0350080345122f03127a030) (k 3387956 0x44040121 0x2e8af375818973591d0af3554c8b72754c8b71757d137155)) (Q (v 766000 56) (k 2847572 0x13050d060821 0x2b0974751f9374554c03f3554c8a72754c23f255576179650a71754d23f159278a715557a148612b7055) (k 1810537 0x100821 0x37a25408e91244) (k 3913061 0x1c22 0x82837364584164820371347d0b712c)) (Q (w 499833 0x20950) (k 2601028 0x380821 0x569a707a4fa078) (k 1552426 0x261c0821 0x4a91f14a) (k 3548245 0x13050d060821 0x104055854c3475654c0474654c8af3854c2c73656e0289650af2854d2c7269278af2654c2c725a6cc2581a1891856093f165578154108091446d412c5c93f065)) (N (N (k 1003591 0x601130b1a0809 0x5a82f56553027485530274655102f3655b82f2655b9af1895b9af1855b9af1695b9af1655301f14a0261285b9af0892b09f0855b9af07a1fc0785b9af0695b9af0655301f04a1fa048) (k 3125588 0x12060510011e 0x5089f3551f8b72550e8b705983097055)) (K 2064757 0x23334602010908 0x2e01b1456d1a71255d89f025))) (S (Q (k 4149 0xd0c060b010809 0x198967706647705c3750140927500f0926505017503c145036079030077024075006090690058906700199065018049016047006045) (k 2097257 0x3b0532 0x83ab7164649af1547d03f144) (w 1044597 0x4f010809) (w 3150148 0x61c091d)) (Q (w 528724 0x29091e) (k 5239 0x51c1007010908 0xd6915750ed295653904750799137905f913751143690d4367066365110112544322442a823522a2341171d1751128d1650dd1115432c1441901351601345360795d1470770a11d07552c0695c94706709e0d0655280560d7910545220462f604451c03e51a03c51203950c0380ebc7037508036184035138034506030) (w 1577300 0x2e0110) (w 3674201 0x60952)) (Q (k 255109 0x20b14 0x2091154) (k 2363509 0x7010a0836 0x4b11f056) (k 1004903 0x2d2e01090810 0x9711264266254092912445122f235050912340999116425c15424a1445122f135142134054150640541d05422c04421a03c5122f035130034) (w 3412008 0x949)) (Q (k 790661 0x1301051c0810 0x591af565591a726559127069568970655912705a186058) (k 2888804 0x1c22 0x18127254) (k 1762165 0x100a010809 0x32914770dc15365011a12750559d26538e17538c16537c1342293f07b38a0771bbc706b3880691bbc70670da9106538602a) (w 3936345 0x5084b)) (Q (w 123001 0xb014c42) (w 2232360 0x1b21) (k 1184597 0x82e0910 0x8412714d5312f135230134) (k 3092599 0x708090401101d 0x125a1787125895670c29d4750c28d4650c28538530a3551880518917c051851881d17917c1d1751880d16917c0d1656201595f015562a12819bcf08b193050892493f08717a85085243cf07b1931d0792394707717a9d07519bc706b1930d0691f94706717a8d0650ebc705b64c0590ebc70575ea0551920d04a1918d04864803a646038)) (Q (k 581751 0x1c0501101e 0x508af1652aa2f0695689f0651d02705a1480582a82703a146038) (j 2756725 32 0xd81746547927255) (k 1545077 0x111c09011008 0xbc4570ca1d3650c88d3550559d2651f93f25734e16533613434c0691bbc70670c21106534805934605709ba90550eb3f027) (k 3776599 0x821 0x4783748547ab736547ab718547ab71651510913447ab70892e89f08547ab70691d09f065)) (Q (k 390533 0x140b 0xc2134) (v 2441276 12) (k 1324391 0x1a041c050b 0x2b62642b02542a423c1a03f174090144568a7134200bf0741f8bf0685122f0481f8bf044190c703c1f8bf038568a70340523f030) (k 3543095 0xa13090601070821 0x139217874c2cf6771ac195874c2cf5676fc4756fa4656f8455100053851628537566036556e3551ab112751748d265137892556f61894c9271876f41856f01796ee1756ea1690ebc71676e81656e61596e215507b111286de0894c92708716d110856da0794c24f0771a5910756d60690ebc70671730d0656d20594c24f05712b090556d003a6c6038)) (N (N (k 864373 0x1307010e08 0x1cc2551ca1651c8069511af0671b80651c60595b92f0571aa055) (k 2986091 0x13d221f 0x603542c0472745984724484847234681a715475097124062b7054)) (W 1966421 0x260821)) (Q (k 8309 0xb1a010809 0xb8937502e255069a707b00a09079069a70770021907502c06a02a068069a705b028059069a70570080550098903a02602a) (k 2162777 0x1c05 0x2180b1348500b124) (v 1118536 43) (w 3215700 0x1c1f1b1d)) (Q (k 590453 0x1c01091e 0x128154126144) (k 2691112 0x1f212b 0x11111244) (k 1544533 0x90810 0xca1d47525c3753022753281753261440971d075) (k 3543111 0x2206040221 0x19c4f68716f195871750d5677324650fb853856723653ca35514a0d2651bb851857301656e2155150891281a5990851420d06512b09055726038)) (Q (k 316549 0x220b 0xa21348589712455897034050b7020) (v 2429496 54) (k 1368421 0x1c050b 0x878371642c0bf134870b70648680305886127038508a7034) (k 3473492 0x102b 0x7511f055)) (N (N (k 791943 0x2605120b 0x19c2645884717453a371441f8bf134688970745689706856897048568970445689703856897034) (j 2945111 27 0x612b73648822f3544991f1647f0bf038)) (K 1904714 0x321441 0x88837375232b725588a37175891a715588a37075232b7055)) (Q (v 200752 62) (v 2297904 22) (k 1004133 0x2a0a06010809 0x26a4652503655e9af27b5e9af2775e9af26b5e9af2672661650909113408a1112d00fa10750541d0650881102d) (k 3343188 0x2d0123111c0908 0x238b74655c0b74591f8b74554c03f3654c03f3554c23f2694c23f2655112f2595b8af25507c912385b23f169460a7165190bf15920a3f1555d0b70650e8b70595c8b7055)) (Q (w 725572 0x1c0910) (k 2748789 0x1a0604020109 0x5ae5775ac4775aa4570dd2535505c992750580d2550140924559e15559813459207958a0770990507557c05756e04756603a) (w 1765497 0x821) (k 3830885 0x170108220421 0x19bc7585193475651904746556c4544c8bf385511373654c8bf285292bf26519bc7185192c716567a15419b3f05a)) (Q (k 447349 0x1a08050110 0xe0134) (k 2441319 0x1c1707051f1a 0x4264645884737420b473543562646412f1744dc1686e12715c641371547512f0744e60686413705c1eabf0582a92f0541eabf050) (w 1511764 0x1809011e) (k 3608648 0x130a0621 0x510174555311f355760131555301707553017055)) (N (N (v 987192 56) (k 3035781 0x410109081d 0xe32536405c0d3445cac726609425264882b72460e30515405c191441671d1348a13f12d492c7056094050547aab7046899bf03a)) (K 1962073 0x501102108 0xd3114650ea294551b2473573e80693e60652f8016))) (S (Q (k 12917 0xb262524080901 0x48d1441f12712d) (w 2134086 0x821) (k 1085525 0x27010908 0x5692706a216068) (k 3178837 0x1a1c0842 0x10c091446041348a92712d)) (Q (k 443511 0x1c1f01091e 0x11026410c2540fa2340de1341160385c23f0360dc034) (k 2658324 0x130705102b 0x4a91f0595689f055) (k 1594725 0x1a1c2526 0x1a0b7154148b712c290b702c290b7020) (k 3666773 0x2e072108 0x1658546507c1123610e9d16510e0d15566814471606908d9d0655c93f057)) (Q (k 275557 0x40b 0x9215408e134) (k 2383960 0x10908 0x691f05647897046) (k 1323066 0x2c0a13092b 0x1bb474751b3474551bb473751bb472751b3472551bb471751b3471551bb47075) (w 3444784 0x12422b)) (Q (v 824405 37) (k 2921028 0x20821 0x598d3550158934508e8d055) (k 1871976 0xa010809 0x6591f036) (w 3969082 0x212b)) (Q (k 163929 0x260c0821 0x56244) (v 2265136 23) (k 1135717 0x1c2a090810 0x2403545a92734d5a91f14d24e1344f13712523212405515034) (k 3092603 0x70401101d 0x1958d24465623462a124)) (Q (w 688468 0x92d0810) (k 2785368 0x4921 0x1809f155) (w 1736760 0x821) (k 3829861 0x525040821 0x19bc7485192c7465190473657583545683444c8bf2855eab726515109234272470892e8970852923f0691d09706519b3f04a756048)) (Q (k 226695 0xc04010b2226 0x8b0472740c826408a244730471740ba1640a0154538b71441fa3f134708970744a8970646e0970544a8970484a8970444a8970384a897034) (k 2523221 0x4d010908 0x6e127056) (k 1458261 0x510011e 0x2cc055) (k 3576148 0x1321 0x182b74757d1374554c8a7275650a7175278a715557a148)) (N (N (k 947061 0x1701080e 0x1d21348b8231258b823036) (k 3035239 0x1c1f22 0x5a44640e2a5374882b73544991f1744991f1547a017128882b70545d6038)) (K 1962059 0x402221321 0x1924756501819485278b7465192473650e929254014892443d82343d61858c22f165271c7085191c7065)) (Q (k 98424 0x1a08010b 0x5d9274755d9273655d91f1755d91f165182b704a182b703a) (k 2199622 0xa1b2b 0xf40d25572a2f2450eab723d721a71558c8a7055436028) (v 1151556 15) (k 3227719 0x51c1008 0x4a82f5754a82f5655022f1795022f1755122f169508af1654a82715a501a712a13c1285022f0792a09f0755022f0695022f0654a82705a636058501a702a)) (Q (w 627012 0x9080110) (w 2711652 0x92b) (w 1675860 0x102b) (k 3543113 0x230604020109 0x1779d57716f994771760d4570fc05275134091451a69907974c0777460751430d05974405773e05512d0904973c04773604515089016)) (Q (k 345221 0x14220b 0xb01348d097034) (k 2441272 0x60821 0xfda51554b80754b6055) (k 1323877 0x130a1c05010810 0x2b8565094365190c7269568af2650eb3f25a0a4912582b61652aa1442a012c) (w 3510340 0x273a092b)) (N (N (w 869493 0x1c01080e) (k 2986038 0x133c0b1a06010809 0xd83756506037485062b7385062b7365062b7285062b72655a9a71894c89f185681a71696409f1657aab70892b0b7085062b707a5b6078882b70692a8af065)) (K 1881207 0x1615021a14010908 0x3b22440ac99235094992340e7051640b4155013091540ce191440661913518b3f06609ca90641833f05e3bc05c5691f0591833f0565691f05500b890543ba0460c1990445691f0393b80385691f0353b6030)) (Q (k 225413 0x1302011a080e 0x69af565069af485069af4655681f365069a7285069a726506927089658970850692707a078078069270694a8970650692704a076048) (k 2326582 0xb01141d36 0x2803f5852833f4852833f3852833f2852833f1852833f089030af085) (v 1282096 86) (k 3380052 0x44080421 0x2e897475550b74591d0974554c8b72755112f2552b0a7175208bf155)) (Q (k 758117 0x2a091c0810 0x15a1441361342781f046154044) (k 2846857 0x213 0x5764644c897124) (k 1761653 0x206102a010809 0x3804654e2bf377013212750579d26537c1440ab91135090911344e23f0773780694e23f067099950653760464e237037) (k 3878986 0x1231e42 0x18b0d23819abf14a770148)) (Q (k 442485 0x2706011e09 0xfc3750fa1550f80794c9370770ea0750f6059741b70570dc055) (k 2588792 0x29050702 0x8dab74642089f354689a71682089715c20897154) (k 1544263 0x122101d 0x1fa3f585740b74851fa3f3851f83f2851f9bf1850689f085) (k 3547525 0x133214292307010908 0x4c9af5854c9af5654c9af4854c9af4654c01f3854c01f3654c9a7289460a72854c9a72694c9a72654c8271854c82716507e9912c4c9270894c9270854c9270691b89706507e91038)) (N (N (w 1008453 0x130a2b4e) (k 3117396 0x501082b10 0x5391f3551f8b72550eab7146)) (W 2064501 0x3213010809))) (S (Q (k 12409 0x10908 0x59097016) (k 2117956 0x2a2903 0x8e003258) (k 1069652 0x40913 0x5e82f4755e82f455740173554c8972754c8971755a927155) (k 3137653 0x3a011c1b4208 0x1212925560e059501af057600055)) (Q (k 541013 0x1c1a080510 0xe0134) (k 2629688 0x7092b 0xee294550fa1d16551006550e055) (w 1593400 0x211e13) (k 3666037 0x701472108 0x13ba11751ae191557100794512f07713aa107570e0595eab70571ad19055)) (Q (v 282948 3) (k 2326661 0x181a290a010908 0xc1993540c1892644b11f06a125110684b11f05a4940584b11f04e49204c4b11f04a0691f0494900484b11f0460691f045002190444b11f04248e040) (k 1327717 0x294e10 0x28e144) (k 3093335 0x1b01090810 0x1a29d58568a4856423851a2952850d09d2541a2911853421441909108512e03468e030)) (Q (v 808021 37) (v 2904136 71) (k 1843557 0x1c1b01090810 0x3721440561d1348e92f12d4e23704609315044) (k 3543131 0x701040821 0xfa853853ea35579224465c2341ba851856ea15518c0d1241e38508578e055)) (Q (k 123765 0x1a170b010908 0x481346123712504212461237036) (v 2248752 22) (w 1200452 0x2d2a080910) (k 3285081 0x61c0510011e 0xc40d565508af2651262916530e144148124290bf069568a70655789f016)) (Q (w 675925 0x1091e) (k 2752585 0x60821 0xd9254550d9053751538907554e055) (w 1712233 0x10092b) (k 3776631 0x320821 0x47ab736547ab727547ab71754c09f1652609f0754409f065)) (Q (k 226389 0xc011e0e 0xca5850b6485098385068af285731471858f097085) (k 2502984 0xd21 0x9101337590813275900132558f81f0754ce014) (w 1462357 0xe011e) (k 3552069 0x2b21 0x10889144)) (N (N (k 926293 0x117080e 0x5b927125) (k 3035190 0x3e251a04010809 0x88037485882b7385882b7365882b7285882b7265921a7189921a7185919a71694989f1652b0b7085882b7069882b70651f02f05a)) (W 1986949 0x61a)) (Q (k 73834 0xb1a0809 0x4782747556827365069a7179069a717523927169239271654781f14a5681f13a4781f04a5681f03a) (k 2158933 0xa06171a0908 0x103252561d214c609b7135801af0560128d054609b704e1f9b7049609b70461f9b70450048d044) (k 1134693 0x1c2a090810 0x8b9125408c9124423215422e144) (k 3232042 0x422b 0x5181713a62e138)) (Q (k 590965 0x1c01091e 0x128144) (k 2629737 0xa06092b 0x43835433025453406453205453004c4a9a704552e044) (k 1544565 0x11121c09011008 0x33a4653384550ba3570571d2651f93f2573361442aa13523c1343320695d13f0670971d0653300595c93f0570960d05532e04692a37037) (k 3747957 0x4921 0x6c9af4657601336553127255158970652b12705993097055)) (Q (v 349269 10) (k 2441270 0x3807060b0821 0x1833f4851833f3851833f28520b47265669a7185640b71654b21482833f0896c0b70851833f07a4b00784d3470692a8af065182b702a4ae028) (v 1397845 9) (k 3444806 0x13120409112b 0x1cb3f5750d58d5651c097475532bf3751a08d354532bf275101a92650eb3f245532bf1755b8af1655323702a6ae028)) (N (N (v 872552 6) (k 2827383 0x1a010809 0x1668946478b4736a005090544411f035)) (V 1921100 9)) (Q (v 208956 10) (k 2310212 0x421e 0x881a7475881a7375938972755109717503097075) (k 1004149 0x2914010908 0x9811475276455094913755e9af27b5e9af2775e9af25b2082595b91f25700b8925507d1124a27217526e1550831112d04005079742b707700fa1075742b7057) (k 3355237 0x100821 0xcd1d1540599d14408e1d054)) (Q (k 582261 0x121110090108 0x15c36504c9526512a2595091f2570038d25517016516e15516813427ab706b27ab706727ab705b27ab7057) (k 2830933 0x70421 0x788374554c8b73757812f17578ab7155) (k 1761621 0x1b080910 0xdc1547526637536627537017536e14409995075) (k 3883861 0x2b21 0x11125144)) (Q (k 475509 0x1091e 0xee154) (v 2572364 9) (v 1527864 22) (w 3625300 0x1c0821)) (N (N (k 1003562 0x2c0a13092b 0x1f63651f43451f02655e9a71675b91f1471ee065) (k 3100760 0x131008 0x5392725556897055)) (K 2052660 0x1c0821 0xeab7046))) (S (Q (k 49781 0x1c01080e 0x1e144) (w 2150484 0xa0821) (k 1085781 0x10809 0x5b9271254a89f025) (k 3092539 0x1061b1d 0x62648562238562018561e085)) (Q (k 4165 0x12110710010908 0x17e57717647717237516c27516017514e15514a07914407713807512e05512004911e047006045) (k 2629694 0x5101c1e 0x4d347265738a71654d34706552003451e024514014) (k 1619029 0x4501101d 0x31a144) (k 3723365 0x1c0821 0x3c234407b91234)) (Q (k 315716 0x251e0e 0x9e4750923750689f275050b7179940971755dabf14655897075) (w 2412612 0x1d0136) (k 1323113 0x1c04010510131e 0x2a656520b472652a41652a21542a0144146124568a706529e058) (w 3461205 0x92b)) (N (N (k 840037 0x1205260b 0x5883f16453a2f1441f8b7134) (k 2933863 0x1a0108091d 0x4c93724509119244641371350910d13404d050542611f0451591f035)) (K 1884533 0x2a0a012f0908 0x3a015417a371450921114417a370560c01105439e040)) (Q (k 9077 0xd0c0b080109 0x138947504e355008892796491f277005192750222595391f2570050d255018891750621550180907b0178907706005b05e057) (k 1963367 0x112a01080910 0xca15264057912544482441bbc72353662340dc1d16415c15443e1441bbc71353021340559506404c950540929d0443e803c239bf0350509d034) (k 1225061 0x2d2a01090810 0x25e154093911445e9a713508c91044) (k 3330106 0x70821 0x6513737b249373775513f34b0eb3f34765823d1978517565e145)) (Q (k 684917 0x9080110 0x158134152124279af036) (k 2753623 0x1a010908 0x5682f36a4782f35a55e03c1d11f035008034) (k 4437 0x10020a06010809 0x3926773905773843753823552de2792ba2772642750331126737417536c15535e07500f210650539d055) (k 3829893 0x483b02083221 0x4c9bf5754c9bf475272c74652704736575e3545e2b72754c09f2654c83f1752609707544097065)) (Q (k 446581 0x271e09 0x5781705a) (k 2539877 0x394a0106 0x252b736494837354689a7064) (k 1487957 0x5080110 0x2da134) (k 3592532 0x1321 0x6193747561937465650a7175278a716516221148)) (N (N (k 967013 0x132a080e 0x1bc134) (w 3063908 0x40010809)) (K 2019416 0xa22082e 0x181274591812745582ab7355549af055)) (Q (k 8517 0x1240b0908 0x4e47504c37503a27920b4727702e27504617504407920b4707703e075) (k 2199893 0xa171a1c0908 0xf40d2560e8111540a21450481443d01350288d0560120d0547e9af04e951270497e9af04695127045010044) (k 1134900 0x11101c0908 0x24035523e3455e9a725b5e9a72575e9a724b5b91f24707c9123a2381595d13715708c911555c9371470549d055959af047) (w 3260517 0x2e0908)) (Q (k 639050 0x2e2652 0x5791f1595791f1552781713a) (w 2732132 0x92b) (k 1545029 0x10b260908 0x2dc4792b847726047533837531c27931427730627533e1753201340b8a90790afa907709ba90755db47027) (k 3776583 0x130821 0x4783748547ab7265134892344c89f18547ab71656509f0852789f06512c89034)) (Q (j 378245 10 0x9e3648b0bf134) (k 2478100 0x270b060821 0x601f3755681f1555691f0792b0970755691f06a4be0685691f0594a89f055) (k 1323909 0x13290a01091e 0xae115852c25650ac91485063913850963650a9912895d8af28529a269568af2650eb4725a0a4112581793f1852be1650a61112c17147085) (w 3526724 0x13092b)) (N (N (w 905540 0x82a0910) (k 2986087 0x221f1c 0x5e3546411f154750171282a92f0541a8bf038)) (V 1941596 12)) (Q (k 225653 0x2010e1e 0x211158508448501f91385068a728507e18596097085) (v 2326588 21) (v 1294392 51) (k 3330356 0x4010908 0x128a156719f8546767e357128893471890526b1848526917e0526705a052651891d25b1849d25917e1d25705a1d2551890d24b1848d24917e0d24705a0d24562423b6122395f823716823519c0516b19a051691990516708f0516519e8515b19d0515767a14b67414767013b66813966413723c13519e9d06b19d1d06719c1d05b19a1d0591991d05708f1d05519c0d04b19a0d0491990d04708f0d04519e8d03b19d0d037)) (Q (v 766012 37) (k 2826327 0x125040821 0x2b0b7485208c74655863540dda52544c8bf1854c0c716519bc70892e89f0855820691d09f06578abf05a5800580eabf04a57e048) (k 1810756 0x102a0809 0x4e2b7367012212650569d2554e23716737a1594e237157093151552293706b4e2370674e23705b4e23705737e02a) (k 3920212 0x1491a5e 0x7d1374551d0a7155588148)) (Q (w 500597 0x2701091e) (v 2601036 21) (w 1552489 0x9082d10) (k 3548277 0x130a03060821 0x103855854c3475754c0474754c8af3854c2c7375228bf289650af2854d2c7279278af2754c2c725a6ce258109a11859693f175164051541a0a11446f213c6dc12c5d13f075)) (N (N (k 1032312 0x6010b1a0809 0x361275655302747553027465361273653611f1793611f1753611f1693611f1650289714a5301f04a) (k 3092537 0x71b01060920 0x618477616375610275120a914560c0755fe045)) (K 2085428 0x21321 0x9712f46561937375278af3656193717561937165))) (S (Q (k 23 0x5020a0706010908 0x12a1167714111577118915675044775024574a83774703674623470ef912750bc912550d7112450e5912353be17539616535c1552f21452c80792860771ea0750361106901b91067001110650699105906091057047110551a604918204711c0450d803906e037004035) (k 2097240 0x32050a52 0x629b73758dab73558e013275988af175981bf0759789f055) (w 1044569 0x90813) (k 3142005 0x906011d 0x604144)) (Q (k 520565 0x2901091e 0x104154) (k 5207 0x111b01090810 0x1171158545c485284385117152850c91125436c244053912341171d1850db1115432414414e1340a11d085053950540539d04412e034) (k 1552997 0x2d2e01090810 0x304154) (k 3666005 0x7012e2108 0x14e9d16514c8d15570606914e1d065704059519af05714b8d055)) (Q (w 258404 0x14020b) (k 2326600 0xa07010836 0x116914751ba2f37748a275486175484075) (v 1306680 54) (k 3407942 0x4407061d21 0x2e8974754c8b7375702b72751020925519ab7245702b7175990af1557022f02a684028)) (Q (k 4167 0xa1201050810 0x1a45871a24851a045519a38519028518818507a155184085070055) (k 2875497 0x1c22 0x5844641809f154) (k 1762133 0x90810 0x26a47538037536a2750e01117536e1340da91075) (k 3932229 0x701132108 0x1af9116513f891557860695a9b70671af110657840595b92f05713e09055)) (Q (k 127300 0x1a1c170b0809 0x73817132) (k 2228294 0xa281b21 0x4ea372754ea2f2454ea371754e9af02a444028) (k 1134916 0x70a1c0908 0x2443555a9a725b5a9a72575a9a724b5a9a724723a1595d13715708b911555c937147055150550108d04522402d) (k 3228775 0x1c2a01090810 0xc21d2643081545022f03d63e03c1991f035130034)) (Q (w 639589 0x12d2e090810) (k 2752554 0x106040221 0x479af577479af477479af4570d8253554b2145544075) (k 1545045 0x90810 0x26247533a3753082750ce911753261340c211075) (w 3797113 0x8093e)) (Q (w 393572 0xd0b) (k 2478164 0xa062821 0x681af475681af45556827255680271755792705975097055) (k 1434981 0x1a290b14 0x6e9b734c148bf14c2c0134) (k 103 0x70604020109 0x12a216771729d5771411d5671a4994771410d45716c913771a4913671728d35712a093471e5852657982557962450ef851751590516565a1555641453be1351c68507b1bf850791b10507707a850751d38506b1cd050691c9050671500506578c05b78005976605762805574e04b73404972404754004571a03b6fe0396c40371ea035)) (N (N (k 898165 0x1c09080110 0x1be134) (z 3014760)) (W 1966165 0xa0821)) (Q (w 50293 0x1c01080e) (w 2162728 0x52b4b) (k 1110580 0x1c0813 0x5a8174655a8174555e817365511271655b8a7155224148) (k 3203973 0x1c12010842 0x624154552bf05a)) (Q (w 589941 0x1e09) (k 2629702 0x3a261f092b 0x1bbc75750eea9565110913541bbc72750f80d2650dd912540eb3f2455d0bf1755c8bf1655261541bbc70791c0af0750eb3f02a524028) (k 1634677 0x1a01250908 0x278d2567c9af05609c090540691f0490691f045) (k 3724389 0x1c0821 0x3c845407c11344670154)) (Q (w 328020 0x220a) (k 2425140 0x191a18290908 0x12211258488248282b723e2b11f2394a4238282b72362b11f2350041923449a3715608f891541523714a182b713e182b713619a3f05a4923f04608f9904448a3f03e48a3f036) (k 1368404 0x510131e 0x870b7055) (k 3473476 0x7102b 0x5e9af455)) (N (N (k 791685 0x1c0a05080110 0x1812f3651f8bf2651961440e8bf06968897065) (k 2945094 0x43e081a09 0x2b097475610374554c8b7375612bf275612b7255612bf179612bf175721a71594989f1550890d148)) (K 1880437 0x152914090108 0xcf914750e729455692bf3771023590c0357011893550418527903105277013a1275067992573b21553b01443aa0796923f07709cad0753a80593a60570c1990553a404a69237037)) (Q (k 188757 0xd0c010b1c0809 0x4a1445391f1350121345993f12d99a37046064030) (k 4935 0x6050a17010908 0x1179158544a4852ea3892c43872783851128d28531e2441ce23c117a51850e61115409a13503c1340ba8d0890b10d08709e0d0850268d05600f0d0540738d04811a0d03e1198d03c4680394660385dbcf03701c0d036070035006034464030) (k 1225829 0x2e09080110 0x2403545a92f34d090111545a92f14d25e134) (k 3342424 0x82613 0x2a91f4595089f4554d23f3654d23f3554609f065991af055)) (Q (k 721001 0x9102b 0x166254164244) (v 2818108 25) (w 1765481 0x821) (k 3830340 0x106040221 0x7d1c75777d1c74777d1bf4570ff053756783553d83451bc8527575e175758155752145)) (Q (w 454996 0x51c0810) (k 2551913 0x1c3c1f 0x4244642180b1348500b124) (k 1507669 0x1801091e 0x2e4154) (k 3547477 0x130a060821 0x510375655301f4855301f4655b9af3655b9af289650a72855b9af269278a72655301f24a5b82f1651520912c2b0970855b92f0656e4048)) (N (N (k 865399 0x1a0501080e 0x1da2541d01441ae1341e4038642370361aa034) (w 3076196 0x84001091d)) (K 2020197 0x1a1c4a0605 0x82ab72685883f16420abf154608b71447d0b712c))) (S (Q (w 29012 0xb262524080901) (k 1962105 0xa05012108 0xd2114750eaa945522a3f37710a35979a3f357015093554182553f607941607541404607d19016) (k 1003609 0x1307010908 0x21c15521a0695122f0672180652020595b92f05721405513a016) (k 3178820 0x1c22061b20 0x12229345608245552b714b552b71475c937047)) (Q (k 553333 0x51329091e 0x1041540ee1349a1b7056) (k 2629689 0x5102b 0x4aa2f5654a9a7165738a7065518054516044514014) (k 1594213 0x1a1c2625 0x9aab72681a037164630b712c) (k 3666039 0x821 0x10505244)) (Q (k 295252 0xb26 0x9b00b120) (v 2383948 21) (k 1327973 0xe2b 0x28e144) (k 3093367 0x111c1007010908 0xd69d5750d40d56505f9d3751860d3691f94736705d8d3656c02751a00d2541a291175114a91653441445f21351721346ba0791bc4f077190910756b20696b006709f890656ac0462560446a603e65203c6a003969a0380ebc70376960365ea035138034694030)) (Q (k 819524 0x1c120501101e 0x194455539af355950972557292f1460eab704a) (k 2826361 0x20821 0xde254650588d36501509355596265594244) (k 1762935 0x20a010809 0x38e26402d91155013a11342334706a3940686591f0596591f05505a2f03600ba1034) (k 3957316 0x10821 0xfb053753ec3451bb052756ec2451e4051757901452b13f07b19b470771a93f04b0eb3f04779403a)) (Q (k 163898 0xb21 0x1523727594a3715515237075) (k 1963127 0x191a0a010908 0x406235098192340cf8916442e14445a0682833f05e45805c1b91f0592833f0561b91f055005090541b91f0394560381b91f035454030) (k 1135701 0x1c0a1a0908 0x23e3545a92734d5a91f14d2481341a137125671af0360108d034) (v 3305545 17)) (Q (w 688452 0x9082d10) (k 2785352 0x4021 0x1809f1556b89f075) (v 1736752 37) (k 3834708 0x2c1321 0x7d13f4757d1374554c8a73759b81b2556509f1752789f155)) (Q (k 422277 0xc020b14 0xc21640821442b0a7134) (k 2523206 0x3c062821 0x56827255569a7175569a7155569a7055) (w 1463157 0x11e0e) (k 3547225 0xa05081321 0x191c7565182bf485191c74654c8a72855e2b72656d415457214415209124650a7085278a7065570048)) (N (N (w 950596 0x1a17080e) (k 3035222 0x1a174004080109 0x5cb475852b0974855c83f4655cac73855cabf3655a23545cac72855cabf2655cac71895cac71856e1a71694989f1650880d148)) (J 1987429 25 0x7303f164278af1543d0144)) (Q (k 98360 0xb4b 0x182b73754a89f055) (k 1962325 0x1101c0908 0xd3914650eca94550781136905d1136510c3590c8357016893551bbc726b1bbc72671914725b3d22573c824a43e16543c1550df111441921351681343ec12d43a0695d13f0670929d0654380595c93f0570918d055434046) (k 1139028 0x1c2a090810 0x234244) (k 3244346 0x2b21 0x5901713a62e138)) (Q (k 618869 0x8090110 0x136154134144) (w 2711636 0x3a092b) (k 1663081 0x9102b 0x334254238244) (k 3744869 0x80421 0x19bc75853d25654c8bf385511373652b0af285208c726572e25819bc71851690d16567415410d0d14419b3f05a)) (Q (k 345189 0x26220b 0x9c097124) (k 2449736 0xb21 0xd8172550611f16a0d81712a0601f075) (k 1394021 0x1c040a 0x2ac36418c3541a0b7134200b7034) (k 3444841 0x25092b 0x3482546b80546b604c579a70456b4044)) (N (N (k 869237 0x2701080e 0x1b0134) (k 2749303 0x6010809 0xe4a55650e48548505d9938505d8d365171892855c626516b1118516b2916505c1341710908b16f8908916f09087157190855c406b5be0695bc0671570d0655ba03a5b80385b4036024034)) (K 1904981 0x1a3b290908 0x232b725a0e8051540b0145012091440651913518ab7056092090549c9af04e9c9af046)) (Q (k 225397 0x1901180e1e 0x2b1af5852b1af4851b81f3852b1a72852b0271852b12708996097085) (v 2326576 9) (k 1270133 0x2a1433010809 0x9691154092111445e9a713d5e9a703d5e9a7031274030) (k 3330135 0x44061d0421 0x2e8b7485550bf4691d0b74656743540cb8d2544c8bf1855b9af1652b09f085208c7065)) (Q (k 582517 0x111c10090108 0x15e36504c9d26512c2591d1af2570050d25517416516a1342aab70672aab7057) (k 2846808 0xb4b 0x78ab73554c89f1752789f055) (w 1802580 0x809) (w 3878984 0x23011e42)) (Q (k 476277 0x4f01091e 0xee134) (k 2588776 0x180607 0x5881f364649af354689a71648f89f15c0609f154) (k 4421 0x121101100908 0x35a57735047734437534235533c3452d62792b42772562750b824732c17532415531e14531607930a0772f60750539d0552f4047) (k 3637588 0x1321 0x6193747561937465619373654c8a717561937165)) (N (N (w 1016132 0x290a092e) (k 3097221 0xa051c10011e 0x4d147565508af3651f8bf2655f41540eb3f046)) (W 2064485 0x2e2301090810))) (S (Q (u 16488) (k 2097797 0x293b032a 0x8e0032689d8af1649d00315c40c144459a713c) (k 1003595 0x1a080913 0x5a82f5655e82f4855e82f4655102f36520c2545122f1855122f1650261245122f0855122f065) (k 3142773 0x1c0906011d 0x608154)) (Q (w 540793 0x1e21) (k 2637864 0x1c1308 0x6e11f155160a70650d8a7055) (k 1544311 0x121c060501101e 0x3145653123651f8bf1653100695689f0659aabf05a30e0580eb3f03a30c038) (k 3666021 0x60821 0x14f1d16513aa107514e1d065)) (Q (k 274789 0xb26 0x7303f16408e15408c1441f9b7134) (k 2364021 0x1094c 0x10c111544881349e01b05a) (w 1327205 0x92b) (k 3331175 0x1b2a09080110 0x67e4640ce9d2641a2052444c14713526213404c950541a91f035)) (Q (k 803124 0x1f051c101e 0x18c4551f8b72550eab714a0eab7046) (k 2826359 0x1323b020821 0x4ca3f575538bf475180bf4654ca3f3755903544c83f2754c9bf1754c09f16556a158249bf0792609f075198c70694409f06558e05858c048) (k 1843319 0x2928 0x4e237354) (k 3932245 0x40821 0xf9853751af1907513e09055)) (Q (w 143700 0xb241c0809) (k 1963095 0x6171a0a010908 0x1d425c43c2443e02352fe2340e7251640a415504c15442c1443ce1350280d0660118d0644d34705e45005c1f93f0594d3470561f93f0550038d0540ac0d0460918d0441f93f03944e0381f93f03544c030) (k 1134949 0x2d2a111c090810 0x24e15424c144055150540549d044) (k 3293512 0x432b21 0x62e238)) (Q (k 581753 0x501101e 0x14c055) (k 2764920 0xb08061a 0x2a1275652a1274756489f1755389f1655682705a4782704a) (v 1720380 73) (w 3813481 0x90832)) (Q (j 406885 10 0xac364730bf134) (k 2502708 0x60121 0x741af375741af275741af2556e0971554592707965897075) (k 1458245 0x8010e 0x2d23752d01552ce0752cc055) (w 3551333 0x72b4e)) (N (N (w 926053 0x13080e) (k 2749559 0x4010809 0xe40548505f993850663655e42855c626559e24416b9d18516a8d1650e12515405b0d13419c4f08b5de08919c4f0871581d0851a94706b5d80695d40671570d0655d2056099250545d003a5ce0385cc03604e0d034)) (K 1962055 0xa0402220621 0xe2915659e8bf489017994857f8c7469278b74653d23653ce2653cc1858c22f1652b09f0851f9bf065)) (Q (k 73832 0x6010809 0x811a706b811a7067811a705b811a7057) (k 2158711 0x29580607 0x472b7364182b7354472b71648dab70683f2370586b937050) (k 1003861 0x10a071c0908 0x254465252455250365511af26b511af267511af25b5b92f25707c1124a24a16524615524214423c13422212d2360695d13f06722c0655c93f057) (k 3227674 0x1101d 0x18b0d13a62c12a)) (Q (k 590709 0x1a05080110 0x126144) (k 2703400 0x5132b 0x85013465436244850131558500306585003055) (w 1655124 0x908) (k 3747925 0x4021 0x531272559f0131756b8970757a097055)) (Q (k 344388 0x402011a0e 0xac45502091375538af3552b09f2751f9b72557691f159720971551b2bf146798b70798d097075) (v 2441264 9) (k 1392964 0x5041c101e 0x2ac45508e3559292f24a0a3912489292f146) (k 3485748 0x11b1e 0x501a7255)) (N (N (k 868469 0x27080e 0x691f06a1ac068) (k 2827351 0x1a010809 0x59a46478b3f36a5a62444c1471350038d0541d11f035)) (K 1904761 0xa1506092b 0x3ae2543ac04c)) (Q (v 208952 76) (k 2310164 0x5c01094c 0x1d0274758801f3752a8272751f0271751f12707906897075) (k 1254501 0x2e09080110 0x91113545a92f34d2441545a92f14d268134) (w 3358809 0x62e)) (Q (k 721220 0x1107010908102b 0x4d112551282491d1a72470122451661595d1371571541555c9371472a9af0572a9af047) (k 2830709 0x3221 0x9f8b74554c9b73654c9b72654c837165) (k 1766501 0x2a01080910 0x5d82724a368144) (w 3883093 0x2b09)) (Q (w 475253 0x4f091e) (w 2572356 0x380821) (k 1459287 0x170501080e 0x2d82540b9911642d01347e2bf0660110d0642ec0387e23f0362cc034) (k 3547497 0x130821 0x6ec15465e144)) (N (N (k 4213 0xa0706010908 0x9e1167728456727e477278457095913650991135509b1134526c27526426525625508a9116522a1550829107b07f9107907e11077009110750879106b084910690839106704e1106521e05b21205920e05713805520a04b1fe0491f804702404507b1103a1ec02a) (k 3096709 0x5011c101e 0xa01af565a01a7265a012706956897065a012705a5ec0585781703a)) (K 1962075 0xa0821 0x3ec2342f8124))) (S (Q (w 49269 0x80e) (k 1962107 0xa0821 0x7d1912441c054) (w 1085545 0x90813) (v 3194936 56)) (Q (v 573496 80) (v 2629692 9) (w 1622356 0x4510011d) (k 3543099 0x1060821 0x7224651068538566e3653c02341bd8518572016507b1112471e08571c065)) (Q (k 225877 0x220124080e 0xa65850a4485090385068972850a018509c144050bf089a08970855db47056) (k 2326665 0xa011d36 0xc7193540c70926449e04c1b9a704549c044) (k 1356933 0x131a14050a 0x1483f364182b7344658a7024) (k 3444792 0x7092b 0xd50d45569e06569c055)) (N (N (k 791429 0xa1205010810 0x19e56553ab73651f8bf26519c1651921440eb3f05a) (k 2933575 0x1a010908 0x4c13f1450048d0541d11f0457a11f035)) (V 1884208 86)) (Q (k 164213 0xc0b291a0809 0x1523724a012091446492f13500419134182b704601089044) (k 2265192 0x1a0a0701085b 0x430144) (k 1229140 0x1c0a17010908 0x5a92713d7b80b131) (k 3092853 0x4090108 0x128216771a28557768a467128094570cb1d3650cb0d3551888527b1840527917d8527705b052751899d26b1859d26917e9d2670581d2651898d25b1858d25917e8d2570580d25562224b6102495f624716c2451a00516568015567c13465612d19b8507b19985079198050770958507519d8506b19c8506767605b67205766e04b66604966004725604565c03a)) (Q (w 700756 0x2a090810) (w 2797685 0x821) (k 1545591 0x1080910 0x34e264095112540ce911643281440579d1341bbc70660c2110641ca3f0460971d0442222f0360509d034) (v 3850568 62)) (Q (k 442437 0x1091e 0xe64750e43750de1750dc075) (k 2539860 0x20d3c21 0x580273756882727568827255689a7175689a7155689a7055) (w 1491284 0x17080110) (k 3547257 0xa03081321 0x5b2c7575101054855b2c74754c8a7285792b7275139a11856dc15416385144154a1124650a7085278a707516305048)) (N (N (k 966997 0x131a1c080e 0x1d21441b0134) (w 3063876 0x4059010908)) (K 1962071 0x2d261c23010908 0x1bbc75750e9a9565468bf479460b74755c0bf46920b474651bbc73753e23651bbc72753e0265a122f179a122f1758c22f1698c22f1653c41582f8128238bf0753de0691f8bf06582abf05a3dc058)) (Q (w 111189 0x1701080e) (k 2199657 0x2a092b10 0xde91254164244) (w 1159764 0x92b10) (k 3260501 0x3a010908 0x8801704a)) (Q (k 639018 0x261c1308 0x4a91f1594a91f1551d01714a4a81f065) (w 2732116 0x3a092b) (k 1664101 0x9010810 0x2403544f1371250979d124a192f025) (w 3780729 0x20950)) (Q (k 377221 0x220b 0x8b03f16408e14494097054) (k 2441273 0x2080a21 0x56a2f56556a2f48556a2f46556827265569a7185569a71656c89f085569a70654c20544c00444bc014) (k 1323893 0xa132a02010910 0x2611385228bf289658af2850ab911440a89112c170c70850a79102c) (k 3444857 0x10092b 0x34c2546be0546bc044)) (N (N (k 897397 0x8010e 0x1be1541bc144) (v 2986042 60)) (K 1941574 0x18291a28 0x18ab7264182b725418ab7164a211f15c6691f154)) (Q (k 225621 0x1201080b10 0x1801f585539b7485539b7385068a72855383718559097085) (k 2342980 0xa1d36 0x7a9a74752b027375938972755109717503097075) (v 1294384 51) (k 3388244 0x6224421 0x2e897475550b74591d0974551903f3554c8b72755112f2554c8b717529237155)) (Q (v 766008 82) (v 2867528 43) (w 1819220 0xa0821) (k 3879017 0x250506044921 0x3de4655eab726513c8916577c1545801445541241d0a706557e048)) (Q (w 500053 0x27050810) (z 2605176) (k 1552458 0x2605082e 0x4a8273554a81f13a591a7055) (k 3548261 0x230a072d1c0908 0x4c3475754c3475654c0474754c0474654c2c73794c2c7375511373695b8b736507c113485b2c7279460af275190c726920ac7265a29471754c2c71656641541688d1446ec13c6d812c5d0bf0750e8bf0695c8bf065)) (N (N (k 1032264 0x130a064e 0x5312745551017355760132555301f0755301f055) (k 3097733 0x1c121f0510011e 0x5392f3651f8bf2655f81545f41440e8bf06973897065)) (K 1962091 0x231081321 0x1bbc757501811485278b74751bbc73753fe2853fc23445a2f185a122f1753601242d9bf0851bbc7075))) (S (Q (k 8261 0xb262524010908 0x50d4750038d37501427500e1752a9af07b00c0792a9af077008075) (k 2097765 0x3b1a 0x472b7164408144) (w 1044601 0x90813) (k 3142517 0x1c010842 0x608154604134)) (Q (k 521333 0x1301091e 0x104134) (v 2629680 9) (k 1553493 0x1a1c2645010908 0x300144591a712d591a702d591a7021) (w 3674217 0x60952)) (Q (k 225669 0x131a050208010e 0x985650964850944650903652b0a72851fa3f26508a1650880896589708520b470694a8970651b34704a032038) (k 2363765 0x1a010836 0x4881346f01b056) (k 4215 0x5021301090811 0xb1117872c65872c45670ad114750ae914650af114552bc3852ba3752b43650aa112752a826502191185062111751881650861550a5910890ebcf08701d110850a7110791bbcf0770611107529c0690ebc70671840652960591b3cf0570740550a51104a0a21104829403a288038) (j 3407959 27 0x991af3643f22f3549912f1641522f0581522f050)) (Q (k 794712 0x55210 0x1812725556897055) (k 2876244 0x4a040821 0x2b097475208bf4554c8b72754c0bf25519b3f1792e8a71755841591d0a71550e93714a588148) (v 1843242 43) (w 3936361 0x130821)) (Q (k 123253 0xb1c24010809 0x4a154048144) (k 2228329 0x82110 0xcd1125405991244) (k 1134933 0x1a0a171c0809 0x2481545b9271355a81f0560108d054671a703d671a7031) (k 3285048 0x7422b 0xc31d3650c30d355)) (Q (k 663608 0x10131e 0x508a7155) (k 2752583 0xb0821 0x5682f5654782f4856489f1855389f16512c891584b21480322f0896c09f0850322f07a54a0780322f0692789f0655682705a152090584782704a548048) (k 1712215 0x451c 0xa31a73547c82f2542222f0482222f040) (k 3776629 0x483202010809 0x135092551789d16574a069a39b70671781d0657480594c11f05717019055)) (Q (k 226181 0x131a0d022208010e 0xca5650a4465084385538b73652b0af2851fabf2650c81650aa144798bf089a38970851b0c70694a897065) (k 2441278 0x6081a0e 0x1833f4851833f3851833f28520b472656c89f1856e0a71654cc1482833f085278b70654ca0344c80244bc014) (k 1324423 0x1a290a 0x2be2640af911741b8970781b8970681b8970481b8970441909703c1b8970381b89703419097030) (k 3547192 0x7212b 0x6ce3656cc3451ab91265138092456ca0656c8045)) (N (N (w 925785 0x5084b) (k 2986597 0x1c010908 0x62344062b72460e3a516405b8d1441668d1345994712d5cabf066882b7046a41bf03a)) (W 1966453 0x140821)) (Q (k 73770 0xb4b 0x60173755691f16a0601713a5681f055) (k 2158679 0x1c1705061a 0x549af36420abf3545492f1645412f064a4a37058a4a37050) (k 1110596 0xa0813 0x5a82f4655a82f455510173655e9271655b897155) (k 3204229 0x71c06011b1d 0x624154)) (Q (w 598340 0x1a091e) (k 2691412 0x26051b2b 0x918272559181f12a919a7055) (k 1646916 0x90810 0x25e3653042650979d1650c111065) (k 3743800 0x106040221 0x19bc75771523f4771758d45772e35514a8d2556e414572c07572a055728045)) (Q (k 316805 0xc0b 0x9e3645609713421803038) (v 2425416 54) (k 1369445 0x1c0413 0x5703f364878b7134870b7034) (k 3444798 0x51c1b1e 0x3f2b7265688a71651f0af0656aa0346a8024514014)) (N (N (k 4169 0x1090811 0x1e65771e24771de3751d82751ce1451c40751b60551a8045) (k 2945365 0x1a1c010908 0x78ab735a612b72564c13f1351a93712d010044)) (K 1904727 0x181a070629 0x6a2bf36418ab7264891a716869927068699270583f237050)) (Q (k 9335 0xd0c0b1c010809 0x62264016892540461445393713500e1345ca3f04603e0441f22f03e06c03c4a91f03906a0381f22f0364a91f035008034068030) (v 2297912 51) (k 1253733 0x2d2a08010910 0x26815424c1445e9a713522e044) (k 3330121 0x1110012108 0xcc9d4650cc0d4550589d3651f93f35766c26566824407d91016)) (Q (w 725588 0x92b10) (k 2826298 0x706040221 0x78b4757778b4747778b3f4570148934556c25556a175568055) (k 1765989 0x12a080910 0x368154) (k 3543127 0x90401070821 0x13c2178719c4f6871bc4f57713c095671df8547577e4650f68538515f0537557c3653da3551489d2751488d2651c8051894c93f1871ba051851d8051791cc051757601697301657201590ebc71576e815518c0d12819bcf08b1dd850892493f0871731d085243cf07b1de85079239470771421d07519bc706b77a0691f9470671420d0650ebc705b7760590ebc70571730d05577404a77204876e03a768038)) (Q (k 447605 0x1c01091e 0xe2134) (k 2564200 0x170607 0x252b7364539af354689a71648f89f15c0609f154) (k 1507701 0x3301091e 0xb691154) (k 3547481 0xc081321 0x510375655e8374855e8374655eab7365650a7285278a72651368913412c891244c8a70855eab7065)) (N (N (k 865655 0x2a0301080e 0x1e02641dc2541ca2341ba1341e80381dabf0361b8034) (k 55 0x704010908 0x1a4856771a49d57711c215671a48d4771a30546769237768c35711c093471968d2750bc9d2550bc8d24565a1750bc851652f213565407b64e0796440776280751870506b17f0506917a05067047050651871d05b17f1d05917a1d0570471d0551870d04b17f0d04917a0d0470470d04561c03b5fc0395e803711c035)) (W 2039909 0x821))) (S (Q (k 8263 0x26252401080e 0x1802758553a3748553a3738553837285539b7185539b70895909f085) (w 2134133 0x821) (w 1089640 0x701) (k 3138421 0x71b06011c0920 0x121a935560a2556121445c93f057)) (Q (v 565304 62) (k 2658372 0x705102b 0xa51a7455) (k 1544313 0x501101e 0x31c455318255) (k 3711081 0x95210 0x66a254)) (Q (k 275589 0x1020b 0x182b72586e8b712c) (k 2326663 0x1a291918 0xc5194640c5093744b11f15c2833f15412611078498068a093f05c3f2bf0580312f054a093f050) (k 1323097 0x21a0805130e 0x191c756529a485191c746502211285538b7265298154032124658a70854a8a7065) (k 3444790 0x2d0705102b 0x2a8375753f2b73753f2b72753f2b7265a59a7175681a7165160af0753f2b70691f0af0653f22f02a698028)) (Q (k 819540 0x501082b10 0x1811f3551f8b72550eab7146) (k 2921061 0x3e08211d 0xdea51540590d14408e8d054) (k 4453 0x16150201140908 0xed056773b44770e8853750cf113650e6053452e02792bc27726c275068112670fe2490be24700f092453a21753981650cf191450b8050790af0507709b0507503f8506902f8506700f2106506819047) (k 3543621 0x10604021a09 0x1791d577171994771718d4571100537568035541e3451c6052791bf0527708a9927577e2576f82471a009175110251551078914559813476212d1df890771c6250591bf2505708a8d0551be090471d88903a)) (Q (w 172612 0x260821) (v 2265144 87) (k 1004117 0x111c10010908 0x262465260455095113655e9af26b5e9af2675e9af25b5b91f25707d9124a25c16525815523c13422612d0541d065742b7057) (k 3318324 0x7011e42 0x65803a)) (Q (k 684405 0x2a01080910 0x15a154158144) (k 2752601 0x40821 0xd88537555a075558055) (k 1736774 0x1c171f1a 0x5883f2647c22f164) (v 3842120 62)) (Q (k 227207 0xb020c14 0xd22740ae2540c016407e1442b0a713465897078a389706465897048658970446589703865897034) (k 2523253 0x39010908 0x6c91f05a) (k 1458773 0x80110 0x2dc4552d8155) (k 3547241 0x1c0a090813 0x4d2c75754d2c75654d2c74754d2c7465792b72755b8af2654d2471656d8154662144636124460a707515947065)) (N (N (k 947317 0x1c1701080e 0xa6023036) (k 3055672 0x3d01 0x7f13f3546409716453897044)) (K 2007429 0x58060123 0x83ab73649fab73547d03f344)) (Q (k 8313 0x1080e 0xe8937503a25500e09075038055) (k 2203688 0x1b2b 0x8501314585003045) (k 1134697 0x2a092b10 0x23a254238244) (k 3252312 0x261c1308 0x5391f1595391f155a681312a4609f0654a827055)) (Q (w 627028 0x9080110) (k 2629753 0x92b10 0x1119136443a3542363440de1126433225416224453c06453a054538044) (k 1663300 0x11010908102b 0x8b1bf3470561d2551f9372473341595d137157093951555c93714792a2f13792a37057a31270479292f027) (k 3776581 0x2c1306010809 0xfd053751770d15573a0794c91f077170190757380595a9b70571768d055)) (Q (k 345445 0xc0b 0xac364) (w 2465877 0x821) (k 1417573 0x1a1c05040b 0x1a037164092144568a7134190bf03c7b81b030) (v 3510348 73)) (N (N (k 864341 0x1080910 0x1c24751c03751ba1751b8075) (k 2990200 0xb1a06080109 0x12f3750012f3650012f2750012f2655a9a71794c89f175681a71696409f165)) (V 1941552 58)) (Q (k 237640 0x2064e 0x69af455210133556589707570897055) (v 2326584 54) (k 1270869 0x1a294514010908 0x5a92f34d5a92f14d270134) (k 3330139 0x44060504011d21 0x2e8b7485550bf4691d0b746567a354190472656782344c8bf1855122f1654c8bf085291bf065)) (Q (k 582775 0xa12261a010809 0x16e2545092f1350141342aa2f03e17c03c5691f03917a0382aa2f0365691f035008034178030) (k 2860132 0x291a 0xa7097234) (k 1810502 0x2c31023021 0x4e037375220af3654e2371754e2371654e2370694d8af065) (k 3879001 0x2d1c07010908 0x1bbc75757785651bbc74755824651bbc7375792b7279792b72755eab72695b8af26513d091653dc1440eb3f125210124238bf075290bf0691f8bf0651d09f016)) (Q (w 499801 0x90813) (k 2441353 0xa070821 0xea112644fe0643b80584fc04c569a70454f8044) (k 1544309 0x1c10010908 0x3084653064555922f3573022652fe255591a706b2fc069591a70670509d065591a705b591a70572fa04a2f802a) (k 3547529 0x130821 0xf185144)) (N (N (k 1008485 0x130a29092e 0x1f2144) (k 3097477 0xa1205080110 0x4d347565508973651f8bf2654d2c71655f81540eb3f05a)) (W 2064505 0xa0821))) (S (Q (k 12661 0xb262524090801 0x121540101442a92712d) (k 2098021 0x293b06051a 0x8dab726858827164182b71544081447d0bf13c7d0bf12c) (k 1003607 0x7012d051c1008 0x5a82f5755a82f5655e82f4755102f3755122f2755122f1795122f1755122f1695b8af1655a82715a13a1285122f0755122f0695b8af0655a82705a210058) (w 3170393 0x60952)) (Q (k 443253 0x1a130501080f 0x1064750f22750e62551121751101555c2c70775c2bf057) (w 2646101 0x92b) (k 1593432 0x55210 0x9aab73555689f055) (w 3694681 0x90832)) (Q (v 282964 10) (v 2383936 21) (w 1335620 0x910) (k 3432496 0x14336 0x690075)) (Q (k 804197 0x526 0x18c354) (k 2904152 0x3b3221 0x208a745564a373652609f065) (k 1843573 0x29010a0908 0x2b11155012a1134a792f12d05a2f036) (k 3956821 0x2c0a0821 0x790354)) (Q (k 124021 0x240b010809 0x4a1345a23703a) (v 2248760 22) (w 1200468 0x2d1c0810) (k 3092601 0x704090810011d 0x126a1677126894570c59d3650c58d3550c58527531624519485079194050751949d0691941d0651948d0591940d05565204965004562a016)) (Q (k 581973 0x90810 0x15e47515c375142275156175150075) (w 2777173 0x821) (k 1712485 0x1b1c090810 0x32a1440569d1341ca3704609395044) (k 3543115 0x10622040221 0x19c4f68717119587192cf5677644650fe853856763653d4355136092557622445662341bc051857601656e61551508912475c085754065750055)) (Q (k 226437 0xc0a08010e 0xc45850bc5650a646502111385538973652b0af2851fabf2650d21858b1471650d0069708970651b34705a) (k 2514964 0x1a0f 0xa801305a) (w 1462389 0xe011e) (k 3552101 0x29212e 0x1a121144)) (N (N (k 864581 0x50117080e 0x1d64751d43751cc2751d01754d347077) (w 3035192 0x92b)) (K 1987173 0x6221a 0x8b80315c3d01446009f134)) (Q (k 74325 0xb1a010908 0x5692726a0601724a5691f12d5681f02d) (k 2158965 0x191a0908 0x472b725640813508f99134430058282b704e2b11f049282b70462b11f04500499044) (k 1139012 0x82a0910 0x230244) (w 3236152 0x212b)) (Q (k 581717 0x1090810 0x4c9d47504c9537504c91275132175130075) (k 2711620 0x3a092b 0x4a81f02a) (k 1663046 0x11262b 0x1c0af36592a2f2455d0b7165941a7155a18af065808a7055) (k 3748693 0x4021 0x511273556c8af2751ea37255a8a3f175a8a3715510d8d144)) (Q (k 344453 0x20c 0xb01540801442b0971348d097054) (k 2449448 0x2721 0xa9013375182b7275650af075518a7055) (k 1392980 0x13051c0810 0x7313f355200b7055) (k 3498024 0x62152 0x1a10d244)) (N (N (k 868725 0x1080e 0x1b0144) (k 2827639 0x1a0801091d 0x59c46478b4736a4c93f23509a852340e0251645a814404ca50542611f035)) (W 1921620 0xa092b)) (Q (k 4151 0xd020c0501080e 0xd67870d45870ce4850cc4550c63850be3750b83550a828509a25508618507c17507a155074085072075070055) (k 2310228 0x104c 0x1fa374751fa373751f83727574097175a0097075) (k 1270101 0x1a1418010908 0x2701541911f03d1911f031) (k 3330123 0x260821 0x67035407d91124)) (Q (k 745813 0xa1201261a0809 0x5091f1350048d13427a2f12d) (k 2826311 0x130a06050821 0x6133f5652b0b74851fb3f4654c2473655783544c0472654c89f1854c1c71655740896509f0854d1c70692789f065572058570048) (k 1794372 0x1b090810 0x26836536826509a1d1650da11065) (k 3878970 0x23092b 0x2434747519b3f4652434737519b3f3657912f2797912f2755e12f2695e12f26563223824347179238bf17519b3f1691f8bf16519abf14a7701485d0bf0755c8bf065)) (Q (w 483668 0x29091e) (w 2572388 0x380821) (k 1459319 0x1801091e 0x2e22540b8911642f0038a0a3f0362ce034) (k 3547509 0x130a060821 0x4c2c75750f3054854c2c74754c047375451af289650a7285792b7279278a72754c24724a4c247175154a112c4c8a70852393f075)) (N (N (w 1007717 0x130a29092e) (k 3096917 0xa170501101d 0x5382f5856d81f485509af385a00a72855082f18506897085)) (K 1962087 0x230080621 0x1bbc7575228bf489017914857f8c7479278b74751bbc73751bbc7275451af185a122f175360128170c7085239bf075))) (S (Q (w 57668 0x1c080e) (k 1962309 0x2010a061a0809 0xe3914550449137903491377018993751da35919c35716e35541827940e277094992753e225742e17542c1550ec111440aa1350581343d812d42a0774280594260570918d0554200461b347037) (k 1003611 0x1c0a090813 0x5a82f5755a82f5655e82f4755102f3755122f2652282542262442222345122f1755b8af16513a1245122f0755b8af065220058) (w 3203205 0x1c1201421e)) (Q (k 581703 0x240b2501091e 0x1d02f5856d8274852a82f3855082f285509af185509af0890689f085) (k 2678820 0x111c1e 0x1f0a7055) (k 1544517 0x126250908 0xc88d4752d83792b63772583753182793122772fe27532217532014409c1350b60d0790ad8d0770960d0750270d0465db47037) (k 3723397 0x480821 0x10705144)) (Q (v 320629 10) (v 2412620 9) (v 1368152 43) (w 3461221 0x92b)) (N (N (k 841061 0xb26 0x194364588bf134) (k 2826581 0x11a040809 0x5d19375016893555962794c93f277094052754c14725756c24a5a81755a61550df2514405a0d13419bc707b19bc70771a93f05b5a40575a20460908d0445a003a)) (V 1892416 9)) (Q (w 188503 0x1f1c) (k 1963639 0x33022a0a010908 0x29912550139125440a23509d852340c8a11640759115c10b211443fe13d3f813c074210681da3f05e46005c981c70591da3f056981c7055005210546d22f03e3f603c171c70396d22f036171c703500ba1034) (k 1237332 0x2d0110 0x234144) (w 3334469 0x260821)) (Q (k 685173 0x9080110 0x15a1341541242a9af036) (v 2809916 25) (k 1761397 0x21001062a0809 0x36a4650522f377366265364079051a707700ba1075362069051a70670509d06536002a) (k 3859284 0x483221 0x4ca374657d13f455a981b2652609f1654409f155)) (Q (k 446837 0x1091e 0xe21540e0144) (k 2441302 0x3805070b0821 0x18b3f5853585654983f4894983f48549abf38542035449abf285102a52651b34724549abf185640af1654da1584e2069750af06549a3702a4e0028) (k 1458789 0x10910 0x1121075) (k 3547273 0x29090813 0x229bf5856e0565229bf48557446513889365450af2855b8af2651008514407e99124718a70856b93f065)) (N (N (k 865141 0x1c01090811 0x1d63551c22651b42551e01656db3f0677fac7057) (k 3035273 0x3f0109081d 0xe225264aa1a70665e206406019048aa1a70465e00449e897016)) (K 2019433 0x250559 0x549af164539af1547d037144)) (Q (k 122997 0x1a1c0b24010809 0x42144a091f04a73817032040030) (k 2199909 0x111b1c2a090810 0xca91154056911440569505404d91044) (k 1172293 0x1a1c260908 0x4f92714d1a12f135) (w 3260521 0x60952)) (Q (k 639065 0x10809 0x56897016) (k 39 0x604020109 0x172896775ca4775c84675b237716c193675b0347159092750d7252455641750d705165540075047190650470d045004035) (k 1696117 0x251a010b0908 0x589bf0460968d044340030) (k 3776597 0x23010809 0xfc8537513589255519af07b742079519af0771781d075519af05b740059519af0571768d055)) (Q (k 226165 0x22011e0e 0xc45850b4485096385068af2850c01855f097085) (u 2482280) (k 1433957 0x1a0a 0x2c01641909703c19097030) (w 3526740 0x13092b)) (N (N (w 905556 0x81c0910) (k 2986089 0x3d010809 0xe52516405e8d048579a70465c004475097016)) (K 4469 0x20a06090108 0x45e67745c56745247744a4570d1113650e1113550e8a9345043912790339127701711275077912690689126705c912651d825919a25716c2551082490c62470140924544016543215541e14541a07b41207940007709b050753fa06b3f00693ee06735e0653ea05b3e40593da0572f60553d404b3ca0473c003a)) (Q (k 254341 0x20b14 0x82164080144) (k 2326590 0x19011e36 0x2803f5852833f4852833f3852833f2854b09f1852833f0851201103448002411a99014) (k 1004663 0x1a290a18010908 0x26e25409b911640322f03e1911f03d20603c1b91f0392820380322f0361b91f035002190341911f031280030) (k 3400535 0x1c1b2a090810 0x5d1372350901d2344c13f14524014404d910541a91f0451991f035)) (Q (k 583031 0x2a01080910 0x1742641702541561441321342a82f0461500441800382aa2f036130034) (v 2875464 76) (v 1826858 43) (k 3880037 0x54a040821 0x19bc75853e25654c8bf3854c0c736519bc72892e8af2857782691d0af26519b3f25a76c25819bc718510a89165586154110a51447d13f12d77c12c)) (Q (k 442981 0x91e 0x1064750fc275102175100075) (w 2601060 0x380821) (k 1552981 0x251a1c010908 0x4a92725a300154aa9271454a91f12d5022f056) (k 3543097 0x90601070821 0x13a2167714d9d5671ac9947714b0d457718365714355104852751648526566625516e1107971207770c0751a69106970a0651738d05970805770205512d0904970004507b11016)) (N (N (k 1003593 0x2706010809 0x2083752060790322f0772040752020590322f057200055026016) (k 3137605 0x106091d 0x60a475606375602175600075)) (K 2085509 0x70232 0xab8b7154459a7134ab0130385d91f034))))
abbrev t66:=cp (t85) g23
theorem s99 : d4 f4 p8 t66.word:=n4 t66 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t65:=cp (z23) f71
theorem s98 : d4 f4 p8 t65.word:=n4 t65 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t64:=cp (cp (t87) r40) f69
theorem s97 : d4 f4 p8 t64.word:=n4 t64 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t63:=cp (cp (e89) t84) r37
theorem s96 : d4 f4 p8 t63.word:=n4 t63 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t62:=cp (z57) e23
theorem s95 : d4 f4 p8 t62.word:=n4 t62 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t61:=cp (cp (cp (cp (e89) z23) t87) z57) t86
theorem s94 : d4 f4 p8 t61.word:=n4 t61 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t60:=cp (cp (t87) r39) t84
theorem s93 : d4 f4 p8 t60.word:=n4 t60 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t59:=cp (cp (cp (z23) e23) z57) t85
theorem s92 : d4 f4 p8 t59.word:=n4 t59 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev t58:=cp (cp (cp (z57) t85) z23) e23
theorem s91 : d4 f4 p8 t58.word:=n4 t58 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e74:=cp (cp (cp (cp (t86) e89) r40) r38) r37
theorem s29 : d4 f4 p8 e74.word:=n4 e74 (by unfold z4; decide +kernel) (by decide +kernel)
abbrev e73:=cp (cp (t86) r39) r38
theorem s28 : d4 f4 p8 e73.word:=n4 e73 (by unfold z4; decide +kernel) (by decide +kernel)
def g99 : List (z0 -> z0):=[t66.word,t65.word,t64.word,t63.word,t62.word,t61.word,t60.word,t59.word,t58.word,e74.word,e73.word]
abbrev d35:=f9 g99
theorem s27 : ∀ i,d4 f4 p8 (d35 i):=by
 apply t7
 intro f hf
 simp only [g99,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
 · exact s99
 · exact s98
 · exact s97
 · exact s96
 · exact s95
 · exact s94
 · exact s93
 · exact s92
 · exact s91
 · exact s29
 · exact s28
def u4 : Nat -> Bool:=t2 z9 f4 p8 (Nat.sub (Nat.shiftLeft 1 g82.length) 1) d35 973 12 t57 r12 10 d78 7
def f58 : Nat -> Nat -> Bool:=t9 z9 f4 p8 (Nat.sub (Nat.shiftLeft 1 g82.length) 1) d35 973 12 t57 r12 10 d78 7
theorem z75 (s n : Nat) (h : f58 s n = true) : ac u4 s n:=w6 h
theorem a0 : ac u4 0 80:=z75 0 80 (by decide +kernel)
theorem a1 : ac u4 80 80:=z75 80 80 (by decide +kernel)
theorem a2 : ac u4 160 80:=z75 160 80 (by decide +kernel)
theorem a3 : ac u4 240 80:=z75 240 80 (by decide +kernel)
theorem a4 : ac u4 320 80:=z75 320 80 (by decide +kernel)
theorem a5 : ac u4 400 80:=z75 400 80 (by decide +kernel)
theorem a6 : ac u4 480 80:=z75 480 80 (by decide +kernel)
theorem a7 : ac u4 560 80:=z75 560 80 (by decide +kernel)
theorem a8 : ac u4 640 80:=z75 640 80 (by decide +kernel)
theorem a9 : ac u4 720 80:=z75 720 80 (by decide +kernel)
theorem a10 : ac u4 800 80:=z75 800 80 (by decide +kernel)
theorem a11 : ac u4 880 80:=z75 880 80 (by decide +kernel)
theorem a12 : ac u4 960 13:=z75 960 13 (by decide +kernel)
theorem r88 : ac u4 0 973:=(tm 0 480 493 (tm 0 240 240 (tm 0 80 160 a0 (tm 80 80 80 a1 a2)) (tm 240 80 160 a3 (tm 320 80 80 a4 a5))) (tm 480 240 253 (tm 480 80 160 a6 (tm 560 80 80 a7 a8)) (tm 720 160 93 (tm 720 80 80 a9 a10) (tm 880 80 13 a11 a12))))
theorem r86 : s0 f4 g2 p8 13 :=
 k8 (pairs:=g82) (sym:=d35) (ncuts:=94) (c40:=t57) (dag:=r12) (p10:=10) (f99:=7) (count:=973) (by decide +kernel) (by decide +kernel) s27 r87 e75 r88 (by decide +kernel)
def f94 : t3:=⟨f4,g2,p8,13,r86⟩
def z12 : z0:=0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
def z28 : z0:=0xffff0000ffff0000ffff0000fffe0000fffe0000fffe0000fffc0000eea0
def c4 : List z0:=mkR z12 [v0,v1,v2,v3,v5,v6,v7]
theorem r74 : ∀ a ∈ c4,d6 z12 z28 c4 a :=
 g4 (ps:=[1029,2058,261,265,546,321,385]) (by decide +kernel)
def g78 : List (r8 × r8):=t6 128 0x23010e080e040e020d080d040d010b080b020b01070407020701c000a000880084008200810048004400420041002800240022000a0009000500c060a060a021880c840c840682068203812181034860480c4460440c440642604206420341604121410328602821280c24602421240c240622602221220622030a0c0a060a030921090c09030521050c05060503e060a1218c0c86068303686064606260616061214c0c460643032c0c292126062521232123030e0c0e060d0c0b0307060703c080c040a080a02088808808848084048280820281808101484048084440440442404202414041012820280824202404222022020a080a020908090105040501
def t40 : List g3:=z96 c4 [(0x8ff822180601c000fe9195cf0030300f,0x824800010e02d229b29095c500101005),(0xf1f84460180e007f003232f700c0c0f0,0x109000003a16409b2630325700404050),(0x7e388888607007801e646b3b03030303,0x24200000f0b409964c606a3a01010102),(0x7fc1113081803807e0484c3c0c0c0c3c,0x49000000c0a009044840482804040428),(0x800201c300003ff8018f8fc030000fc0,0x70549b660918f858010000a80),(0x41e0401ffc000010ff000c00ff000,0x601492440010f0000400aa000),(0x7e007fe00000001f00000fff00000,0xaaa00000)]
def d70 : g5 e6:=(S (mc c4 (dm 170) 7) (mc c4 (dm 110) 6) (mc c4 (dm 231) 10) (mc c4 (dm 42) 4) (mc c4 (dm 175) 10) (mc c4 (dm 164) 4) (mc c4 (dm 207) 10) E (mc c4 (dm 197) 7) (mc c4 (dm 109) 6) (mc c4 (dm 111) 9) E (mc c4 (dm 2621675) 10) (mc c4 (dm 201) 7) (mc c4 (dm 236) 6) E)
theorem e46 : ∀ ci < 13,t8 z12 c4 z28 (g6 ⟨0,0,[]⟩ 4 d70 ci) :=
 d8 [d90,r22,r25,r29,r26,f19,r30,g88] [0x1c50c1,0x1c6080,0x401c5053,0x3080f83040,0x401c6a0a,0xc01a8688,0x100f80688,0x1401c6a1a,0x1801a8688,0x1800d0d40,0x1c0007142,0x1c60c0,0x1c00050c1] rfl (by decide +kernel)
def s76 : g5 g8:=(T (N (k 0 0x7060504030201 0x30516700c067002017) (w 24633 0x20d)) (W 4217 0x60c0b) (W 4213 0x90a080201) (K 103 0x90607050201 0xa13501003900e037004035) (K 23 0x8060201 0x28527500a175008079006077004075) (W 4469 0x809060102) (W 4215 0x6090a0c0b) (W 24631 0x80a020d))
abbrev t41:=cp (cp (e89) t84) f70
theorem s75 : d4 z12 z28 t41.word:=n4 t41 (by unfold z4; decide +kernel) (by decide +kernel)
def g96 : List (z0 -> z0):=[t41.word]
abbrev d29:=f9 g96
theorem t93 : ∀ i,d4 z12 z28 (d29 i):=by
 apply t7
 intro f hf
 simp only [g96,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl
 · exact s75
def t42 : Nat -> Bool:=t2 z9 z12 z28 (Nat.sub (Nat.shiftLeft 1 g78.length) 1) d29 9 11 t40 s76 4 d70 4
def f52 : Nat -> Nat -> Bool:=t9 z9 z12 z28 (Nat.sub (Nat.shiftLeft 1 g78.length) 1) d29 9 11 t40 s76 4 d70 4
theorem f79 (s n : Nat) (h : f52 s n = true) : ac t42 s n:=w6 h
theorem q49 : ac t42 0 9:=f79 0 9 (by decide +kernel)
theorem r75 : ac t42 0 9:=q49
theorem r73 : s0 z12 c4 z28 12 :=
 k8 (pairs:=g78) (sym:=d29) (ncuts:=13) (c40:=t40) (dag:=s76) (p10:=4) (f99:=4) (count:=9) (by decide +kernel) (by decide +kernel) t93 r74 e46 r75 (by decide +kernel)
def f91 : t3:=⟨z12,c4,z28,12,r73⟩
def g46 : z0:=0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def d67 : z0:=0xff00ff00ff00ff00ff00ff00ff00fe00ff00fe00ff00fe00fe00fc00fe00a0
def d26 : List z0:=mkR g46 [v0,v1,v2,v4,v5,v6,v7]
theorem r68 : ∀ a ∈ d26,d6 g46 d67 d26 a :=
 g4 (ps:=[1029,4114,261,273,546,321,385]) (by decide +kernel)
theorem r67 : s0 g46 d26 d67 12 :=
 m7 (dom:=0x33003300330033003300330033003300330033003300330033003300330033) 16433280 t81 r68 (by decide +kernel) (by decide +kernel)
def f89 : t3:=⟨g46,d26,d67,12,r67⟩
def z26 : z0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def z46 : z0:=0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0e0f0f0f0e0f0f0f0e0f0e0f0c0e0e0e00
def y6 : List z0:=mkR z26 [v0,v1,v3,v4,v5,v6,v7]
theorem r65 : ∀ a ∈ y6,d6 z26 z46 y6 a :=
 g4 (ps:=[2057,2058,265,273,546,321,385]) (by decide +kernel)
def g76 : List (r8 × r8):=t6 128 0x2320230223011a101a081a021910190819011310130213010b080b020b01c000a0009000880082008100500048004200410028002200120011000a000900c060a060a030a02190309018881882038121810350605030501848604818426042034160412141032860283028212818226022302221220312301218120311301121111811030a180a03092109180903e060b030a1219818830370607030686062606160612158184303383038183230313031212921232123031a18191813030b03c080c040a080a0209080901088808808828082028180810150405010484048084240420241404101282028082220220212101202111011010a080a0209080901
def t35 : List g3:=z96 y6 [(0xe3fe088a0180e003ce50d1f700303033,0x20920000238164655a5050f300101011),(0xfc7e1134020301fc3011123b00c0c3cc,0x44240000028120245210101300404144),(0x1f8e2246040c1e003e222c4d03030c0f,0x90800000c140208a420240c0101040a),(0x1ff044181870001fc0ac2f8e0c0c00f0,0x124000005c340a9aa4a42f0c040400a0),(0xe0008060e0001fe001cfcff030000f00,0x80000001f16addd309cfcbe010000a00),(0x10781007fe000010ff000c00ff000,0x1804a9100010b8000400aa000),(0x1f801ff80000001f00000fff00000,0xaaa00000)]
def d66 : g5 e6:=(S (mc y6 (dm 170) 7) (mc y6 (dm 202) 7) (mc y6 (dm 187) 10) E (mc y6 (dm 2621683) 10) E (mc y6 (dm 235) 10) E (mc y6 (dm 209) 7) E (mc y6 (dm 123) 9) E (mc y6 (dm 2883833) 10) E (mc y6 (dm 250) 10) E)
theorem e44 : ∀ ci < 9,t8 z26 y6 z46 (g6 ⟨0,0,[]⟩ 4 d66 ci) :=
 d8 [d90,r25,r22,r27,r26] [0x1c50c1,0x1c6100,0x3040f84040,0x13040f840c0,0x801c3941,0xc01ac608,0x100ec0d41,0x100e40d63,0x1c60c1] rfl (by decide +kernel)
def s72 : g5 g8:=(N (k 0 0x807060504030201 0x2467) (w 1127 0x6050902))
def g94 : List (z0 -> z0):=[]
abbrev d25:=f9 g94
theorem t91 : ∀ i,d4 z26 z46 (d25 i):=by
 apply t7
 intro f hf
 simp only [g94,List.mem_cons,List.not_mem_nil,or_false] at hf
def t36 : Nat -> Bool:=t2 z9 z26 z46 (Nat.sub (Nat.shiftLeft 1 g76.length) 1) d25 2 11 t35 s72 1 d66 4
def f50 : Nat -> Nat -> Bool:=t9 z9 z26 z46 (Nat.sub (Nat.shiftLeft 1 g76.length) 1) d25 2 11 t35 s72 1 d66 4
theorem f77 (s n : Nat) (h : f50 s n = true) : ac t36 s n:=w6 h
theorem q50 : ac t36 0 2:=f77 0 2 (by decide +kernel)
theorem r66 : ac t36 0 2:=q50
theorem r64 : s0 z26 y6 z46 12 :=
 k8 (pairs:=g76) (sym:=d25) (ncuts:=9) (c40:=t35) (dag:=s72) (p10:=1) (f99:=4) (count:=2) (by decide +kernel) (by decide +kernel) t91 r65 e44 r66 (by decide +kernel)
def f88 : t3:=⟨z26,y6,z46,12,r64⟩
def z25 : z0:=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def z10 : z0:=0xfffffffffffffffffffffffffffffffefffffffefffffffefffefffcfefeeea0
def z7 : List z0:=[v0,v1,v2,v3,v4,v5,v6,v7]
theorem r62 : ∀ a ∈ z7,d6 z25 z10 z7 a :=
 g4 (ps:=[1029,2058,261,265,273,546,321,385]) (by decide +kernel)
def g75 : List (r8 × r8):=t6 128 0x420642034160412141032860283028212818280c246024302421240c24062260223022212206220314301418140c1406123012181206120311301121111811030a180a0c0a060a0309210918090c09030521050c05060503e060b030a12198188c0c86068303706070306860646062606160612158184c0c460643033830381834303230313031212c0c292126062521232123031c181c0c1a181918160613030e0c0e060d0c0b0307060703c080c040a080a020908090108880880884808404828082028180810150405010484048084440440442404202414041012820280824202404222022021410140412101202111011010a080a020908090105040501
def t33 : List g3:=z96 z7 [(0x3800000f0ff220c435c53c00300c00cf,0x590850151992204415c1140010040045),(0xc001f0f0f000610c42cbdc00c0303330,0xc80231313130600c02435c0040101110),(0x3e0f0000f0c2188b32ec0300c0cc03,0x804623206260c0180a12e80100404402),(0x7c00000ff0184330c3cf00c0303003c,0xc40642c6418031083ca00401010028),(0xfff00051823f03f00300c000fc0,0x2908cca84050823e02c001004000a80),(0x7fff000000e1fc3ffc000c00003f000,0x3739c88c088e1fc2f58000400002a000),(0xf800000000081ffc000003000ffc0000,0x2421000000081780000001000aa80000),(0xfe000000003fff0000000,0x2aaa0000000)]
def d65 : g5 e6:=(S (T (mc z7 (dm 213) 10) (mc z7 (dm 120) 4) (mc z7 (dm 164) 4) (mc z7 (dm 69) 4) (mc z7 (dm 125) 9) (mc z7 (dm 2621547) 7) (mc z7 (dm 1704062) 8) (mc z7 (dm 93) 8)) (T (mc z7 (dm 242) 8) (mc z7 (dm 73) 4) (mc z7 (dm 249) 10) (mc z7 (dm 99) 4) (mc z7 (dm 1114351) 11) (mc z7 (dm 246) 9) (mc z7 (dm 201) 7) E) (T (mc z7 (dm 251) 12) (mc z7 (dm 84) 4) (mc z7 (dm 236) 6) (mc z7 (dm 1114158) 4) (mc z7 (dm 233) 8) (mc z7 (dm 103) 6) (mc z7 (dm 1114239) 10) (mc z7 (dm 196) 4)) (T (mc z7 (dm 202) 7) (mc z7 (dm 117) 8) (mc z7 (dm 124) 6) (mc z7 (dm 2293886) 6) (mc z7 (dm 245) 11) (mc z7 (dm 8273) 4) (mc z7 (dm 1114350) 8) E) (T (mc z7 (dm 127) 12) (mc z7 (dm 200) 4) (mc z7 (dm 238) 9) (mc z7 (dm 1114222) 5) (mc z7 (dm 95) 10) (mc z7 (dm 243) 10) (mc z7 (dm 2883710) 8) (mc z7 (dm 116) 5)) (T (mc z7 (dm 170) 7) (mc z7 (dm 1114223) 8) (mc z7 (dm 2621567) 10) (mc z7 (dm 1704047) 7) (mc z7 (dm 111) 9) (mc z7 (dm 78) 5) (mc z7 (dm 2621563) 8) E) (T (mc z7 (dm 252) 10) (mc z7 (dm 109) 6) (mc z7 (dm 110) 6) (mc z7 (dm 226) 5) (mc z7 (dm 237) 9) (mc z7 (dm 162) 4) (mc z7 (dm 85) 7) (mc z7 (dm 1703982) 4)) (T (mc z7 (dm 126) 9) (mc z7 (dm 218) 8) (mc z7 (dm 234) 8) (mc z7 (dm 1704174) 8) (mc z7 (dm 119) 9) (mc z7 (dm 2883838) 11) (mc z7 (dm 168) 4) E) (T (mc z7 (dm 191) 13) (mc z7 (dm 1114286) 7) (mc z7 (dm 231) 10) (mc z7 (dm 524523) 8) (mc z7 (dm 123) 9) (mc z7 (dm 1704063) 10) (mc z7 (dm 74) 4) (mc z7 (dm 253) 12)) (T (mc z7 (dm 1704190) 11) (mc z7 (dm 106) 5) (mc z7 (dm 94) 7) (mc z7 (dm 227) 7) (mc z7 (dm 235) 10) (mc z7 (dm 244) 8) (mc z7 (dm 2883705) 7) E) (T (mc z7 (dm 254) 12) (mc z7 (dm 42) 4) (mc z7 (dm 206) 8) (mc z7 (dm 524503) 10) (mc z7 (dm 248) 7) (mc z7 (dm 230) 6) (mc z7 (dm 121) 7) (mc z7 (dm 1114319) 10)) (T (mc z7 (dm 1704158) 10) (mc z7 (dm 82) 4) (mc z7 (dm 2883706) 7) (mc z7 (dm 46) 5) (mc z7 (dm 122) 7) (mc z7 (dm 2883711) 10) (mc z7 (dm 232) 5) E) (T (mc z7 (dm 239) 12) (mc z7 (dm 1114238) 7) (mc z7 (dm 118) 6) (mc z7 (dm 524399) 6) (mc z7 (dm 250) 10) (mc z7 (dm 2293887) 10) (mc z7 (dm 1704030) 7) (mc z7 (dm 101) 5)) (T (mc z7 (dm 2621675) 10) (mc z7 (dm 115) 7) (mc z7 (dm 222) 10) (mc z7 (dm 71) 5) (mc z7 (dm 210) 7) (mc z7 (dm 2621551) 8) (mc z7 (dm 2883707) 8) E) (T (mc z7 (dm 2883834) 10) (mc z7 (dm 107) 7) (mc z7 (dm 2621679) 11) (mc z7 (dm 1704046) 5) (mc z7 (dm 524415) 10) (mc z7 (dm 212) 7) (mc z7 (dm 105) 5) (mc z7 (dm 194) 4)) (T (mc z7 (dm 2883833) 10) (mc z7 (dm 2621555) 7) (mc z7 (dm 114) 5) (mc z7 (dm 174) 8) (mc z7 (dm 221) 11) (mc z7 (dm 1114191) 7) (mc z7 (dm 2883832) 7) E))
theorem e43 : ∀ ci < 120,t8 z25 z7 z10 (g6 ⟨0,0,[]⟩ 7 d65 ci) :=
 d8 [r25,f94,f95,f91,f88,r22,t12,f93,d90,r29,f96,r27,r26,t11,f92,f90,g88,r30,f19,f24,r23,r24,t76,r28,e18,t13,f25,f89] [0xf84080,0x40e2c688,0x801ac688,0xc0fa8688,0x100fac608,0xc0e50d63,0x1401c6b1a,0x13000f840c1,0x180e08d60,0x1a1c0e811ac,0x2001c50c1,0x3000f83040,0x2001c60c1,0xa000f84081,0x240050d63,0x13000f840c0,0x2801a809c,0x2c01ac608,0x140184688,0x300e40d63,0x180e18d40,0x3401c0d63,0x380ed0d40,0x19140006b1a,0x119c0ec11a8,0x300ec0d41,0x2401a8688,0x2001c6101,0x3c0fac080,0x340040d63,0x2801ac088,0x1c0f8011a,0x400007142,0x1401c6a0a,0x380fa8688,0x440088d60,0x4801c6a1a,0x180e30688,0x4401a8688,0x131c0f800d1,0x4c0fa801c,0x3401808d1,0x1b300c008d1,0x300f808d1,0x500006b1a,0x132001840c1,0x540fa8608,0x580008d60,0x1e180408d60,0x4000060c1,0x17180c20688,0xa200184081,0x1dcc03a801c,0x5c01a801c,0x200184080,0x580018d40,0x2001c60c0,0x132001840c0,0x7540d18200,0xf540c40818,0x5d40fa8608,0x6001a8e18,0x400007143,0xb2001c6103,0x640000d63,0x1a001c50c1,0x400007183,0x19b40040d63,0x400006102,0x4000050c1,0x4400d0d40,0x3400c0d41,0x4000060c0,0x6001a8608,0x15980608d40,0x5c01ac008,0x6801ac080,0x400006101,0x540f18c08,0x3200184040,0x3200183040,0x1e4c05ac008,0x4c0fac008,0x1a9400c6a0a,0x500006a0a,0x4801c6a11,0x400007141,0x2001c6102,0x380e88d60,0x180e10d60,0x580030688,0x17180c00688,0x420006100,0x1b300d00688,0x131c0f840d1,0x9a00183040,0x400006080,0x5540fa8600,0x5e001a8608,0x19480006a1a,0x1c000050c1,0x1000f84080,0x6001a8e08,0xe6001a8408,0x640000d41,0x3401c0d41,0x1a340080d41,0x580030440,0x1ac800c6a11,0x580028688,0xe540fa8408,0x180e28688,0x180c008d0,0x6c0fa809c,0x580010d60,0x580010d40,0x400007182,0x9800f83040,0xa400005081,0x400007181] rfl (by decide +kernel)
def s71 : g5 g8:=(S (S (T (k 0 0x60504030201 0xf06577327054773150545739e8537700085347ede277ec62571588524738f85237e7a17723385147e3e127c9c077c54057a3e0478ce037562027002017) (k 4169830 0xf1b2f1d1c46 0xef05254037852447fc1547f8144) (w 2093125 0x18071d0b39) (v 6287408 16) (k 1044567 0x3e4815070146 0x208364206354202264) (k 5238854 0x556f301a0146 0x9c64641c905244152b704aa02048) (v 3141976 67) (k 7332437 0x1d0b1e39 0x3e21540ec054)) (T (k 508228 0x190316480b01 0x182b7137) (k 4711045 0x1b031d04021c 0x902144) (k 2617398 0x411e0316040702013a 0x4885753944755103754d027550e17550a079183c707724007550802a502028) (k 6812277 0x41d4e46 0x11405134630048) (k 1569109 0x180703010b 0x30415427213507e13430203d) (k 5648473 0xd035b010b 0x2c205165b081552be850692c1050672c085065afa059b04057b020555a4016) (k 3657830 0x52531d0b4e 0xd4852546fe1541ac05054) (k 7794809 0xd021201 0x3c085075f02045)) (T (k 160613 0x161e3603010b 0x5a24a07e14407813406e12d) (k 4448342 0xf380146 0x1444541d905264856244882164) (w 2355240 0x122046) (k 6545797 0x120302010d 0xc72144c62134c82046) (w 1306725 0x4403010b) (k 5489029 0x2503010b 0xa82154) (k 2822485 0xd0c03010b 0x6fa5876f64876e63856dc3556702851082456b21850cf851556ac134682085) (k 7594073 0x1802290b45 0x3878557527805475c26375e84275e5c144e44124e82075)) (Q (N (w 778596 0x3d1503013f) (k 4952137 0x1d02311c 0x8585355982055)) (N (k 2826885 0xf041d03021c 0x106853650060526558c16558814457a134582067) (v 7074136 84)) (N (w 1830982 0x1215070146) (k 6017365 0x1d0f0b39 0xb82354)) (K 3928119 0x4021e013a 0x171854656a4365786265784165782065)) (T (k 83349 0x163d1503013f 0x38144) (k 4321429 0x3817111b03010b 0x130244846048842046008044) (k 2224231 0x12071d0b49 0x3de364380264) (k 6393926 0xf121d0d46 0xe3855752e8853542ff05275bf82651ba05254c46175c44165c42154394065) (k 1171510 0x4138033e0146 0x22f02a242028) (k 5369911 0x25170703010b 0xa6a495a66395a5e295a5c195a54099a4e097a42095) (w 3272805 0x146) (k 7467141 0x536033514150201 0xbdc4671f88536526d8526542424537905165e54069e5206715985065e4e049e4204704e045)) (Q (N (k 643429 0x719111638010b 0x1141540da14403813501e134144056142030) (w 4841576 0x1f5a6e4e)) (N (k 2740266 0x1b27471a0245 0x5b0475655b347365ac1272655b347169448af1651da3713a5421385b8af065) (k 6869861 0x1b0d0f010b 0xd3c355d222550ff0516526a85155b8614433b85067d42057)) (N (k 1699973 0x1b480307010b 0x3442540c4244342056) (w 5894468 0x1d42)) (K 3708277 0x2d1a070146 0x73c15472e1341990505474202c)) (T (k 389253 0x12030738010b 0xc42440c2144) (k 4518007 0x551b54222f0146 0x8344747ca46465c4541d0053746c23645ba3547fa27459e2548b41748ae1648a4154529cf0767f60748c205800b3f05659a054) (k 2486421 0x121b05480307010b 0x3403544362640c02443d61544cc0664180644ca0584c80484c2046008044) (k 6615161 0x180729020445 0xcd2565726465cce365ccc265cc6154b38144ad6124cc2065) (w 1438052 0x7360165) (w 5628293 0x213010d) (w 3535716 0x194b0146) (w 7729239 0x360b45)) (Q (N (k 901450 0x640146 0xac81713a1ae138) (k 5087621 0x1204031d021c 0x8d05365041852659c416599a1449c2067)) (N (k 2986292 0xc0332010b 0x70525501c2455bc1575b614716d8505716f05047) (w 7164021 0x2b02010d)) (N (w 1962340 0xf3d290146) (v 6156336 30)) (W 4059237 0x691b4c0146)) (T (k 12933 0x16153e03010b 0x2214401a134) (k 4210791 0x12481d0d46 0x5924750e44657983546e825481817580e1651340507580c065) (k 2150708 0x73e38010b 0x41e146) (w 6352932 0x720b37) (k 1045589 0x3d3e1503010b 0x20e35421e134202125212034) (k 5259321 0x1d021b1c 0xa26054a24044a22014) (k 3203685 0x40146 0x624154622144) (k 7401796 0x530b61 0xbc6354)) (Q (N (k 573797 0x7160f1b1d0b39 0x12a1540d814403613501c1341280561240460c2044122030) (w 4781157 0x744e0b)) (N (k 2617463 0x121b071d0b49 0x3dc4644403740e435438e26451c17450e154486074240054) (w 6873193 0xb45)) (N (k 1626203 0x230f07290146 0x32626410c254324244322234) (k 5828695 0x35360146 0x1a9853646a435432a254)) (K 3706997 0x2d3e38140146 0x7244644612706a722068)) (T (w 307556 0x10b41) (k 4517942 0x1e0d0146 0x87e3650e7852758602658a41758a216559a07514a065) (k 2417253 0x4b07370b 0x36c154216144) (k 6615125 0x41440f1636141502012e 0xca8575b4447527285375ca62751fd85175ca2079182c707716685075) (k 1365093 0xb45 0x29e154) (k 5558612 0x121d7039 0xa9e136aa2036) (v 3469656 106) (k 7589959 0x35030615023637 0xc2a577383054752748537549035522405275ea2175e921552228507586a055)) (Q (N (k 828565 0x123d033921 0x19c154) (k 5038150 0x4a550a0f54220902011b 0x58e4651cd052658f22459a61659a4069ad3470679a2065)) (N (k 2822229 0xd03010b 0x173855875ce4875ca38516c852855b21855a208500185055006045) (k 7131509 0x231b0a1d4e46 0x96e164112851541118513458606403f05054)) (N (k 1892725 0x71e0146 0x3a2134) (k 5874005 0xf0d1e010b 0xdb8546508605365226355b94267b5e257bbc165bba1551b40514417085134bb6069bb4067bae065bac057ba204619985044)) (K 3928919 0xf121d0b39 0xf6154736145786135022054724045782035)) (T (k 192584 0x4116360165 0xc128) (k 4386886 0x3e0146 0x854244) (k 2289797 0x1b04031115020701 0x13035546805b46605946405741805546204a) (k 6467925 0x2a2b200c021c 0xc62144706134) (w 1237332 0x161d410b) (k 5435462 0x252d07370b 0xa62254) (w 3339092 0x53220146) (w 7528805 0x1d6549)) (Q (N (w 712756 0x1033f) (k 4911428 0x530146 0x962054)) (N (w 2805860 0x471b010b) (k 6956149 0x311b591f30020f044601 0x754575d5c475d08375d022751f205175b921540fb85144d4e12c3508507919585075)) (N (k 1765988 0x15070146 0x2e6354) (k 5873737 0x1704020f4601 0x1b305455b66244b62055)) (K 3859301 0x530146 0x57e154)) (T (k 390277 0x291603010b 0xca3540da134) (w 4649048 0x23096c21) (k 2519142 0x2907361d0b49 0x34e4643d42644e2244) (k 6746468 0x2d1807290146 0xadc34c) (k 1225061 0x1b180702040b01 0x2fc4552a225b2862592742570742552f41552f01442ec1342d412d2e2057) (k 5652570 0x1b272f0245 0xad817565050174655d92f3655d92f2695d92f2651c02385d92f1695d92f165ad81715aad41580501714aace1485d82f065) (w 3600454 0x696a481d0b4e) (k 7794743 0xf12142f02012e 0x1480567727d85577eea48537d85475ed63852080537539d85365e72355c90285c40275ee8185ee6175ee4165ee2155c8c085c340759e8065500055)) (Q (N (k 958536 0x252307380261 0x1b0128) (k 5169273 0x590b61 0x9864649ba124)) (N (k 3056517 0x302010d 0x5de1445da134) (k 7270471 0x3504021e013a 0xbac575b204752068537578035427d052753ce254de217527b05075)) (N (k 1990761 0x71d021e39 0x3e22540ec244) (w 6221896 0x290165)) (K 2822725 0x3041d021c 0x7f45877da3856dc3556782857ec18510d051557e208502f85055))) (S (T (k 12423 0x4a3803013f 0xe82704a0140483602703a012038) (k 4215413 0x291d0b49 0x786464812144) (w 2125863 0x252d1b071d020f39) (k 6295909 0x3e4a2d1d0b49 0x5b82f12dbe012c) (k 1044804 0x17111b0703020b01 0x19e24b18e24918024701e245208147216049214047212045) (k 5267498 0x2755041d024e 0x1522f13aa12138) (k 3089269 0x410f161e360146 0x5681726a5ee26861416461215460e1445fe12c) (w 7368808 0x310b61)) (Q (N (k 553030 0x7193e0146 0x182b7245) (k 4730971 0x502310b45 0x11a05575914175912075)) (N (k 2622325 0x4116360146 0x1833f24a50624847e1643701544d614450c12c) (w 6807941 0x2a3b14020132)) (N (v 1601597 67) (k 5792580 0x380146 0x5d81715ab12158)) (K 2822533 0x40f03020108 0x13c055677de4677dc3657da3555dc27516c852655802551182457bc1657a215577e13477a07977607770407577006975a067682065744057712047)) (T (k 275301 0x734065 0x8c144) (k 4472918 0x5204534d024e 0x7005757a43541258527589217520185075) (k 2388039 0x150207373a 0x38657523847549a375496275494175492075) (k 6574150 0xf120c4f020132 0xc82254) (k 1224779 0x1805020b45 0x2aa5752a84752a237529a254296175050124292075) (w 5525593 0x146) (v 3436616 67) (k 7627365 0x35290b45 0x3840536427585354)) (Q (N (k 799621 0x12031d4239 0x18c144) (w 5009765 0x1b1d4e46)) (N (k 2827141 0x12041d03021c 0x1088536500805265594165588144592067) (w 7106648 0x230f6146)) (N (k 1864020 0x3616140146 0x182b702a) (k 6059108 0xa1d464e 0x2a88525c2e105028)) (K 3928135 0x52044c1d024e 0x171054656a63651388526579216513585065)) (T (k 159786 0x411636630245 0x5c46505a365054265569a7167052065) (v 4341832 23) (w 2257252 0x1d4946) (w 6443108 0x60146) (w 1208356 0x10b) (w 5402712 0x2307613f) (w 3084407 0x2a4f3b020132) (w 7499877 0x1d0b49)) (Q (N (k 667705 0x160146 0x158064156054154044152014) (k 4875364 0x40146 0x21605244)) (N (k 2781524 0x4b23170f1107381b024666 0x1684555323554fa255450055) (k 6955381 0x3159231f1b0f0430024601 0xd58575746475d56375d0027522b05175154051342b40512cd5207922885075926038)) (N (k 1700997 0x307010b 0xca354352036348034) (k 5878117 0x72d1e0146 0xb52464b3c2681ae851645f212c)) (K 3830629 0x1d4e46 0x3585124)) (T (w 422228 0x1d3946) (k 4616279 0x2303221d02211c 0x8fa4958f63958ee2958ec1958e40998de0978d2095) (k 2519110 0x4116360146 0x34c4544d62444d40484d2038) (k 6713700 0x18294546 0xb40354adc344) (w 1471300 0x1e360b45) (w 5652552 0x230f641d0249) (k 3510596 0x848010b 0x1003456c81576c01476d40576d2047) (w 7745671 0x1213021c39)) (Q (N (k 946788 0x3e380165 0x4601724a) (k 4616837 0xa06041f03020901 0x212055679042698fa26708d852655702559721349e20699dc0670c4850659d80599d20579b6055)) (N (k 3043382 0x413e4a1d0b49 0xe82f06a) (w 7237972 0x130f020132)) (N (w 1994853 0x4b071d4946) (w 6189140 0x22370b)) (K 4055145 0xa0146 0x7d2054)) (T (k 94516 0x1e2f1536013f 0x182b713a182b7036) (k 4280917 0x50146 0xfe154) (k 2183476 0x736010b 0x42e146) (k 6381652 0x44370b 0x2f405354) (k 746309 0x3e3d070315010b 0x22e4852203851f42891ec2871d2285234185232085) (k 5259350 0xa5554092206020b011b 0x59e475a043759a03541cc852758f0245a34175a3207952b4f0779ca075) (w 3240040 0x1d4e46) (v 7434332 23)) (Q (N (w 618629 0x1711073803010b) (k 4730985 0x30040602030b01 0x9344652118506993206507105016)) (N (k 2703446 0xf1b07150146 0x44a4640fc45442c3644782644e8244532164) (w 6901849 0x146)) (N (w 1655124 0x4a0f071d0b39) (k 5369993 0x2603010b 0xcf0536533c2452cc85065b32045)) (K 3761252 0x2d140146 0x68c23c)) (T (k 271733 0x411e361603013f 0x1813f25a0922580a81440a012c) (k 4517974 0x121b1d0d46 0x1624658843657be3540e9052758662656b42548b41758b21658aa1547f6075) (k 2453574 0x4b110f381b02074601 0x14445542c3554b42554b2155) (w 6648420 0x5384546) (k 1400890 0x2d184321 0x1aa2385a81715a2b41585e81714a2b2148) (k 5600100 0x4c0146 0x2a885354) (w 3502166 0x2d161e1d0b49) (k 7696471 0x171b2d110738020b61 0x1d9bf06aeb40681d9bf05aeb2058)) (Q (N (w 864568 0x3821) (k 5039205 0x1b040f1d0b1c 0x83853549541459ae12c04a850349a202501e85024)) (N (w 2953305 0x146) (w 7168087 0x1e0b45)) (N (w 1929304 0x70146) (k 6123606 0x6a481d0b4e 0x8302703abb2038)) (V 4026712 106)) (T (v 225608 67) (k 4411765 0x412d161e1d0b49 0x84412c) (w 2289801 0x31d020739) (k 6504789 0x120c0f02010d 0xc721445de134) (k 1274180 0x7411e36010b 0x6a13c) (k 5464709 0x1103010b 0xa72144) (k 3084901 0xf0c031e010b 0x6744656382676262596162570802550d005165672144666134) (k 7467653 0x4120629030201 0xbf44672700536543e345164052650e224538185165e04145e78069e7606719e05065e72047)) (Q (N (k 749717 0x4a3803013f 0x692704a1720485681703a) (k 4904309 0x23041d1c46 0x96e15494e13496412c96a05404e05044)) (N (k 2826629 0x41d034d021c 0x98526557a1345760695720670c305065) (w 7037032 0xf1b7546)) (N (k 1798214 0x16360146 0x182b702a372028) (w 5993572 0x310a300146)) (K 3702889 0xc010f0b 0x77446511e355772244)) (T (w 487509 0xf07481d0b39) (k 4681814 0x5655221d021b1c 0x8f2254) (k 2486933 0x1b1a0307010b 0x4383640cc34441a2640182444b81644021542f41444e41344fc0664f80563320544f2046) (k 6611001 0x504020f01 0x23105467cfa365b60265cf6065cf2045) (k 1507652 0x151b19180407020b01 0x2a624b28a24927824707a2452ea1472f2045) (k 5653093 0x63063e38290146 0x5d82f26aada2681a705164af2144aee13c) (k 3616871 0x53044c0146 0x6d43546a63440d3852546ec1540d305054) (k 7823445 0x406020150 0x1498516514905065)) (Q (N (w 1011797 0x3013f) (k 5189718 0x452091d024e 0x95054759f437598e354204052759f217512205075)) (N (w 3109204 0x146) (k 7303541 0x4c481b300146 0x792464990364ba6164)) (N (w 2060373 0x36071d4946) (k 6242390 0x18072d4d0b49 0x1b9054642f285264bf2048)) (V 4157528 106))) (S (T (k 12421 0x4a383e010b 0xe03a00a02a) (k 2822789 0x41203020108 0x1338556783c46770c3756e63655e02755ca2655902550e224583a17582816577e13482607782206982006719e8506581c0598160577e205580a047) (k 1889093 0x40f0307020110 0x22e4654063653ca2693c226733626540c1653e413440a065) (w 6304056 0x33221) (w 1049444 0x38070146) (k 4617607 0xa1b09060402030b01 0x9c85755983759fe27599c2441f785175103851548ee13508885134a38079a3607719f05075a300560c485054a2a03ea2803ca20039a1e038a1c037a0c0368d203506905034a0a030) (k 3088757 0x4116380146 0x5682f26a5ac12c60a068) (k 7270773 0xf1202010d 0xc72144dd0135c621345de044)) (Q (N (k 8789 0x70316010b 0x1164851043850ba2890ae28708028510e1850c613410a085) (k 4730967 0x4c31091a1d024e 0x1190557590a17521085075)) (N (k 2621482 0x166336020141 0x1803f5751833f4751833f3751833f2751833f1751833f075) (k 6829429 0x310a1d4e46 0xb701641f0851540fc85134)) (N (k 1569877 0x71803010b 0x2ee3542da34d2a014d304134) (k 5767509 0x31d0b39 0xb061255a6025)) (K 3674501 0xc2002131c 0x70a144)) (T (w 274533 0x290165) (k 2823303 0x1f04031d021c 0x201055756fa475173853757a224412e851757ec1545701348980798940770c5050758900567e205488e03888a036566034) (k 2367574 0x4103161d4946 0x47e3541823f02a48a028) (k 6566229 0x1213020c201c 0x70a1445da134) (k 1323332 0x7010b 0x56236) (k 5489797 0x251b0703010b 0xa86154a82134) (k 3412055 0x3e4b050146 0x6944646923640522f06a68e0685d82704a68a048) (w 7614552 0x18074645)) (Q (N (w 798853 0x3d010b) (k 4952153 0xa0430020b37 0x57835598a055)) (N (k 2883908 0x41e1d021c 0x108053550068525558615758a057) (k 7053685 0x231b1d1c46 0xd8a164964154d54134d84064584054630034)) (N (k 1839193 0x7370b 0x36c244) (k 6041671 0x150146 0xb84244)) (K 3928133 0x4c31041d021c 0x76825710c0515578e05978a05701d85055)) (T (w 143684 0x16481d0b39) (k 4321685 0x111503010b 0x2624485213485004884a046082044) (w 2240552 0x200b) (k 6393959 0x35292f1d4946 0x2ed05474bac464b204541bc053746ee3645cc35439826425425431185174c44164c3c154394064240054) (w 1192004 0x1d3946) (w 5386584 0x610b) (w 3282293 0x482f0146) (k 7475290 0x166336020141 0x5b92f57558017475530173755b9272755b9271755b827075)) (Q (N (v 667696 26) (k 4616581 0xa040f09030201 0x2178556711c853659b23559002698f626707f8526558025599c16598c15597213495a06794a057)) (N (k 2740329 0x3e1a630146 0x52e1444f61344c41244f4038) (w 6959192 0x590f02744e)) (N (w 1716341 0x293603010b) (w 5907556 0x4416360f0146)) (K 3813732 0x300146 0x3405034)) (T (w 405621 0xf1b031d0b39) (w 4595796 0x50146) (v 2490440 74) (w 6697557 0x4546) (w 1450071 0xb45) (k 5648455 0xf1b2f060403024601 0x1a585565688465af4365af0265aec169aea1651c61286d2b706bae60696d2b7067ae2065ae005aad6058ad204aad0048aca03aa56038) (k 3543908 0x550146 0x6ca158) (k 7745669 0x1213020d01 0x31f85375c7e3453b38507b3b3050793b28507717585075ece04becc049eca0475d6045)) (Q (N (k 860247 0x4a383e010b 0x5d82714a051a712a00e1285d82704a1ca048051a702a) (k 5088647 0x1b04031d0b1c 0x9b02649c424408b8515404b051349ce056074850549cc0489ca03602085034)) (N (k 2986325 0x111b010b 0x1e134) (k 7165015 0x1d020f39 0xdc42643ca154db413411e054dae034)) (N (w 1978708 0x1d021e39) (k 6164837 0x54551d0b4e 0xbb212c)) (K 4055127 0x11380146 0x1d5853645b63541282547c2164)) (T (k 8279 0x163d0315013f 0x4059503e49503a39503229502e19502a095) (k 4211045 0x120d48010b 0x5943650f835581a2678142570fa051658381556d01445c213483406783205782a0466a2044) (w 2170985 0x36010b) (k 6365541 0x18072d1d0b49 0x2f2054641bf85164be612c) (v 1126448 52) (v 5259324 88) (w 3223892 0x146) (k 7414373 0x1d0b4e 0x7b6154578054)) (Q (N (k 589910 0x160719110146 0xd625418137245) (k 4763738 0x591f6d0146 0xa501715a9241585901714a91c148)) (N (k 2617973 0x51b1207010b 0x4443640f834451e26642a26451825853624851024607424447c16436e1542181444e413453406653005632805452a046) (w 6889577 0x1d0b4e)) (N (k 1626453 0x4a0f1b071d0b39 0x3301540f014432e13432212d32a056) (k 5845079 0xf1b2523180146 0x5b1cf06ab2c0685b1cf05ab2a058)) (W 3748164 0x4546)) (T (k 332132 0x1e1538013f 0x1813724a08e24818137146) (k 4517958 0xf1b1d0d46 0x80057516646588036582a3540ee052758622651d8852548ae1758ac1658aa154) (w 2437220 0x70b61) (k 6620533 0x414416360f0146 0xb48164268851541f005134ca412c) (k 1344629 0x180b45 0x2a046405a3442a4154) (k 5485189 0xc0f03010b 0x2a905365a9a3552a205265a84255ab4165ab2144aae067aaa057) (k 3412548 0xf1b0d0332010b 0xc83451a50515769414703205055) (w 7680103 0x4b733965)) (Q (N (w 864552 0x13f) (k 5038183 0x121b090146 0xea85364083053549a61649a2064)) (N (v 2961480 1) (k 7034487 0x230f1b041d1c46 0xda427497026411705254d5624411605234da017476e164d0c144d8813cd9c07458206405985054d0004405285034)) (N (k 1893237 0x5071e0146 0x3aa16420c1543a6144) (w 6099541 0x120146)) (K 4006245 0x55541d0b4e 0x78c058)) (T (k 205364 0x1e3601410b 0x6a138) (k 2823047 0x110403020108 0x8045756f64755ce37587c27584817513a13487807987607784007587403886a03604e034) (k 2293851 0x4b0b61 0x46a064) (k 6463877 0x2c0f03020d01 0xc7a375c78355ac22755dc255c74175c70155c6e077c6c059c6a057676055) (w 1257796 0x410b45) (w 5452116 0x170703010b) (k 3355477 0x1e1d0b1c 0x660135) (w 7549029 0x1d0b49)) (Q (N (k 733540 0x7191d4946 0xd0254) (k 4903764 0x3123540f3004024601 0x57c465215853659502659661692150516596a065)) (N (k 2830439 0x674a1d0b4e 0x1f81f06a56c0684782705a56a058) (w 7024745 0x146)) (N (w 1781829 0x350738010b) (k 5873751 0xf1e1d0d46 0xd78557508005475224465b78375b76354b722751ad05254b6e175b50165b6a075b44065)) (K 3879013 0x1b1d4e46 0x10b85144)) (T (w 467796 0x1215070146) (w 4661572 0x230f5857) (k 2564166 0x71d3946 0x41e35442e2544ea154) (k 6759797 0x7182d290f0146 0xb58164cca14c1f3851341638512419785034) (k 1512276 0x536070146 0x2e6354) (k 5714244 0x380165 0x1a805158) (k 3616822 0x120d0146 0xe64556ec1656ea1550d305065) (w 7799173 0x3b0c020132)) (Q (N (k 958569 0x54a03013f 0x1ea1640141245689f016) (k 5189686 0x3104091d024e 0x121855759ec375203052759ea17509005075)) (N (w 3092581 0x4546) (k 7286856 0x744e77 0x978354bb2254)) (N (k 1991013 0x71e1d0b39 0x3d42563ba13532e1343e6054022044) (k 6214037 0x6112903010b 0x1b885364a9634c1162540262442f485164bf0056308054bee048bea0461d2044)) (W 4137064 0x481d6a4e0b))) (S (T (k 12677 0x3d153e03010b 0x1e15401c14401a134) (k 4239733 0x484c0146 0x7924646ec164) (w 2142341 0x3836154b03010b) (w 6336580 0x6370b) (k 1044821 0x1b033e38010b 0x21e15417813501a13421c0562120541622f03721a030) (k 5267577 0x67300368090146 0xa021441c88513417e05124) (k 3191140 0x410f16360146 0x60402c) (k 7385176 0x54300f0261 0xe1c365e10165e1a065)) (Q (N (k 8837 0x7160f29020b0301 0x12c4650dc36504a26903e2670242651201650ee13411e06911a06710a065) (k 4763706 0xf1f240157 0x6c852384a81715a91c1586601714a91a148)) (N (k 2663013 0x71d0b49 0x4821544de134) (k 6808693 0x1e120f1d0d46 0x9585753a8565d14475d08375cd6365d02275ca82650fd8517526a05165b761541ef851440b885075)) (N (k 4437 0x5030402070b01 0x38a48738238537a3452fe28510824535418533e14533c08933808731a085) (w 5648503 0x33265c020132)) (W 3711333 0x44140165)) (T (v 307272 67) (k 4472953 0x4d0b4e 0x7b23547f226457624489c06489a044) (w 2404676 0x4d0b49) (v 6594616 93) (w 1356644 0x3e2d380165) (w 5550420 0x38010b) (v 3453016 106) (k 7589945 0x504060237 0x226054673890536527885265e66245e9c065e9a045)) (Q (N (k 827797 0x4a3d03383921 0x1602f04a) (w 5025876 0x1d0b4e)) (N (k 2827655 0x1b031d0b1c 0x59426458c254102851440090513459e0460c30504459c03859a03600205034) (w 7033221 0x433020132)) (N (k 1855590 0x351507360146 0x37435432a34434e254392154) (w 6075220 0x22a0132)) (K 3928151 0x121b1d0d46 0x58a4650e845579216578415513585065782055)) (T (w 172372 0x16360165) (w 4370772 0x146) (k 2252886 0x63473e150146 0x44635443a2544541545b24702a45a028) (w 6467671 0x2a3b4f325d) (k 1224775 0x412d161e360314020b01 0x27c57527a47527437526e2752661795ba3717726417505012825c0795ba3707725a075) (w 5415236 0x70f013f) (w 3322708 0x150146) (k 7467397 0x4110603020110 0xbe84671fb0536515c0526513a24538a85165e6c069e6a06724e05065e66049e5a04730a045)) (Q (N (w 688228 0x1d4346) (k 4871029 0x1d4e46 0x9544640fe85164081851541f1851440ba85064)) (N (k 2736231 0x48121b1a070146 0x4b64743f64642e245447a37435e36420035445227416225455617455216454a15444e07414a054) (k 6980981 0x310a1d4e46 0x14c8535474c16420b05134)) (N (w 1749077 0x15071d4946) (k 5940324 0x440f1807150146 0xa9e25c19805024)) (K 3810677 0x59300146 0x7561547481341968505403505044)) (T (k 418116 0xf161b1d0b39 0xd6146) (w 4632920 0x146) (v 2535736 67) (k 6615413 0x1b182d072f04020f4601 0xce256572c465cde365cb62694c2cf267ca626522b85165ad612ccda069229050652ba038) (k 1466948 0x72f0245 0x2da45526a2552d2155) (w 5681237 0x7346) (w 3584070 0x2d161e1d0b49) (w 7779156 0x1e020132)) (Q (N (w 963669 0x453f) (k 5144665 0x1d020934 0x8e853659802449da065)) (N (k 3056005 0xc2002131c 0x5da144) (w 7254101 0x20151)) (N (w 2011222 0x364b071d4946) (k 5875047 0x40f031d1c0b 0x2e7054640de0526408805254bd2244b8e2352a90515cbbc144b721356741340438506400605054bae044b6a035)) (K 4056165 0x1b0f1d0b1c 0x750145101051347ce1250be05124036050347c002501d85024)) (T (k 102756 0x3d193803013f 0x18137156) (k 4276565 0x1548010b 0x83025610214481213501a044) (k 2204037 0x72903010b 0x4041542f814443013443c05633405443a046) (w 6402133 0x146) (k 1159255 0x3e164d0b49 0x214354) (k 5259385 0x1d021b1c 0x9aa3549cc164a3c064a3a044) (k 3236981 0x31091d4e46 0x63a1646341540d085144) (v 7450684 14)) (Q (N (k 626774 0x163d1d3946 0xfe254136154) (k 4731733 0x301f3104031d021c 0x93426992e2670748526504c05065)) (N (k 5511 0x51b0402030b0107 0x44c5651463655282654ae2543ec2442e02344f01654721543541441fe13455a0695580674c006555405646005454e04631a04454c03853a0361a4034) (w 6869109 0x20c0134)) (N (k 1622151 0x27070f1b03010b 0x33a058) (k 5877848 0x7020b45 0xb42355b3e255b3c155b3a055)) (K 3707732 0x2d0318070402012e 0x16f8546573636573026572a1694c2c716772416519905065)) (T (w 373060 0x3013f) (k 4517993 0x1b140146 0x8be0648bc0548ba044) (k 2453845 0x111a071b010b 0x4b42560da14449813543013401e044) (k 6645109 0x380b45 0x71e3645ee344b4e16426905154) (k 1400906 0x7642d380261 0x1bc2385101714a2b2148) (w 5615670 0x25271d7049) (w 3514709 0x19380146) (k 7696489 0x64b021561 0x4a6465e96265eba065)) (Q (N (k 860202 0x50245 0x1c24555d9a715b5d9a71571c014a1be1481bc13a1ba1381aa12a1a8128) (k 5091431 0x694c6a481d0b4e 0x9763649bc0685c81f04a9ba048)) (N (w 2990948 0x380146) (w 7188581 0x1d0b4e)) (N (k 1929829 0xf072f0146 0x3bc1640de1543ba1443a2134) (w 6139988 0x60146)) (K 4002116 0x1f31041d021c 0x76c2577b61597ae1570be0515503685055)) (T (k 237892 0x1e3616010b 0x5623a) (k 4407417 0x370b 0x13e24487a044) (k 2335317 0x1b071d3946 0xfe15441e144) (k 6505301 0x2b0320020c1c 0xc72134) (k 1286500 0x2d36161e010b 0x58348) (k 5484613 0x2503010b 0xa88485a84385a80185a7e089a7c087a7a085) (k 3085141 0x121e04031d021c 0x67446566e36564826710d8516503005065) (k 7569513 0x60402013a 0x4424550ea355e00255)) (Q (N (w 766276 0x35196203013f) (w 4960312 0x1d4e77)) (N (w 2863684 0x1d0b4e) (w 7058020 0x380146)) (N (k 1746005 0x290703010b 0x2ee354376134360125344124368034358025) (k 5981045 0xa051d4e46 0x1af054640d885164082051540ba05064)) (W 3912532 0x2b2a020132)) (T (k 463205 0x1219031638010b 0x10215410014403413501a1340fc0460f00441833f0370fa030) (w 4698452 0x23031d0222211c) (k 2588758 0x231b071d3946 0x43c4640ce45441c3644b42644e82444fa164) (w 6795353 0x146) (k 1548628 0x180729010b 0x2fa13d) (w 5746773 0x146) (k 3649622 0x412d161e1d0b49 0x6b05646d8354) (k 7794761 0x604021201 0xc4a46737c8536520705265efc065efa045)) (Q (N (w 1028660 0x231703013f) (k 5189753 0x9121d0b4e 0x996354123051649fc0649fa044)) (N (w 3125352 0x146) (k 7320421 0x121d4946 0xba84643de1640e8064)) (N (k 2077284 0x1229070146 0x204354) (k 6266966 0x292f0146 0x2ea85264bfa164)) (W 4174180 0x6b6a4c1a0146))) (S (T (k 4149 0x7160315021401 0x14658713a38512e3551182851082550e21850be1550b208908408704e085042059028057006055) (k 4199559 0x403010b 0x6ae4641ee852440e015480605607c054) (w 2101588 0xf071d0b39) (w 6295592 0x146) (w 1053524 0x71d3946) (k 5238886 0x555422090146 0x5964541cd85244a06048) (v 3150168 67) (k 7270725 0x12041e29021401 0xbba465dc4369d9e367b22365e00269df826719b85265271051653e4144ce6135165050650ee044)) (T (k 463717 0x121603010b 0x1001340e61250c41240f0034) (k 4711301 0x1b030409020b58 0x902144) (w 2625637 0x1d3965) (w 6807685 0x3b4f020132) (k 1573204 0x72903010b 0x30613d) (k 5767255 0x146 0xb062340322f0365a6034) (k 3674245 0x2a2b13200c021c 0x706144) (k 7795317 0x120513020d01 0x20e8537583a3453ba85277eea24732205175c88145eda13431805075c60045)) (T (k 8327 0x411e360403020140 0xb05750ae4750aa3750a227502e175096079183c707702a07509403a086038) (k 4448358 0x1219380146 0x6bc26485a244882164) (k 2290823 0x12030715010b 0x3ea26447c24410615442213448c068488056082054486036418034) (k 6464101 0x402010d 0xc7a385c6628531e8518531985085) (w 1306729 0xb45) (k 5489541 0x2512031d7039 0xa86154) (k 3412042 0xf0d0146 0x10c4550c905365686065) (k 7602805 0x1b150b45 0xe60354)) (Q (N (k 750997 0x163d1501033f 0x180154) (k 4952151 0x550a06543002220b37 0x57446597e1659860695c92706721385065)) (N (k 2887784 0x231d1c46 0x57e354) (k 7082085 0x1b4c0146 0x962154)) (N (w 1839143 0x252d1b07370b) (w 6033446 0x150146)) (W 3932517 0x361d0b49)) (T (w 135301 0x16010b) (w 4329544 0x38010b) (k 2224485 0x290736010b 0x37615421e14442013444a056330054446046) (k 6422885 0xf360146 0x2e9854641bb05364) (v 1171512 52) (w 5378120 0x1d7049) (k 3280984 0x1e0c0146 0x63016560a155646065) (k 7475288 0x360245 0x26e8546537a05365be6265e46065)) (Q (N (k 655446 0x160f0719360146 0xd225418237245) (k 4616329 0x4031d021c 0x11c05365946065)) (N (w 2740280 0x3013f) (k 6611031 0x31031f300409020f01 0x22d85677d60475d5e465b8a37574436515505275d5a265d50175d06165d4c079d4607714e85075cfe065)) (N (w 1704532 0x33807010b) (k 5877861 0x414416360f0146 0xb484641ad85164b46068)) (K 3702871 0x431091d024e 0x75857516d0547575437575235413f0527574e25474617513c85075)) (T (w 393796 0x307480b01) (k 4518009 0x54140146 0x7d03546cc2548ca0648c80548c6044) (w 2494520 0x480146) (w 6689380 0x4364546) (k 1224809 0x2d040602030b01 0x2ca4552840592c80572c60551b8016) (w 5640516 0x302010d) (v 3543128 106) (k 7725141 0x4020b013a 0x4ac35587a055)) (Q (N (k 860218 0x64380261 0x1bc13a1ba1381b212a1b0128) (k 5112165 0x121d0b1c 0x8b0514403d851349c6046)) (N (w 3018823 0x360146) (k 7213397 0x1d021e39 0x3c81540f4054)) (N (k 1888361 0x402070b0f01 0x3ca45511e3553c6255) (k 6164585 0x54740b4e 0xbc6134bb2124)) (K 4059493 0x55064c0146 0x18005058)) (T (k 13189 0x3e163d1d030b39 0x2214401c134) (k 4264037 0x1d0b4e 0x79c354) (k 2138245 0x3515360703020108 0x37c46523236543226542a165428069426067418065) (k 6287430 0x2d180704020b37 0x1bf055652f085354bf0265a60245c28165c260695b9370676f8065) (k 1118295 0x3e16150146 0x20c354) (w 5308484 0x954024658) (w 3211604 0x146) (k 7360617 0x300604020b37 0x7b2465e28265988244e26065)) (Q (N (k 589894 0x161219070146 0x126254182b7245) (w 4788568 0x596d0146)) (N (w 2691140 0x1e36010b) (k 6869077 0x240f041d021c 0x15805165d28069d2606715705065)) (N (w 1638980 0x23290146) (k 5649495 0x4a0f1b06031d0b39 0x1aa85264b22244b1623db0823c336154af01351d213410a054afa03cae2035008034)) (W 3736676 0x2d3d38140146)) (T (w 332100 0x412f1e1538013f) (w 4522357 0x22300146) (w 2429016 0x38070261) (w 6623588 0x4360146) (k 1380692 0x180b45 0x29e454056344) (k 5547141 0x329010b 0xaa0154a98134aa6036) (w 3477575 0x290146) (k 7589961 0x604050237 0xc2c467384853652760526549c245eac065ea6045)) (Q (N (k 745605 0x60403020b01 0x1d24551ce05b1cc0591c80570080551c604a1c403a1b802a1a601a) (k 5046377 0x54096146 0x1c70513417b05124)) (N (k 2953290 0x1e482f0146 0x169851655a6155) (k 7147893 0x1b0a041d4e46 0x76c164d8a13c57c06405105054)) (N (k 1892981 0x72f0146 0x3a61443a2134) (w 6099285 0x360146)) (K 4001862 0x52044d024e 0x126052657a81657a6065)) (T (k 159851 0x161e3601410b 0x7226406e25406c24406823400a124066048) (k 4395364 0x170146 0x136454858244) (w 2293847 0x364b151d0b49) (k 6468437 0x2a130c2002321c 0xc62134) (k 1229173 0x414a382d3e010b 0x1ca12c5b82f03a060038) (k 5435732 0x1b18170703010b 0xa62146) (w 3335012 0x220146) (k 7524725 0x4b072d4d0b49 0xe602682480512c)) (Q (N (k 725332 0x7191d3946 0x136254182b7245) (k 4911460 0x231d1c6e 0x962044)) (N (k 2822213 0x4031d021c 0x5985875903855802855701851058515556608500185055) (k 7016533 0x402012e 0x22f8516522e85065)) (N (w 1744985 0x71b010b) (w 5968724 0x150146)) (K 3871589 0x1a0146 0x3485124)) (T (k 462951 0x483e36070146 0xe83540e6254) (k 4620441 0x2322035857 0x8ea1548e81448e6124) (k 2519348 0x1b1a1207010b 0x42025401a2344e21564301544de1484ee1384d61360761344ec0564e804632e0444e6036) (k 6615637 0xf2d1804072902012e 0xce8575b54475cde375cce2794c1cf277273852751fe85175ce615416785075) (k 1512036 0x1207380146 0x2e6354ae13f34d) (k 5705832 0x1d46 0x5a812c) (w 3608646 0x55221d0b4e) (k 7799141 0x4c3104141d024e 0x3788557520385475c4637530f052751470517514385075)) (Q (N (k 958552 0x2517070146 0x1b4128) (k 5181541 0x1d0b4e 0x98a354)) (N (k 3084359 0x410f16360402012e 0x61a57561647561037560c2756081755fa079032b70775f60755f405a5e6058) (k 7270485 0xf4c52041d021c 0xbae465d9c36778824410a85165974144dec069de606701d05065)) (N (k 1990980 0x41e07022901 0x22c3553c82593c02573302553e21593de1573da1553e6055) (k 6217814 0x41161e1d0b49 0x1b8054642ec052646881f04abe6048)) (K 4132967 0x4c696a481d0b4e 0x78a3646e02647e80687e6058))) (S (T (w 32840 0x1d033f) (k 4215669 0x361d0b49 0x6d21645c41548121446a4064) (k 4661 0x40302010710 0x44c58740838537a35530a28523025543e185434155424085416055) (v 6287416 23) (w 1081415 0x74d0b49) (w 5267512 0x30157) (k 3178852 0x41161e360146 0x60002c) (k 7376997 0x6b31370b 0x982354bd0154)) (Q (N (w 553300 0x719161b010b) (k 4751733 0x674a310b45 0x6602f05a)) (N (k 2617416 0x702013a 0x48c4655182654dc165516065) (k 6854005 0x120a1d4e46 0x954364b741640fe05134049051240b905034)) (N (k 1225831 0x71803010b 0x3002542f424430e16426e13507c13430c06431603d28403c25a035008034) (k 5788212 0xf1b0c0146 0xc8854653223552c405165b10155)) (K 3706968 0x7020b45 0x71e36571a265718165716065)) (T (k 270394 0x366316020141 0x1803f5751833f4751833f3751833f2751833f1751833f075) (k 4472951 0x551f54221d0b4e 0x7aa4647ee3745723546fc26489217488c1545d1b7076201850748960585d1bf05617405054) (w 2392437 0x364b071d0b49) (k 6465159 0x1b040302010d 0xc7424431e851542b085134c9a05631985054c98038c96036abe034) (w 1348452 0xb45) (k 5484869 0x29010b 0xaa4485a9a385a92285a96185) (k 3425380 0x53e4b0146 0xae82701d69001c) (k 7594357 0x171b182d380402070b37 0xe64465e842695b92f2678702652478512ce96069223050652b6038)) (Q (N (k 745547 0x3d030d21 0x1a25951a049519a395198195196095) (w 5018468 0x1d4e46)) (N (k 2916709 0x1b121d0b1c 0xf98514400885134596046) (k 7032953 0x23031b0146 0xd9615495c144926124)) (N (k 1855574 0x41362f160146 0x37035434c2543901541833f02a396028) (k 6050677 0x310a1d4e46 0xd7054641b00516416e0515419605064)) (K 3928137 0x1d02311c 0x796055)) (T (k 164453 0x4441360165 0x58154056144) (w 4362294 0x146) (k 2265428 0x3e47070146 0xac01f02a) (k 87 0x30c02010e 0xc94687c8a487c86285c84265c7c245c68185702145c56085abc0655d4045) (k 1171558 0x3d2f071935150146 0x22a36421c354) (k 5374105 0x170703013f 0xa5a154a58144a56124) (k 3084645 0x1e0f0d1232010b 0x66e4656322676202596102570742550f58516566c15566a14466613465c067656057) (k 7471209 0x60402013a 0x428355e56055)) (Q (N (w 688196 0x1d3946) (k 4887397 0x1d4e46 0x810515404985124)) (N (k 2736214 0x4b031138150207011b 0x16a4655343653ee3544fc26535625455616555015444e065) (w 6984004 0x300146)) (N (k 1622405 0x1b0302070b01 0x37845510e35536e1553661442ec13436405935e057340055356046) (k 5878373 0x18072d290f0146 0xb58464b3e2681b185164a9c15cb56144)) (K 3810165 0x311d4e46 0x75046475616416d851540fd0514419685064)) (T (k 417878 0x162f1d3946 0xd62540d0154) (w 4624456 0x20961) (w 2523208 0x4160146) (k 6615381 0x72d360402012e 0xcd6575b5047528d05375ccc2795ba372772868527522d051755e612c22905075) (k 1466932 0x1b181a0245 0x2d64552682552d01554c347057) (w 5673304 0x23641d0249) (w 3571799 0x4c0146) (k 7745925 0x100c1203020d01 0x32005375c80345178052755e024538205175e08145eda1343b585077ed6047)) (Q (N (k 745607 0x2304150702033f01 0x1ec5651981691741651a6128162b706b1e8069449370671700651e605a1e40581e204a1e00481da03a1d6038) (k 5149045 0x4c22554d0b4e 0x97e4649d60689ba038)) (N (k 2822245 0x302010d 0x5e03855dc2855d81855d6085) (k 7234693 0x135f2a020132 0xb98154)) (N (k 1995365 0x7361d4649 0x32c144) (k 5874775 0xf031d0b39 0xb9c4641b685264a9a25cbba244b8023c22e154b54135308134024054bd603cb44035080034)) (K 4055364 0xf1b32010b 0xd834575625773c2471cf051571d58514703605055)) (T (k 102724 0x2f190338013f 0x182b7146) (k 4276327 0x5514540146 0x6c83645be35459625482e164836058) (k 2138453 0x715010b 0x40c48530e385432285438185346144436085) (k 6393910 0xd0146 0x2fd85275bf626530f05175c3c16509005075240065c36028) (k 1147269 0x73e3803010b 0x22c15421e1441aa2f037) (k 5341557 0x220a55300146 0x9a646417a8512c) (w 3248468 0x311d0b4e) (v 7442492 23)) (Q (N (k 626758 0x161d3946 0x12625418237245136154) (w 4818021 0x1d0b4e)) (N (k 2703462 0x4b110507191d4946 0x35c2644ec244532164) (w 6901865 0x146)) (N (w 1675604 0xf4a031d0b39) (k 5370245 0x280d0f040203010b 0xbd8567bd44570d5053651ac85355ac227529d0526929a8526707f85265aa825916c85255a70249a66247222245bbe165ba0155b9a134b96077b8a067b7a059b68057670055b60049b360472fe045)) (K 3772740 0x182d150146 0x71c258)) (T (w 364645 0x3013f) (k 4555125 0x5522064c0146 0x7c44646ba36417f05058) (k 2458197 0x1b071d4946 0xd215442e144) (w 6656613 0x4546) (k 1409368 0x2d183221 0x1ae238) (k 5587301 0x1f0f010b 0x2a6051442a085134) (k 3510342 0x1b0d0146 0x1104556bc2556ba1656b81556b6065) (w 7700584 0x111b3f61)) (Q (N (w 864584 0x5b21) (k 4616773 0x503041d021c 0x9c85879b238593828508c052559c01859b608504b85055)) (N (k 2986071 0x171d4946 0x5b83645b6354) (w 7168341 0x4418010b)) (N (w 1937732 0x290146) (k 6094951 0x52044c0146 0x1b485364171053540dd0526408705254ba61640dc05064)) (W 4034644 0x1d0b4e)) (T (k 160101 0x1e1636010b 0x5423a07a15407814407613406812d) (v 4407352 23) (k 2330694 0x19231b1502074601 0x13845541c355478255476155) (k 6504821 0x1b280f02010d 0xc76144ac4134) (k 1229685 0x412d1e3616010b 0x5434827816427615427014426813c25e12c) (k 5464965 0x1b03010b 0xa72144) (k 3376229 0x53031e010b 0x6683540d10513403105034) (k 7573877 0x291e0146 0xbfa134)) (Q (N (k 749973 0x4a3803013f 0x1602f04a4482f03a014038) (k 4952133 0x4c31041d021c 0x848535596a25797a05997605701e85055)) (N (w 2855764 0x544d0b4e) (k 7032937 0x1b1d0d46 0xd8c57595e4753b2465d52275cda265d88175d86165d8215475c144644124d7a075d76065)) (N (w 1798230 0x3507360146) (k 6001764 0xa1d4e46 0x81052540b985024)) (W 3900517 0x1d0b4e)) (T (w 487513 0x1d1e0b39) (k 4682052 0xf54232203090258 0x8f2146) (v 2592824 67) (k 6788197 0x40146 0xb641541f485134) (k 1507669 0x1b0718010b 0x2f81542701350761342f20542f603d) (k 5653349 0x383d050146 0x5d81726aade2681a785164692154af21446d12f12dae812c) (w 3641412 0x146) (w 7823477 0x1202010d)) (Q (N (w 1012821 0x3013f) (k 5210997 0x521d464e 0x8a851541e185144)) (N (k 3088474 0x163663020141 0x6017575068174755692f3755692f2755692f1755682f075) (k 7311461 0x60146 0x796354bb8154)) (N (k 2060885 0x4b071d4946 0xd6154) (k 6214293 0x122903010b 0x37e3542343441042540202442ef05164bba154b22144bfc06619d05064bf8056bf6046)) (K 4130183 0x1b04031d0b1c 0x7d826466e2546da16410305144037051348000666aa0647fe0587fa0460c3850447f603601f05034))) (S (T (v 20792 1) (k 4214901 0x151d0b49 0x782464) (k 2113893 0xf07031d0b39 0x4041443bc1353341343da044) (k 6295610 0x2d47034321 0x1ea2f13ac08138) (w 1069127 0x7150146) (k 5259318 0x2755030609021b01 0x9ce575a003751c805275a1a1751533f07ba180791533f07759a075a1603aa14038a1002aa0e028) (k 3089013 0x410f0416380146 0x5682f26a5ea26860e144) (k 7360599 0x52044c024d4e 0xbcc5751268537597c3547a4254e0e17521c85075)) (Q (N (w 544842 0xf3e0146) (k 4730969 0x405021d34 0x1198546590e065)) (N (k 2642244 0x410146 0x4d8138) (k 6837109 0xa041d1c46 0x94e154115851341150512405905034)) (N (k 1593445 0x7151803010b 0x2f2144) (k 5787749 0x3e380146 0x1a185364b103445d82f06ab0e068)) (K 3675013 0x120302010d 0x70a13470612470e036)) (T (w 282948 0x4065) (w 4477301 0x54221d0b4e) (k 2367592 0x71d0b49 0x482244) (w 6574134 0x2a4f025d32) (k 1307493 0x4403010b 0x5a236288144) (k 5525591 0x250146 0xa8e244) (w 3429204 0x1d46) (k 7594105 0x180714020445 0xe62465e90265386051542778514424785124e8e065)) (Q (N (w 807236 0x121d4239) (k 4866389 0xf041e1d021c 0x11f054650860536596c26720e0516599a14458813499606999206719b0506598e046974044)) (N (k 2883941 0x1b0f1d0b1c 0x100051440070513458e0460bc85044) (k 7054709 0x1b300146 0x760364966164d8a134d84034)) (N (v 1855544 17) (w 6049880 0x59231d024e)) (V 3952728 106)) (T (w 136325 0x1b1603010b) (w 4345928 0x3e370b) (k 2139527 0x30729010b 0x4062642fc25444424442a23437816422015443814441a13445c0663360644580561d205445204643604444e036418034) (w 6443076 0x146) (w 1192036 0x1d4346) (k 5378138 0x2527450b 0xac9af15aa48158) (w 3297365 0x1e010b) (k 7475573 0x41161e1d0b49 0x5b82726a15a8512c)) (Q (N (w 675880 0x10b) (k 4870517 0x90146 0x95046494e36411d8516421905134)) (N (v 2736184 26) (k 6955129 0x591f031d02224e 0xd4e154b8c1442b405124)) (N (w 1724486 0x4136160146) (w 5919044 0x4546)) (K 3814500 0x1d4e46 0x13a85244)) (T (k 389509 0x163803010b 0xda1540d81440a41350761340d40560ce0460c80441833f037) (k 2823815 0x200d02131c 0x83a2547081445d81347040445d6034) (k 2490470 0x364b15071d4946 0x3424643d8264) (k 6685285 0x724546 0xcc8364b3c354) (k 1224811 0x71805020445 0x2de5652dc2542d82442d42342661651b81242ce065) (w 5656904 0xf64013f) (k 3510377 0x146 0x6ce054) (w 7749705 0x6020151)) (Q (N (k 860249 0x3010b 0xe016) (k 5128264 0x1d021b1c 0x9ae254)) (N (k 3035223 0x291d4946 0x171853645c4354) (k 6611063 0x2b130d020134 0xdd4485dd2465b9638577636532685285dce265d98185d1016532585085d04065)) (N (k 1888581 0xf041e07021401 0x3ea4652263653c62693be2673282653e81653e41440ee1343e00693dc0673d60653ce046) (k 6156391 0x524d0b4e 0xda8536408505354bc81641b605064)) (V 4083800 106)) (T (w 86088 0x290165) (w 4280661 0x191d4946) (k 2183254 0xf071d4946 0x42e244) (k 6287465 0x370b 0x2f38536438825423a244c30054c2e044) (w 1126740 0x73e121d0b39) (w 5328932 0x41d021b1c) (k 3084375 0x4c0931041d024e 0x63c5756384756323751330527562e17513085075) (k 6611557 0xd0f1b060204010b 0x38b85567e2e457c7437599c3657bc3553ec345dd4277d60267d40259d18257654255cfa249cec2472e024531d051750fb051651ef0515526705145b9a1343750507733e8506933b050670b80506535005059346050571950505535805047)) (Q (N (k 574565 0xf0716031d0b39 0xf635412a134) (w 4804964 0x300177)) (N (k 2707496 0x4546 0x448354) (k 6901847 0x2d0146 0xd2e244)) (N (w 1659460 0x7290146) (w 5849192 0x231b4546)) (K 3707253 0x72d140146 0x73046471826872e16468a12c)) (T (k 348500 0x411e360403013f 0x9e12c) (k 4538725 0x1d4946 0x82c4641d205364168154) (w 2445397 0x36370b) (k 6615129 0x180704022945 0xcb8575b4a47528c85375cb6275cb21547141445e6124cae075) (k 1224807 0x182d030704020b01 0x2c25652961695b9371672641651b8128512b706b2be0695b93706725a0652bc05a2ba0582b804a2b60482b003a2ae038) (k 5591908 0x360146 0xa9e354) (k 3408180 0xd03010b 0x1ab854776ae3776722750c62356a817519c8507503185045) (k 7676005 0x5020b1d60 0x49e355c2e055)) (Q (N (w 872760 0x3821) (w 5066836 0x55010b)) (N (k 2969672 0x481d46 0x5a8158) (k 7163973 0x2d041a020f01 0xdb4155db2059db0057dae055)) (N (k 1893749 0x16150146 0x3aa154) (k 6094935 0x35360146 0x1b5053641718535422a254ba4164)) (V 4018264 84)) (T (w 205380 0x163601410b) (k 4411513 0x161e411d0b49 0x86e14484c134844124) (k 2289799 0x47111b031d020739 0x46e058) (w 6504537 0x20c0134) (w 1257828 0x410b45) (k 5369913 0x3010b 0xa74385a70285a6e085) (k 3318101 0x1e0f481d0b39 0x60e13507a134) (k 7520361 0x60402013a 0x13e355e6e055)) (Q (N (k 4181 0x17040307020b01 0x23c4872363852303452222851fe1851f608b1ee0891d40871a408519404b18604916e047006045) (k 4903797 0x230f090146 0x11e0546496e16458615420c0514496012c96a064)) (N (w 2834536 0x1d4e77) (k 7032919 0x231b032d0f170146 0x5b1cf06ad700685b1cf05ad6e058)) (N (w 1781833 0x7370b) (w 5985380 0x1d0b4e)) (K 3887460 0x1b1d4e46 0x3485044)) (T (w 479812 0x3d1d021e39) (k 4620693 0x24230f1f221d0203211c 0x8e612c07805038) (k 2564182 0x350307191d4946 0x4ea154) (k 6616181 0x1b052d180702040f4601 0x73a565ce8465cd6365cb82694c34f267ca82651f285165b5a15426805144cc612ccee06919705065) (k 1507636 0x1b041807020b01 0x2ee3452a424b2882492762470782452e8147) (k 5652841 0x3e380146 0x5d82f26aaee1344492f1255a6124) (w 3621221 0x4c0146) (k 7794745 0x8020b0112 0x1488556727e0546737f053652088526539e05255514145ef4075ef2065ef0055eee045)) (Q (N (k 959845 0x3d4a380503013f 0x4601725a1d82581a92f12d1ea12c) (k 5194613 0x311d464e 0xf4051641e085144)) (N (w 3100996 0x122046) (k 7282793 0x1d0b4e 0x78e35497a254)) (N (k 1888613 0x1b050f04020701 0x4064551203553a82574021553fe14420a1343fc0593f60573d60553ee046) (w 6246472 0x293765)) (K 4129157 0x1f04031d021c 0x6e2465038052657b81447f20697ee0670c385065))) (S (T (w 49476 0x3d16031d0b39) (k 4210777 0x1d020934 0x6f246579424481e065) (k 2150486 0x3e1d3946 0x41e244) (v 6287420 34) (w 1097814 0x3d2f1719350146) (k 5259319 0x220656242755031d021b1c 0x10405364) (k 3084361 0x402012e 0x62a46562636562026561e065) (w 7390053 0x300b61)) (Q (N (w 577624 0x3e0146) (w 4768088 0x1f6d0146)) (N (k 2675061 0x36071d0b49 0x3d2464392164) (k 6869061 0x2d051a020f01 0xd22465b7c36528f05165d20069d1e06728e85065)) (N (w 1626186 0x146) (w 5648507 0x5c0146)) (W 3723588 0x146)) (T (k 307540 0x1d413f 0x9e148) (k 4505700 0x1d0b4e 0x7b4354) (k 2388041 0x7021437 0x38846523a3654a026549e065) (k 119 0xf040803060201 0x3250567714e05567e3a47722785467e3645728205367e32347e2c265e0a255dde245c68175b3416594815571014539a135dd6079dcc077c56075daa069d6a067ac6065d62059d44057906055d1a049cfc0475e2045cf0039c9e037256035) (k 1364837 0x290b45 0x29e154) (k 5558326 0x7360146 0xa9e254) (w 3453540 0x6b6730530146) (k 7651429 0x3806020b37 0xe68355e9e05922685055)) (Q (N (w 840020 0x3d4a3921) (k 4866405 0xa0f091b02220b01 0x9b046558c3659582671f5851650ff851448f4135082851349aa0699a806719b050659a00460bc0504499e030)) (N (v 2932792 83) (k 7131253 0x1b1d4e46 0x768264d8423c96a16410b05154)) (N (k 1888327 0x4140702012e 0x3ac5752244753a83753a42753a017539e075) (k 6083399 0x1b0f1d0b39 0xaa025cb8224c2dd0523519a0523420e154b581452ee1442e40513501c054b9e04cb480450780442db05035)) (W 3985493 0x1d0b4e)) (T (k 164965 0x4116360165 0x58144) (v 4362552 23) (k 2252902 0x230f071d3946 0x44a35442c34443c25441c244456154450144) (w 6467703 0x335c265b5d) (k 1228921 0x161e3641010b 0x26216426015425e1441ca124) (k 5374357 0x2527170f1b0703010b 0xa5612c1e4038) (k 3317863 0x54220146 0x66436466235465e264) (k 7524440 0x290245 0x38805365bf2265e60165e5e065)) (Q (N (k 667710 0x1b013f 0x16003415e024152014) (w 4903000 0x59230146)) (N (w 2805828 0x274703010b) (k 7001461 0x1f0a041d4e46 0x750364b9016404a0512434f85038)) (N (w 1749589 0x4b0738190146) (w 5951577 0x160146)) (K 3854424 0xd0146 0x58446511c45576036575e065)) (T (k 390021 0xf16031d0b39 0xd81340c21240de0360c8034) (k 4624474 0x56240146 0x51af15a8d8158) (k 2519128 0x1d0b49 0x4de134) (w 6738244 0x7360146) (k 1466964 0x7150245 0x26c255) (w 5689668 0x2946) (k 3408725 0x1d1c0b 0x6744856da3856aa2856e21850d1851346de08503185034) (k 7746181 0x100c05020d0113 0x176052755d8245eda13431905075c64045)) (Q (N (k 971080 0x2523380261 0x1ac238) (k 5144679 0xa5509542202060b37 0x5724759843549d41759e00795c927077212850759de058)) (N (k 3056261 0x302010d 0x5de144) (k 7254869 0x2002511c 0x77c144)) (N (k 1990759 0x1b12071d4649 0x3de3640e83543d21643d0064) (k 6213781 0x36293503010b 0x1b78536437c2542322442eb85164be4056080054be2048bde046008044)) (K 3703653 0xf0d03010b 0xdc4557ba3657582677402577d41347621256a81240330506519a85034)) (T (w 119124 0x162f03013f) (k 4211815 0x121503010b 0x7a046483824410615481013502005480c035) (k 2211926 0x3e1d3946 0x42e244) (k 6398309 0x360146 0xc3a238) (k 746631 0x73e3803010b 0x22625421824423416417613502013425406623206424e03e1f203c246039244038162b703724003617003500803423e030) (k 5357668 0x5554010b 0x9ac354) (k 3237237 0x4c091d4e46 0x63a164636154) (v 7458876 42)) (Q (N (w 643175 0x73e4d0b49) (k 4837495 0xf1f5604545a024e 0x239c706a940068239c705a93e058)) (N (k 2740264 0x1b0245 0x45a45552c25553e055) (k 6935653 0xf1d0b39 0xb8215426b85134d3e036)) (N (w 1622153 0x703010b) (w 5882197 0x7346)) (K 3789156 0x2d1a0146 0x73e02c)) (T (w 365669 0x3013f) (w 4571220 0x50146) (v 2478140 52) (w 6672472 0x1807023845) (k 1400922 0x7642d0146 0x1c02387401714a2b4148) (k 5369957 0x302010d 0x2b085385ac2285ac0185abe085) (w 3514965 0x19140146) (k 7589993 0x605040237 0x878457e6c2554aa245ec4055ebe045)) (Q (N (k 901434 0x64380261 0x5101713a1ac138) (w 5095528 0x696a1d4e0b)) (N (w 3003220 0x54030146) (k 7164005 0x3031041a020f01 0xdbe165db8065)) (N (w 1950052 0xf3e290146) (k 6095205 0xa531e010b 0xbaa2560dd85154087851440400505400685044)) (K 3703141 0x1b0d0f32010b 0x7d846558c36512035575426773a257100851657d61557d41445c01347d00697ca0670bd050657c80577be04619a85044)) (T (k 160357 0x161e3603010b 0x7e14407613406c12d06602d) (k 4407925 0x4111b010b 0x1403448862488722460742441ee851646d61545c814485213488406688005687e046) (k 2330965 0x121b1507010b 0x47825610214442013448205847e04607a044) (k 6464069 0x20c201c 0xc78385c64285c80185c7e085) (k 1230197 0x41032d36161e010b 0x5c34827815426c13c26212c) (w 5488775 0x27033921) (k 3085415 0x1e0f12031d0b39 0x66c24460c13508213467e03c5f6035008034) (k 7589943 0x2d180704140237 0x225055773858547527705375e5a355c24275e94175e92155e8c079e86077c02075e80059e7e05786a055)) (Q (N (k 750485 0x3d1501033f 0x18016417e154178144) (k 4952135 0x44c024d4e 0x850546597e16521385065)) (N (k 2871383 0x1d1c46 0x57e058) (v 7065688 84)) (N (k 1822853 0x3635290703010b 0x348244368144) (k 6017109 0x2d18010b 0xb7e354)) (W 3920452 0x2002511c)) (T (k 507974 0x160f19290146 0xfe254182b7245) (k 4616281 0x3041d021c 0x9043859002858fe085) (k 2588774 0x4b15071d4946 0xd44543f42644ec2444fa164) (k 6611015 0xf12142f02012e 0x1560567728d85577d18475d16465c6a385b6837594a36539c35522c05275d12265d10185d0a175d06165cd4155d0408522805075cfe065ca0055) (k 1508437 0x71829010b 0x2ee3542d634d29c14d2f81342e41252f2034) (k 5648459 0x1b0146 0x31c2441c6124) (k 3657798 0x5554221d0b4e 0x6e42646fe164af2b70661ac05064) (k 7848037 0x14021d60 0xc50155c4c055)) (Q (N (w 1028692 0x7034321) (k 5226596 0x1d0b4e 0x998354)) (N (v 3133544 67) (k 7270505 0xc011e0b 0x9964653e0455e0025579a24414605165dfe065)) (N (w 2056281 0x18071b1d0b39) (k 6266982 0x2f360146 0x3804640e6364ba8264bfa164)) (W 4182372 0x6b5422530146))) (S (T (k 23 0x40305020107 0x5385874fe3874be35748e28545e25541423539a18531815525608516c055004035) (k 2822741 0x4030d010b 0x201055878044877dc38567a2850be2451f7051856ac13419e8508502f85055) (k 2056533 0xf071b1d0b39 0x3f42564041540d81443a613540005401c044) (k 6287414 0x2d470407020b37 0xbea265c101651eb3f06bc0e069449370675d0065c0c03ac0a038c0602ac04028) (k 1049188 0x3e1d073946 0x204354) (w 5242952 0x5300146) (k 3133780 0x41161d46 0x604158) (k 7270519 0x3b13060c020132 0x79e354)) (T (k 508244 0x31638010b 0xfe146af9a7137) (w 4718916 0x1b041d021c) (k 2621480 0x120245 0x48a465396365506265504065) (k 6813045 0x4c1d464e 0xb6c1640fc05134) (v 1572925 44) (w 5767253 0x2703010b) (k 2822501 0x2010d 0x70c385676285708185704085) (w 7864389 0xd02012e)) (T (k 160869 0x16361e03010b 0x5c24a07a13407212d) (k 4456804 0x19380146 0x858244) (w 2351192 0x1d0249) (w 6553670 0x24f5d32) (k 1306727 0x1a4565 0x52134) (w 5505364 0x71b010b) (k 3408005 0xf1b0d0332010b 0x6aa46510a3550cc852656a82446a214469606768805768404a) (k 7602293 0x34a0b45 0xe5e254e46234)) (Q (N (k 750741 0x163d2f01033f 0x17e15417a144) (w 4980821 0x3154370b)) (N (k 2883687 0x231d1c46 0x58636457c35410705254584068) (k 7053652 0x1b0c0146 0x9604653b4455d7e165d78155d84065)) (N (k 1622917 0x511070402030b01 0x11645535035536613438805938605737c055384027) (k 6030164 0xf1d0b39 0xb84026)) (W 3932261 0x1d0b49)) (T (k 8281 0x316010b 0x4c48504a385046285044085) (k 4325446 0x3e4a1d0b49 0xac9a706ab001f04a844048) (k 2224233 0x701360b 0x3e2254) (k 6422868 0x1d0d46 0x2fe85265bfa2553901550e405065) (w 1179688 0x50146) (k 5374101 0x25271803010b 0xa4c05aa4a058a4604aa44048) (k 3084391 0x1e480d0146 0x64857562e175608165130850755f6065644058) (k 7471175 0x41161e06020b013a 0x1f90557526e0547537985375be4275e4c175e4a079b0ab7077bde075e4805ae44058)) (Q (N (v 655408 26) (k 4837497 0xf1d02044e 0x11b8515407805124)) (N (w 2752824 0x3453f) (k 6946903 0x11380146 0xb88364d3e254)) (N (w 1704022 0x4b15071d4946) (k 5882709 0x4546 0xb40144)) (V 3801132 67)) (T (w 393540 0x121b071d0b39) (v 4587608 106) (k 2490438 0x383e0146 0xb181f04a4c6048b101f03a4c4038) (k 6684773 0x31636154546 0xcc4264b3a254ad8234) (k 1402213 0x3382d3e4a010b 0x1c234829813c5a92f12d2c012c) (k 5628549 0x302010d 0xac4144) (k 3510375 0x551b05220146 0x6c83646623546c62646ba164529c70666b60646c4058) (w 7729241 0xb45)) (Q (N (k 902229 0x4a3e38450b 0x1a91f13d) (k 5111911 0x1a1d4e46 0x994364)) (N (k 2986308 0x848010b 0x88525501a2455be1575b81475c60575c4047) (k 7164757 0xd011e0b 0x3c6455dc6165dc4155772144)) (N (k 1930597 0x230f07290146 0x3c01543bc1443b612c) (k 6156358 0x30550f5422020b37 0xbca26529885245bc8165bc4069b21370671b605065)) (W 4059477 0x19380146)) (T (w 65860 0x163d031d0b39) (k 4210793 0xc01120b 0xea35579a24413705165824065) (k 2142853 0x12071503010b 0x3e6154420134) (w 6352948 0x30b37) (k 746117 0x230f070415020301 0x22e4551a025b19025918225702425522615520a1341fa12d224057) (w 5308436 0x6241d02211c) (w 3211588 0x146) (k 7385973 0x545322554d0b4e 0xbca464e1c2687ae164e2012c574064)) (Q (N (v 589872 26) (k 4763722 0xf24090261 0x518175756612f2791f8a727506f052386612f1791f8a71755181715a9241585001714a91a148)) (N (k 2617465 0x7010b3a 0x3e03544422640ea244526064524044) (k 6874213 0x182d010b 0xb7e15426b05134)) (N (w 1638964 0xf290146) (k 5828949 0x4a0f4b1d0b39 0x330144af21350f0044)) (W 3735656 0x53e0146)) (T (k 270965 0x412f4a1536013f 0x1833f24a08a2480a81640a61540a41440301341833f046) (w 4522341 0x380146) (k 2388071 0x1b043815020737 0x13c4654941654a60694920654a4058) (k 6619257 0x16360341150146 0xca4164b46154ae4134) (k 1344373 0x180b45 0x29c4640543442a61642a4154) (w 5570614 0x360146) (k 3412292 0xf1b0d32010b 0xf03450cb8525569e1576921476a60576a4047) (k 7668085 0x364b06191d0249 0x494465870265c10065)) (Q (N (k 828821 0x3d12030d21 0x19e154) (w 5046373 0x6b6a1b4c090146)) (N (k 2949253 0x1e480d0332010b 0x16c0506916a85067002050655b00595aa0570080555a404a) (k 7033973 0x30311f1b2f04020f4601 0x76a57522005475d0e375d8c27921f85275da417596815412c05144d9612cd9c075)) (N (w 1900852 0x7050146) (k 6094918 0x121b0d0146 0xbaa265ba8255ba6165ba41550dc05065)) (K 3703125 0x1f040f1d021c 0x7ba4651720536576a26712e051657b814457a1347b20697aa0670bd050657a4046788044)) (T (k 159849 0x3010b 0xa016) (k 4386902 0x23150146 0x138454830264856244864164) (w 2293834 0x6380261) (w 6488388 0x2b0c2002321c) (w 1237348 0x1641010b) (w 5440084 0x7370b) (k 3334996 0x220146 0x660354) (k 7524473 0x160b45 0x3870514424805124)) (Q (N (k 667718 0x16121907150146 0x1243541833f3451342641102541833f245164154) (w 4915284 0x530146)) (N (k 39 0x403020108 0x8cc68789e58788848712f8545786838783e3578082858022557e02457101857021656801555e20855d40655a0055564045004035) (k 6611033 0x504020f01 0x22e05567d66065d64055)) (N (w 1766244 0x190536070146) (k 5963861 0x150146 0xb643541b385154)) (K 3854932 0xf0d0146 0xde45576436574826572e25503385065)) (T (k 8581 0x163607020b0301 0x10646510436504626903a2670202650f81650ee1340ea0690e40670c0065) (w 4649064 0x225a5b57) (k 2556484 0x36071d0b49 0x32c054) (k 6735205 0x182d140146 0xade34c730164ce0154cb414c20b85134) (k 1507415 0x480536070146 0x2ea3642e83544c34734d2e4264) (k 5652581 0x63053e380146 0x5a612c5d82f06aae4068) (k 3596677 0x353010b 0x32852446e40460c105044) (k 7799125 0xf043602012e 0x37c0557520605475c44375c3c27527c8517527a85075)) (Q (N (k 958538 0x76425380261 0x1b22381601714a1dc148) (k 5144681 0x9060a04020b37 0x5763659882449e4065)) (N (k 2822277 0xf121e0403020108 0x1300556767c46767a3656783556762756702656541656520796500775d607564a0696420675a206563e05962c05756605561c0495e404704e045) (k 7274869 0x361d4946 0x7844643d2364ba4164)) (N (w 2032212 0x71d021e39) (v 6217800 53)) (K 4128901 0x5204034c1d021c 0x6de46510c852657881447ea0697e406701f05065))) (S (T (w 32824 0x1d033f) (w 4227396 0x1d4946) (k 1889383 0xf07031d0b39 0x4022443b823533223440c1640dc1543e81443a413540a0640240543d604439e035) (k 6287415 0x704252d274703370b 0x384354) (w 1081413 0x350738010b) (w 5275960 0x34557) (k 3178836 0xf0416360146 0xd81725a5f0258) (k 7360601 0x31024d1c 0xbce46512805265980244e14065)) (Q (N (w 553046 0x2f07193e0146) (k 4751477 0x4a1d0b4e 0x11a85164)) (N (v 2617400 52) (k 6808165 0x120f0a2f1d024e 0xd14575b72475d0c3751148517595214405885075)) (N (k 1225573 0x71915180304020b01 0x2aa25b28e25927c2570822552f01342dc12d30c055) (v 5800280 44)) (K 3702855 0x18072d140402012e 0x74057516e8547573a37573835473227572c1757260794c24f077720075714058)) (T (k 275557 0x1d4365 0x8e144) (k 4489589 0x5554221d0b4e 0x7a84646fe1647e6058) (w 2392181 0x3e1d0b49) (k 6574166 0x12130c024f5d32 0x70e254) (k 1343605 0x4a0b45 0x294364052234) (k 5526101 0x31d7039 0xa8e125) (k 3425124 0x3d4b050146 0xb281714a68c148) (k 7594325 0x182d07020b013a 0x3838557527505475c28375e902795ba2f277c1027522485175e4412c22305075)) (Q (N (k 799877 0x1205030142 0x18e144) (k 5005415 0x1b300146 0x99436458a35499016411f85064)) (N (k 2916455 0x1a1d4e46 0x58a364) (w 7106664 0xf1b7546)) (N (w 1864036 0x3071d4946) (k 6050644 0x3159540f3002044601 0xab046916d85465b90365b70265b6c1652e20506919605065)) (W 3965285 0x1b300146)) (T (w 163941 0x4116360165) (k 4342068 0x11151b010b 0x1e23485c13884e13607a13485a056856046854036) (k 2252870 0x1215070146 0x3f83642e4354360264202254456164454154) (k 5371527 0x213010d 0xac0134abe034) (w 1208372 0x3013f) (w 5402728 0x2317453f) (w 3084409 0x20020d50) (k 7471207 0x364b06151d0249 0x426465e4c165bde065)) (Q (N (w 688148 0x413e07290146) (k 4870740 0x532f1d024e 0x808546595436594e26504d05065)) (N (k 2781541 0x71d3946 0x4b2464476364456164164154450064) (k 6979705 0x4300146 0xd54144630134)) (N (w 1736758 0x161d0b49) (k 5932132 0x1e2d0146 0x5f023c)) (K 3810132 0x5204091d024e 0x16e0546513b0536574c2651398516519685065)) (T (w 422484 0x160146) (k 4620437 0x56245404031d021c 0x8dc05a8da0588d604a8d4048) (v 2523192 67) (k 6686053 0x184645 0xb42364ade34472a164cd0154) (w 1471316 0x16730b41) (k 5652554 0x230f641d0249 0x581715aad41586d01714aacc148) (w 3571783 0x360146) (w 7745673 0x3021c39)) (Q (N (k 861269 0x3e384a03010b 0x1c224a1d012d) (k 5144663 0x53044c024d4e 0x8e0547597c3549d417521285075)) (N (v 3043384 23) (k 7234661 0x2b2a020132 0x778154dd0144)) (N (w 1995109 0x36071d4649) (k 6156645 0x1f0a045331010b 0xbca2560bb852542a60514c0450505400785044)) (W 4096084 0x60146)) (T (k 82581 0x3d1b6201033f 0x381640361540341440301341803f0661833f0561833f046) (k 4276311 0x1119380146 0x6c03645b835482c164) (k 2171493 0x290336010b 0x348154430134) (k 5371015 0x5120d03010b 0xe28557538a46508f0537523c3652e805254ba0244b1e2342fd05175bf41651b9851546e61445ca13431285079312050772f705075c4a069c48067bdc0653100505619c05054c40046670044c3e038c340365a2034) (k 1147013 0x7153503010b 0x212144) (k 5341305 0x5422096146 0x9a4464a061441c68513417a85124) (k 3236725 0x4c311d4e46 0x6361646341540f605144) (k 6611783 0xf0602030b0110 0xe2e575bd4475dc8379da6377b243751fd05275e04254d3a23c27205175408144ce413530a13416605075118044e3403cca003504e034)) (Q (N (k 618885 0x73e3803010b 0x12a1541021440a813507a1341380561340461823f037) (w 4816997 0x1d0b4e)) (N (k 2720100 0x4b191d4946 0x4ea244) (w 6901863 0x240146)) (N (k 1626709 0xf074a031d0b39 0x3341540c814432e13432412d) (w 5865541 0x3010b)) (K 3707509 0x1803072d150146 0x73646471a268734144)) (T (k 8329 0x403020140 0xbc4650ba3650b62650b4065) (k 4555109 0x191d4946 0x7c24646b8364) (w 2457941 0x1938070146) (k 6644052 0x181e0245 0xb4c46528185365cb4265cb0165) (k 1409352 0x2d184921 0x1ac238) (k 5587268 0xc125b010b 0x2a805355aa03452a185255a86245ab0157aac1472ab050572ac05047) (k 3408261 0x81b03010b 0x6da46510e3556d61556d01446661346cc0696c20670c0050656be0576b404619c85044) (w 7700568 0x17114661)) (Q (N (k 864570 0x644921 0x1601713a1ac138) (k 4866901 0xf04031d021c 0x88054659b036597026799a13495212504c85065974034)) (N (k 2949509 0xc3203010b 0x9052650182555c81555c21445c01345ba0675b4057) (w 7168089 0xb45)) (N (k 1929321 0x2307290146 0x3b616411c1543b4144) (w 6127672 0x4e77)) (K 4001897 0x1d0b4e 0x7b62545782447b4054)) (T (w 205412 0x16010b41) (k 4412277 0x412d161e4d0b49 0x1e9851646d815484e14486e12c) (k 2290053 0x191b0315020107 0x13235541a25547c1553fe1442f013447a057474046) (w 6521156 0x3b0c2002321c) (k 1274196 0x411e16010b 0x7013c) (w 5472580 0x11010b) (k 3375428 0xc031e010b 0x63a25762824961824707e24503105055) (k 7569479 0x2f3602012e 0x270855751648547537e85375bf8275e74175bf6075)) (Q (N (w 753736 0x1d413f) (k 4866356 0xa030f041f090201 0x214854579022598f82570840525557a2459681579561479880599840570bc0505598004997c047974045)) (N (k 2850919 0x54224d0b4e 0x574354) (k 7032921 0x31b0146 0x3b01442ba124)) (N (w 1802280 0x2046) (k 5980789 0x140a1d4e46 0xb744640d8051640808515404405064)) (K 3899972 0xc1e014e0b 0xf4345)) (T (w 487511 0xf3d290146) (w 4686420 0x221d021b1c) (k 2588742 0x47033e0146 0x43a4644e6244b324704a4f60481924703a4f4038) (k 6783045 0x402012e 0xcf4465b623652328516523185065) (w 1540165 0x71815010b) (k 5734724 0x3d38290146 0x5d81725aadc258) (k 3616873 0x146 0x6f4044) (k 7823461 0x801480b 0x5162551490506527e85055)) (Q (N (v 1011801 60) (k 5210485 0x1b1d4e46 0x990464)) (N (k 3093605 0x4546 0x5f0154) (k 7270489 0x1d02311c 0xbb6465794244df4065)) (N (w 2060629 0x4b07191d4946) (k 6258760 0x290165 0x2f185254)) (K 4153449 0x1d0b4e 0x7b6254))) (S (T (k 16426 0x4a383e1d0b 0xe81713a00c138) (k 4210759 0x150201143a 0x6ee5755cc47581437578035481027580e17580c075) (k 2113637 0x1807031d0b39 0x3e6244400144) (w 6295608 0x3e7121) (k 1044788 0x230f1b0715030201 0x20e34519c24b18c24917e24701c24520614720c047) (v 5259312 26) (k 3162216 0x4116360146 0x5a812c) (k 6611541 0xf1f0504060201 0x21f05567bbe3657a2355da2267d1625712b85165e2a155972134e24069e160670b805065e12059e0c057de4055)) (Q (N (k 540805 0xf071b031d0b39 0xc82440f014410c04a) (k 4735349 0x674a1d0b4e 0x2392705a1f81703a56c038)) (N (k 2621561 0x161a410146 0x50c1444d41344c61244d2038) (k 6807925 0x1e1d0d46 0xd0e57594c4753a0465d0c375d00275ca62651548517522a851341528507528685065644038)) (N (k 1225541 0x718042903020108 0x3084652fc3652de26b2ca2692c22671d226530e16529a12d30c065) (k 5648475 0xf1b0d0146 0xc8055753204652c585275b162651a105254684244b142342bb05175aec1655a41242c305075b0c065)) (W 3686724 0x3b02010d)) (T (k 275045 0x1d4365 0x8e15408c144) (k 4472886 0x31092f1d024e 0x1248527588c17517405075) (k 2375720 0x124546 0x480244) (k 6464647 0x12050302010d 0xc88254c70244c60234c8015470c1445e0134c92056c7e054c90046676044c8e038c8c0365d6034) (k 1323348 0x44010b 0x58236) (k 5484677 0x26035b010b 0x2a485265a922552a4050692a30506729e85065a90059a8c057a7a055) (k 3424328 0x7346 0x68c354) (w 7614568 0x183f45)) (Q (N (k 799365 0x1b031d3942 0x18e15418c144) (w 4997205 0x1d0b4e)) (N (w 2900055 0x1d4e46) (k 7094628 0x1b30016e 0x57e154)) (N (k 1623175 0x12050307010b 0x36e24432823437e16410415434a14439806637c06439405608005438e04634004438c038) (k 5873767 0x3123595430020f044601 0x1af85575aae47916d05475b94375b92354b8e2750d585254b6e175b6a075b8c058)) (K 3948631 0x696a481d0b4e 0x78c058)) (T (k 136069 0x1b16031d0b39 0x48144) (k 4341830 0x412d161e4d0b49 0x84e24484c048) (k 2236502 0xf07290146 0x41e244) (k 6393961 0x352f0146 0x2ed853641bc85264c50064c4e054c4c044) (w 1192020 0x1d4346) (w 5378136 0xb45) (k 3084393 0xc011e0b 0x1328516564e06564c055) (k 7475321 0x161e411d0b49 0x1fa0516426f0515437a8514415a851241f985068)) (Q (N (k 667702 0x6338033e0146 0x3a2f02a14c028) (k 4866135 0x2f1e1d024e 0x11e85575080054759583759563542198527595225494c17521805075)) (N (k 2740581 0x3e38070146 0xac02723a454164ac1a712d4c412c) (w 6959208 0xf1f214e)) (N (k 1700229 0x120307010b 0x32e13434e05634805434c04607e044) (k 5877865 0x7054546 0xb4e464b4c1445f2124)) (K 3814244 0x1d4e46 0x3405024)) (T (w 406389 0x1603010b) (k 4595812 0x60146 0x7d23546ce254) (w 2490456 0x1d0b49) (w 6697813 0x18294546) (k 1451093 0x2d03010b 0x1c2236) (k 5652538 0xf1b27013f 0x1b62385d81715aace158b381714aacc148) (v 3555672 106) (w 7749703 0x2a3b4f325d)) (Q (N (k 933960 0x4a383e1d0b 0xb401312a00c128) (k 5128246 0x696b1b036a4c090146 0x9a2364)) (N (k 2950021 0x120d03010b 0x805265020255170851445c2134173050675cc057) (k 7165287 0xf531d0b4e 0xdbe234dc6164774154dba134db8034)) (N (k 1975381 0x71d020f39 0x3c8144) (k 6165093 0x54554d0b4e 0xbc612c)) (K 4055143 0x551b54140146 0x1cf053645bc3547ce26458e2547c4164529c70667c00647cc058)) (T (k 82069 0x414a3803013f 0x512704a02c048) (k 4276294 0xf1b080146 0xfc4550ee8526583025582e16582c155) (k 2171237 0x350736010b 0x36815421214443013442c056) (k 6287463 0x29351d0b49 0x2f3054743863642383541c005274c28164c101546f80645d0054) (w 1126486 0x3d0719350146) (k 5259326 0x31d021b1c 0xa2e034a2c024a22014) (k 3204197 0x146 0x628154624144) (k 7360853 0xa0f041f1d021c 0xbd2465da4367e28269e222670bf052657b81440500506557a044)) (Q (N (k 590164 0xf07161b1d0b39 0x126146) (k 4763769 0x4a30010b 0x92c16456c1240e89f016)) (N (k 2703430 0x473e1a0146 0x4464644e6244b4a4704a52e0485b34702a52c028) (k 6869093 0x270d0f010b 0xd3625515785165d34069d3206715705065d30059d2c05728e85055)) (N (k 1654870 0x3507360146 0x32c244) (w 5849176 0x230f6146)) (K 3748964 0xb45 0x68c234)) (T (k 271221 0x411e361603013f 0xac1540a414409a12c09802c) (k 4538708 0x1d0d46 0x1644558823550e8852658642557f8065) (k 2388073 0x50402070b37 0x13e3554ac055) (k 6615127 0x161e36180715024145 0x4c34f6854c34f5854c04f4854c2cf3854c2cf2854c2cf1853609f085) (k 1344885 0xb45 0x5c3442a6154) (k 5587031 0x307360146 0xaac364a9c254) (k 3413093 0x4a0f1b031d0b1c 0xcd0514469c12503205044) (w 7680105 0xb45)) (Q (N (k 864554 0x24321 0x1a81714a1ae1481e81713a1ac138) (k 5038185 0xf1b1d0b1c 0x9ae1549ac054)) (N (k 2953303 0x3e380146 0x5a61685682706a5ae0685d82704a5ac048) (k 6611049 0xd04020b010f 0xdca567dc8457dc23557702553c4245dc0075dbc065db6055dac045)) (N (w 1917284 0x7150146) (w 6099557 0x120146)) (K 4001895 0x55544d0b4e 0x7ae3645743547a8164b51b70667a60647ac058)) (T (v 213304 67) (k 4407350 0x412d3603161e14020b37 0x8065756f847587237584a27587017586c0790633f0775d0075) (w 2310244 0xb61) (w 6504535 0xf141e020132) (w 1257812 0x730b41) (k 5375125 0x251b170703010b 0xa68154a64144a5a12c) (k 3318084 0xf120c32010b 0x63625762424961424707624566415765a14703085055) (k 7520359 0x4b1506024d49 0x13c465e64165bea065)) (Q (N (k 667750 0x160711192f1d3946 0x1283641122640d42541813f245168164) (k 4931685 0x1d4e46 0x96212c)) (N (w 2834520 0x1d4e0b) (k 6611047 0x33031b0432020b010f 0xda8677da6567da2475d9a465c6e38595a37575a3653ae3551538527522a05265d98185d50175d0a165cd815532585085d94079d8e07714e85075d7406922805065d72059d6c05728305055)) (N (w 1781831 0x74d0b49) (k 5980277 0x91d4e46 0xb6c4640d605164)) (K 3855221 0xf1b300146 0x76446476026876c16457c15412d05144768064)) (T (k 462953 0x3d36010b 0xec244) (w 4661588 0x221f1c21) (w 2572628 0x380146) (k 6616149 0x52d18070402012e 0xb5e57528105475ce2375cd22794c34f2772800527520d05175738154ce6144cb212c19705075) (w 1512292 0x38070146) (k 5652837 0x3e380146 0x5d82f26a4482f12d5ae12c) (w 3621205 0x1d4946) (k 7799941 0x3b0f0c14020132 0xed8154)) (Q (N (w 999780 0x3e0165) (w 5194101 0x41d4e46)) (N (k 3093093 0x120146 0x5ec144) (k 7286888 0x4869010b 0x78c048)) (N (k 1991781 0xf071d0b39 0xf63543e60343d0025) (k 6242374 0x2d3e4a4d0b49 0x1eab704abec048)) (K 4132969 0x1d0b4e 0x78e254))) (S (T (w 49460 0x153e030b01) (k 4240245 0x4c1d4e46 0x6d41645c61540f5051446a6064) (k 2142597 0x150703010b 0x4001542f214442013441c056) (w 6336596 0x4370b) (v 1097776 52) (k 5267829 0x6730550a0146 0x5c81f12d17e0512c) (k 3089781 0x41161e360146 0x61816461415460612c5fc02c) (w 7389285 0x4a610b)) (Q (N (k 573543 0x163d0f290146 0xf23540de25411c058) (k 4768072 0x240f7821 0x6b05238)) (N (k 2617430 0x3504290207013a 0x39857525447551e3753ce3544e027551c175486075) (k 6611017 0x8020b010f 0x1568556728e05467d40365c6c275b7a265d3a145d38075d2a065d24055d1c045)) (N (k 1622149 0xf1b070403020b01 0x33645510a35533225532815532005b31e05731c04a) (w 5648505 0x20151)) (K 3711589 0x74546 0x71c144)) (T (w 307524 0x3601413f) (w 4505668 0x1d0b4e) (k 2392949 0x36074d0b49 0x36a164214154498144) (w 6594646 0x285e26020132) (k 1344084 0x290245 0x2a046529c365298265294165) (k 5546885 0x12031d7039 0xaa0154a9c036) (w 3453032 0x67300146) (k 7651397 0x6020b013a 0x38985465279053652270516522685065)) (Q (N (k 828309 0x1b073d030d21 0x19e16419c154) (k 5005636 0x41e1d021c 0x878535596e25799415704085055)) (N (w 2932790 0x69680367300146) (k 7033957 0x1b0f1d0d46 0x96c5753be56514c05475d58375ce236514a8527528005265da0175d9e16576615420a85144d8212cd9c075)) (N (k 4485 0x40f0507030201 0x41246740e3654083452222651182453ec1653cc1453c40693ae06731a06539c047) (k 5873972 0x280d0f1b0302010b 0x2e705457b9c347ac426529c8525929a0525708285255ab22495c0245a72239a6823720a235b98167b92157b86149b76147666145b66139b5a1372ec1352e6050672d9850592d6850570bb050552e1850492dd85047199850452e485037)) (K 3928153 0x1e014e0b 0xec3451378515579c055)) (T (k 164709 0x4441160165 0x56144) (k 4362326 0x60146 0x858154) (k 2277416 0x1b450b 0x448244) (w 6467673 0x20c0134) (k 1228917 0x414a383e010b 0xe81703a) (w 5415252 0x171b013f) (w 3322724 0x150146) (k 7520327 0x292d071815021437 0x1fb8557515c8547538885375bf0275e64175e620791b44f077bea075e5c058)) (Q (N (v 667708 21) (k 4866151 0xa23540904020f4601 0x97057558247596c3759683542188527511d0525494c17595e0792180507595c058)) (N (k 2736233 0x71b010b 0x3fc35436425456006455e05455c044) (k 6955621 0xf1f0a04091d024e 0xd5c575b8e475d563751160527574e14405a85075)) (N (w 1749333 0x4b07191d4946) (k 5878612 0x2d0518040f02074601 0xaac45916f05455b58355b52255b4e1594c2c7157b48155b5c05919885055)) (K 3702887 0x1b0f1d0d46 0x76e57558247511a46576a37576635413e0527576225474617572c16513c8507572006575c058)) (T (k 418132 0x1638010b 0xd2146) (w 4624472 0x146) (v 2519112 52) (k 6733929 0x1807290146 0xcdc1445b92f13560a134) (w 1492053 0x70b45) (k 5681749 0x294546 0xadc144) (k 3511397 0x1b031d0b1c 0x6683546c61250c1051246b602501f85024) (k 7774516 0x100c1213020d01 0x176852655da2353b605167ed813731885065c62035)) (Q (N (k 958522 0x2325150245 0x1a8175651612f269448af2651aa2381612f169448af1651a81715a1de1581e81714a1dc148) (k 5161061 0x54370b 0x982354)) (N (w 3064132 0x302010d) (w 7254133 0x20151)) (N (w 2011732 0x4b12071d0b39) (k 5370695 0x60329010b 0x2f605595bd4495b24395bf42951b705254a9423cbe819537a144230134bdc095108044006034)) (K 3703637 0x40f031d021c 0x7d836577426976e2676aa26510e051657b813474e12503305065788034)) (T (k 82837 0x162f121503013f 0x3c154034144) (k 4211061 0x121302010d 0x70a1445da134706044) (w 2211910 0x44383e0146) (w 6402389 0x290146) (k 1159257 0x1707370b 0x216244) (w 5357636 0x275503010b) (w 3260772 0x91d0b4e) (k 6612087 0xf060302010d 0xc78244dce235c64234e081545dc044e3c03cd040355d6034)) (Q (N (k 9093 0x1107161503020108 0x1164650e036504c26904026702626514016513e06913c067130065) (k 4616327 0x240f1f04031d021c 0x11b054758ec17594207993c0778d2075)) (N (k 2736182 0x2747030507021b01 0x45856552a3654f226554a1655b3cf06b5480694493706714a06554603a54403854002a53c028) (k 6869317 0x2902010f 0xd3c465b80365d3626527305165)) (N (w 1687640 0x70146) (w 5881941 0x4167346)) (K 3707765 0xf1807142d0146 0x71e26873c16416f0515473414472812c19905064)) (T (k 365413 0x3013f 0xb8144) (w 4571204 0x146) (k 2389095 0x111a0703010b 0x3502644b82440e01544961354321340260544bc03c492035418034) (k 6615159 0x27180407150245 0x4c34f6754c34f5754c04f4755b8b73754c2cf1754c2cf0790e89f0754c2cf06acbe0684c2cf05acbc058) (k 1400920 0x2d18070146 0x1be128) (v 5615672 52) (k 3514725 0x55220146 0x18105058) (k 7716965 0x34a0b61 0x4a8154)) (Q (N (w 901432 0x27349) (k 5095496 0x1d774e 0x978354)) (N (k 2986087 0x5422030146 0x5be3645bc354) (w 7188837 0x1d0b4e)) (N (w 1950020 0xf0146) (k 6095189 0x1e1d0b39 0xba825619a0525422c144b56135022044)) (K 4002917 0xf010b 0x764145036850347a602501d85024)) (T (k 237908 0x36161e010b 0x5823a) (w 4440132 0x4436370b) (k 2330711 0x4815070146 0x3fa3642ea354134254476164) (k 6505333 0x2b0302010d 0xc76134) (k 1229941 0x4103361e2d16010b 0x5a34827615427214426a13c26012c) (w 5488773 0x2725010b) (k 3085157 0x120d031e010b 0x63c26762a25961a25707c25567214466a13403005065) (k 375 0x11060504030201 0x22205467bfe3678683473828526527405165e5814548e135ebc069eae06724185065ea4049ea0047e40045e98039e7c037256035)) (Q (N (w 766292 0x16194a03013f) (w 4956249 0x1d0b4e)) (N (k 2851124 0xf1f041d021c 0x7852555781595741570bc8515557c057) (k 7053429 0x6714220146 0xd7e26475e254646234b594705ad7c058)) (N (k 1622853 0x729010b 0x30848537838533628537e18534613437c085) (k 5873753 0xc010f0b 0xd905465b86244b80155b7c055)) (K 3702905 0x2002511c 0x77c244)) (T (v 507952 26) (k 4621461 0x561f220902030b58 0x8f81548ea12c) (k 2605412 0x4b071d4946 0xd04544ea244) (k 6783845 0x1b04020f4601 0xcf42551f405155b66144) (v 1556797 67) (w 5746777 0x146) (k 3409287 0x403010b 0x1ab854646e21640d4051447000666de0646fc0460c005044) (k 7848005 0x402012e 0x37d0546520785365c4e165c4c065)) (Q (N (w 1028676 0x7034321) (w 5226564 0x1d0b4e)) (N (k 3088505 0x163604410146 0x6061646021545fe1445ac1245fc068) (k 7320437 0x4c480146 0xbaa46499416458a064)) (N (k 2077540 0x15070146 0x126354) (w 6275428 0x360146)) (K 4169798 0x6b1b5422090146 0x7ce36465e3546c62647fc164))) (S (T (k 8277 0x3e163d1503010b 0x26485024385020285018185016089010087008085) (k 4202582 0x41161e1d0b49 0x6b05641e985354) (k 2057301 0xf071d0b39 0x20e3544041343f81253da1244000343f0025) (k 6295594 0x2d470146 0x1ea2f13ac08138) (k 1049428 0x15070146 0x204354) (w 5251144 0x9546146) (w 3133796 0x16360146) (k 7270741 0xa12041e1d021c 0xbbc465dc6369da03672c885365dfa2671110516599a14403e05065588044)) (T (k 463973 0x163803010b 0xf6354102134) (k 4616325 0xf06031f04090201 0x210055671180536593835593606b9300699160670690506591005b90c059908057566055) (k 2626149 0x124546 0x480154372144) (k 6807909 0x31040a1d024e 0xd08575b6e47522c85375228852751558517515285075) (v 1581373 67) (w 5775924 0x146) (w 3678532 0x2b0c2002321c) (k 1399 0x60504021301 0x23305577c523778cc357f0425532185175edc155c8613531585075ec8055c56035)) (T (k 270392 0x160245 0x9246509036508a265088065) (v 4448840 23) (k 2367542 0x4b15071d4946 0x3d0364) (k 6464133 0xc0201130e 0x708355ac02755d8255c8815531985075c7e055) (k 1307237 0x44010b 0x5423628a154288144) (w 5513556 0x7481d7039) (w 3416165 0x67300146) (k 7594103 0x47180407020b45 0x1b44f5755b8af3755b8af1751b44f0790e89f075532bf06ae8a068532bf05ae88058)) (Q (N (k 745545 0x3050142 0x19248519038518a285188085) (k 4989033 0xb61 0x978124)) (N (k 2888548 0x231d1c46 0x10785354) (k 7053669 0x2f290146 0x3b6154cdc13411c05460a034)) (N (k 1839191 0x164d0b49 0x36a354352254) (k 6017604 0xc5b0f010b 0xb82245b7e1452d705057b88047)) (W 3932773 0x1d0b49)) (T (k 135813 0x1b0316010b 0x48144) (v 4325448 74) (k 2236486 0x3e380146 0xb61af02a448028) (k 6422901 0x31d4e46 0x2e9054641ba853640e4851640e405064) (k 1171513 0x3e0146 0x24c06424a054248044152014) (k 5378122 0x2527610b 0xac9af15aa48158) (w 3285093 0x146) (w 7479397 0x290165)) (Q (N (k 9607 0x7163803010b 0x1402641202540f82440a223507423413216410e1540cc14403213501813416a06613006416605610a0541620460c004415c03e15a03c15003914e038183c703714a03602a035008034148030) (w 4857957 0x1d0203211c)) (N (k 2740282 0x274703013f 0x1da3713a542138) (k 6955127 0x590f1f0327221d024e 0x239c706ad4a068239c705ad48058)) (N (k 1700164 0x729010b 0x304375334275344175348075) (w 5906536 0x4161d46)) (K 3809653 0x311d4e46 0x74c46474a36474816413e85134)) (T (k 389428 0x316010b 0xca3750b82790ac27707e2750c41750c8075) (w 4595780 0x146) (w 2494536 0x480146) (k 6685012 0x184a1b0245 0x728455cca355cc8255cc4155) (w 1450069 0x4403010b) (k 5369989 0xd0f1b06040302010b 0x2c905567b244570c6853651a08535568225531a245b1e155b1c07bb1a079b18077abe0752bf0506b2bd850692b20506706905065b0a05bb00059afe0575a2055afc04baf6049ac80471a4045) (k 3543652 0x6b1b056a0146 0x660354) (k 599 0x8050c03020d01 0x38e85687e3a387edc28531f05265c7c235ed4185ed2089ed0087ec8085175050655d4035)) (Q (N (k 860234 0x640146 0x1c013a1be1381b612a1b4128) (w 5120070 0x55306f090146)) (N (w 3018839 0x4c0146) (w 7213413 0x531d0b4e)) (N (k 1974869 0x71d021e39 0x3c81540f4144) (w 6168884 0x177)) (K 4059733 0x60146 0x126154)) (T (k 13445 0x3e163d1503010b 0x1e134) (k 4210807 0x3b4f020132 0x79e35470e254) (w 2170983 0x364b151d0b49) (k 6365289 0x1803730b49 0x2f105464bf2134be6124) (k 1118549 0x70f3e121d0b39 0x22c15417a13502213422a056228030) (w 5308500 0x1d021b1c) (k 3203941 0x146 0x628154622144) (k 7413861 0x1d0b4e 0x98a3547b4154)) (Q (N (w 598612 0x160146) (w 4763736 0x591f6d0146)) (N (w 2691172 0x36010b) (w 6889575 0x271d0b4e)) (N (w 1639012 0xf3e016e) (k 5369991 0x270f1b2603010b 0xce0547533835529705175a5c1552cb850792ca0507729085075b2e059b28057a42055)) (K 3707001 0x74546 0x72a46472814468a124)) (T (k 332116 0x362f4a013f 0x182b724a08c248182b7146) (v 4517944 26) (k 2429033 0x4b070b61 0x4a8064) (k 6619765 0x4144163603290146 0x1fe05134ae412c60a038) (k 1380708 0xb45 0x58344) (k 5578806 0x171d4946 0xaa2254) (k 3477591 0x530146 0xcb05244) (k 7675973 0x4414020b37 0x3850546527685365c30165eaa069ea8067c2e065)) (Q (N (k 860186 0x24321 0x1b614a1b41481b213a1b01381aa12a1a8128) (k 5046629 0xa55300146 0x17b0512c)) (N (k 2957653 0x3e381d46 0x3601f04a5a8048) (k 7034215 0x1b2f0f150146 0xd9e27420005254d8623c3c2164cde1442738513411a064ca604416685034)) (N (w 1909060 0x1a0146) (w 6099301 0x1b4c0146)) (W 4005989 0x69481d0b4e)) (T (v 204872 67) (k 4386918 0x6150146 0x1344547c626485a244864164) (w 2293849 0x1d600b) (w 6468469 0x331302010d) (k 1229177 0x410b45 0x26c16426a154268144) (k 5374869 0x250f071703010b 0xa68154a5812c) (k 3318068 0xf120c32010b 0x668355634257622249612247078245662157658147) (k 7520329 0x6022937 0x1fc8546515d8536538a05265e68065)) (Q (N (k 667734 0x160f3d1d3946 0x1443640fc3541382640ce2541833f245168164164154) (k 4912228 0x1d4e46 0x57e254962024)) (N (k 2826373 0x304c0331041d021c 0x1060526556e06956806700205065) (k 7016549 0x4050f024601 0x22f05165d6806922e85065)) (N (k 1745220 0x1b1102070b01 0x11434536214736c04936a047368045) (k 5964356 0x1718024601 0xb64145)) (K 3855188 0xf1b1d0d46 0x5864650f245513a0536574c26573025513985165724155768065)) (T (w 467540 0x123e070146) (k 4661540 0x240f1f0157 0x6c05028) (k 2564150 0x47033e0146 0x191bf03a4d8038) (k 6758740 0x2d06183d2902012e 0xb56465ce0365cd02694c247267271852651658516519785065) (w 1516372 0x36070146) (k 5652585 0x3e3805630146 0x1a68516468e154ae81445ae1241a605068) (k 3408773 0xd1203010b 0x1044550d2853656d01346a21246f20696f00676de0656ee0576e803619c85034) (k 7799157 0x1e481d0d46 0x39d05475e744659ea27550e265c421341438507527a85065)) (Q (N (k 958554 0x764250146 0x1b62384601714a1de148) (k 4617351 0x51204031d021c 0x1210557508f053759fe27598c24420f051759c01545901349f80799f607719f050759f00569b60549ee0389e8036566034)) (N (k 3088472 0x121e0245 0x5f24655ee3655ea2655e8065) (k 7282791 0x694c6a481d0b4e 0x78a464976364bb0264dea0685c81f04ade8048)) (N (w 2039893 0x18071d0b39) (k 6234184 0x1d4965 0x2ec85254)) (V 4137048 106))) (S (T (w 12425 0x3013f) (k 4210775 0x5253044c1d024e 0x6f05751730547581a3757903541380527581817513405075) (k 2138197 0x715010b 0x40a48530c38542228541a185418085) (k 6287417 0x370b 0xc1a054c1804428885014) (w 1081417 0x1707370b) (k 5267514 0x2755030157 0x1522f13aa12138) (k 3089525 0x410f161e360146 0xd81726a5f226861816461215460212c) (k 7360615 0x30550f540602220b37 0x7aa575e22375984354bc2254e0e175e1e0795c92707721c85075e18058)) (Q (N (k 541829 0x71603010b 0xca354114134) (k 4730983 0x590f1f06040330020b01 0x92e57591417990a17507105128502b707b92a0791f9270772108507592805a92605892204a91e04891803a8e6038)) (N (w 2662501 0x71d0b49) (k 6808677 0x311205040a021d4e 0xb7857522105475d0e37521f8527512d851759561540b885075)) (N (v 1613885 44) (k 5788261 0x230f290146 0x326154aee13410c0545a6034)) (W 3711077 0x3e0165)) (T (k 270457 0x1e36040341013f 0xa016409c15409a144012124098048) (v 4497496 84) (k 2392693 0x164d0b49 0x352164498144) (w 6594614 0x3326020132) (k 1343861 0x3e4a380b45 0x298364) (k 5546373 0x112903010b 0xa98154) (k 3412071 0x567300146 0x1a50546469e36469c2640522f06a69a068b382705a698058) (w 7643241 0x4b18070b61)) (Q (N (w 827541 0x4a3d03013f) (k 5005417 0x121d0b4e 0x12085154998054)) (N (w 2924614 0x54090146) (w 7119188 0x1f1b0146)) (N (k 1876008 0x4546 0x372244) (k 5873783 0x2c2a020132 0xb98354)) (W 3973205 0x140146)) (T (w 172356 0x410165) (k 4362310 0x50146 0x858154) (w 2265444 0x71d3946) (k 6463621 0x2b062a13020d01 0xc66375c64355704255c60155c5e079c5c077abe075c5a059c580575d6055) (k 4229 0x18050403070201 0x31446731236530a3452fe2652e01652cc06b2c40692ac0671a406529004b27e04925804704e045) (k 5415204 0x270f1b013f 0x1b4028) (k 3317847 0x11380146 0x65a364658354) (w 7512149 0x36010b)) (Q (N (w 688212 0x1d4046) (k 4870996 0x41e1d024e 0x820546521685365950265215051650ba85065)) (N (k 2793829 0x4b1907380146 0x3f246435a364) (k 6980469 0xa041d4e46 0x74a154d5412c05a05034)) (N (k 1744966 0x38231b4b171807020132 0x11245535c25535a155358055) (k 5939524 0x181e2d290146 0xb4025819805054)) (K 3842404 0x310146 0x3585044)) (T (w 434772 0x160146) (k 4624458 0x5624090261 0x51af15a8d8158) (k 2523716 0x4116360146 0x4d8138) (k 6727029 0x362d1e0146 0x5ee34cb5216426985154cc814c1f105134) (k 1483861 0x180b45 0xae13f125) (k 5652568 0x231b4a0245 0x68a455ade355ada2551be128ad8055) (k 3510613 0x1b010b 0x6bc2561141446d8046078044) (k 7774279 0x141e020132 0xed8354c82254)) (Q (N (k 958520 0x23173e0245 0x1d84551a8128) (w 5152872 0x90b61)) (N (w 3055749 0x2a3b02010d) (k 6611065 0xd020f01 0xddc35577a255dda075dd8055)) (N (k 1990757 0x481b1e071d0b39 0x3da2540c22443d8056) (v 6201404 23)) (K 4055381 0xf1b1d0b39 0x7c625612a14473413501c044)) (T (k 102740 0xf1b3d03013f 0x18037156182b7146) (v 4300888 106) (k 2203781 0x12030738010b 0x3442543da154) (k 6397992 0xc0146 0x30e85165c3a15530e05065c38055) (k 746373 0x1711040702030b01 0x1a225b1922591842570262552101341fc12d23a059238057232055) (k 5259383 0x121b1a090146 0x9a84640eb0537408905354a34174a1a1549ca07459a054) (w 3248484 0x4c1d0b4e) (k 6612055 0x60f04031d021c 0x38b85575bd8475dca379da83772c90537511305275e2a2549b2244d5a235938234e061547da144d1213567813405185075de4054580044e3803ccfe035566034)) (Q (N (w 631124 0x71d3946) (k 4730987 0xf1d04024e 0x1188525407105124)) (N (v 2703944 52) (k 6902357 0xf1d0b39 0xd2e125)) (N (k 1627221 0x4a0f07031d0b39 0x33414433013432612d) (k 5873735 0x2d2f071802040f4601 0x1b085565aaa46916e85465b5e365b5a354b54265b50165b4a0694c24f067b44065b38058)) (W 3773540 0x2d1815070146)) (T (k 365157 0x3013f 0xb8144) (k 4517991 0x17112f380146 0x8324747c84646564541d6053746be3645b435416a2548b21748ac1648a215414a054) (k 2453591 0x12190538070146 0x3623642083544b2164) (k 6644341 0x74546 0xcb4364718354) (k 1400904 0x2d1807380261 0x1ba128) (k 5485703 0x1103010b 0x2ad05264a96144a80134aba038ab8036a7a034) (w 3514469 0x1b696a0146) (k 7696473 0x1b3802070b61 0x4a41442b6124)) (Q (N (k 864586 0x640146 0x4601713a1ae138) (k 5087365 0x5204034c1d021c 0x8c853659741449be0699b806702085065)) (N (w 2990932 0x380146) (k 7163989 0xc011e0b 0xdba165db8065dae055)) (N (w 1937764 0x3e016e) (k 6094953 0x520146 0xbb8054)) (W 4035156 0x1d0b4e)) (T (k 237876 0x1e3616010b 0x6a02d) (k 4407415 0x17111b1d0b49 0x13c3548701545d0054) (k 2335061 0x17070146 0x136154) (w 6529348 0x5c02010d) (k 1286484 0x2d1e3616010b 0x56348) (k 5369929 0x2603010b 0x2ad85587ab64872aa05385aa82852a505155a94145a8a08529e05055a78045) (w 3084917 0xf033b02010d) (k 7569511 0x122f48021d49 0x4405650e4465df8365bfc265e74165bf6065)) (Q (N (k 750229 0x1635196201033f 0x17a154178144) (k 4956247 0x6a481d0b4e 0x5c81f03a978038)) (N (k 2850921 0x1d0b4e 0x578244) (k 7053413 0x33e38150146 0xd78264)) (N (w 1798484 0x738010b) (k 5981012 0xf121d0d46 0x818546520c455b74365b70265b52255b6c165b481550ba05065)) (K 3702903 0x2b2c2a020132 0x778354)) (T (w 488277 0x3161d0b39) (k 4621205 0xf23221d0203211c 0x8f81548f41448e812c) (w 2592840 0x53e0146) (k 6783077 0x4050f024601 0x23205155cf805923185055) (v 1548349 44) (k 5648457 0x306042f024601 0xafa059af80551c6016) (k 3409031 0x403010b 0x6ae4646d62441161546f8056080054) (k 7794759 0x335061502013a 0xc4857737b85475de04552058537580a35527c0527551a2553b905175ee215527a05075500055)) (Q (N (k 745611 0x231707034321 0x1fc2541fa2441f82341a6124) (k 5189751 0x121b1a090146 0x9924649c23745923549f21749ea1541220507409005054)) (N (k 3088501 0x413e380146 0x2a12706a5f8068) (k 7270503 0x481b121d0d46 0x9925753dc565dfa375df8365798354ba2254df0175de21651440507527b05065)) (N (k 2056279 0x121b1a070146 0x3fa3642063543f82641242543f21643f0064) (w 6266950 0x3e0146)) (K 4169782 0x1b03696a4c090146 0x7c03646b62647f8164))) (S (T (k 16442 0x3e381d65 0x3601713a00c138) (k 4215157 0x361d4946 0x7844646ea164) (k 1889125 0x190f07150402030b01 0x12c4553ea3553ac2573fe13440a055410027) (k 6295657 0x4a1d0b49 0xbec134be0124038af016) (k 1069893 0x3d0f07031d0b39 0x204135) (w 5267496 0x41d024e) (k 3170628 0x160f04380146 0x5681725a5ec258) (k 7364981 0x4c54551d0b4e 0x97e4647a8364bc8164e10068de8038)) (Q (N (k 541061 0x7161b03010b 0x1141541001440a61350781341120561100460c40441833f037) (w 4743269 0x31010b)) (N (k 2621813 0x41160338070146 0x1833f23a3901544c612c) (k 6837621 0xa300146 0x2208535495016412c85134)) (N (k 1593701 0x18072903010b 0x3041542f814431003d) (v 5791848 44)) (W 3694646 0x24f5d32)) (T (w 282964 0x4365) (v 4472888 81) (k 4741 0x4110503020107 0x4ba46738236523626513a2454ae1654aa0694a206746006549c049490047424045) (v 6574136 17) (k 1307749 0x1803010b 0x5c23628a144) (w 5530180 0x3e0146) (k 3424360 0x3e0165 0x690048) (k 7626853 0x3161e0b45 0x38685264)) (Q (N (w 807252 0x5380142) (k 5005382 0x5204121d024e 0x87054652048526599016511f85065)) (N (w 2908230 0x54090146) (k 7032951 0x230f1b0324220146 0xb59cf06ad92068b59cf05ad90058)) (N (k 1855558 0x121b2f070146 0x3802640e6254392164390154) (k 6050421 0x59040a1d4e46 0xb904642a98515c04485064)) (W 3948633 0x1d0b4e)) (T (k 8325 0x161e360314020b01 0x8246508036507c26507416506406b06206905e06700806505002a) (w 4346436 0x2d161e1d0b49) (k 2252854 0x363815070146 0x3f0364358264450164) (k 6443092 0x40146 0x2ee053541bd05254) (k 1171518 0x12013f 0x252034250024152014) (k 5374103 0x231707271803013f 0x5b2cf06aa520685b2cf05aa50058) (w 3297381 0x1d0b4e) (k 7471177 0x40602013a 0x1fa8546526f8536537b05265e50065)) (Q (N (v 667704 26) (k 4875108 0x1d1c46 0x4d85024)) (N (k 2736198 0x30f4a072f021b01 0x45c5651664655303654b03544f8265474254552165550154) (w 6971732 0x1f1b1d024e)) (N (k 1724502 0x2907360146 0x32c244) (k 5919844 0xb45 0x5f0234)) (K 3809876 0x91d024e 0x75036574a26510e8516503505065)) (T (k 417862 0x3e150146 0xd22540d0154) (k 55 0xa05060403090201 0xa085879e648720f854579d0285117852559b424594818594408993a0879060858fc0598d005705b05055564045) (k 2486677 0x1a120307010b 0x34a3544222640202443e81544e41344e00664320644dc0584da0484d004607c044) (k 6685541 0x1807154546 0xcca364b3e354ada344cd0164) (k 1466469 0x161e36410b45 0x2d23542d0344) (k 5656920 0x271b013f 0x1ae238) (w 3563604 0x146) (w 7749707 0x3b021c49)) (Q (N (k 860251 0x3e384a03010b 0x1d02645d82714a051a712600e124051a7026) (k 5128278 0x68551b673004090146 0x9c6354)) (N (k 2950279 0x1103010b 0x5c82440261345d20385d0036008034) (k 7234149 0x2b4f020132 0xdd0154)) (N (k 1990726 0x351e0702013a 0x22a46532a3653d42653d21653d0065) (k 6156393 0xf370b 0xdb0525408585244bd0054)) (W 4084324 0x6b1b54090146)) (T (k 82325 0x411e3603013f 0x301341833f04a012038) (k 4280677 0x5554050146 0x6a0058) (w 2187844 0x71d4946) (w 6381636 0x444b370b) (k 1119317 0x3e3d0f07031d0b39 0x20e35422c134) (w 5328948 0x31d021b1c) (k 3236213 0x300146 0x630068) (k 7431255 0x61b0f1d0b39 0xb9c464d3c25c1f6052443450523519b85234406164ce81552fc15426c0514435705135120064e3005cca80550740541630504434085035)) (Q (N (k 9045 0x7031615010b 0x12c4851063850bc2890b0287082285132185130085) (k 4765045 0x31674a1d0b4e 0xa501726a9202684a92f12d92c12c)) (N (k 2707528 0x630146 0x4d8028) (w 6906436 0x192d0146)) (N (k 1655092 0xf074a1d0b39 0x32c146) (k 5845081 0x1b0146 0x33a1441e4124)) (K 3760484 0x2d07050146 0x69002c)) (T (k 271477 0x411e361603013f 0x1833f25a0902580ac1540a614409c12c) (k 4538741 0x555405220146 0x82e4641cb853647fc164529470667f8064698058) (k 2388325 0x1b051104020701 0x1403554a025949a25742a2554b81553661442101344b60574b0046) (k 6643829 0x33e38154546 0xcb02647162545e8234) (k 1400888 0x2d184321 0x1a8128) (k 5587047 0x59300146 0xab03642a985254) (k 3498871 0x3010b 0xca1546b005607e054) (k 7589991 0x31b380406150237 0x876567e6a3654a2355ea2165e94155eb806922285065eb6059eb0057c02055)) (Q (N (w 872776 0x1d46) (w 5067092 0x1b1d0b1c)) (N (w 2969704 0x481d46) (w 7168085 0x441e010b)) (N (k 1888359 0x1b2f0704020f4601 0x3c256511a4653be3653b82653a01653b206939e0653b0058) (k 6094949 0x4c31010b 0xda0515408485144bb005601e05054)) (K 4019044 0x554d0b4e 0x7b0158)) (T (k 205396 0x161d0b41 0x70148) (w 4415812 0x4a370b) (w 2318424 0x15070261) (w 6504567 0x5c26020132) (k 1229429 0x3411e3616010b 0x27215427014406603c) (w 5464197 0x10b) (k 3318885 0x121e1d0b1c 0x6683540f68513465e12503085034) (w 7561301 0x2d370b)) (Q (N (k 745543 0x163d0315013f 0x18459518249517c395176295174195170095) (k 4940132 0x231d1c46 0x3f85044)) (N (w 2830441 0x1d0b4e) (w 7037016 0x230f6146)) (N (k 1745237 0x121b07010b 0x35c256376154100144374056368054370046078044) (k 5980533 0x310a1d4e46 0xb704641ae053640d685164)) (K 3855733 0x231b1d4e46 0x76c15410f0514474a13410e8512476805403385044)) (T (k 463156 0x30429161e0201 0xf635504825903c2570222550ec1590e81570c21550f40590f20570f0055) (k 4620949 0x565423221d03021c 0x8f41448f0056) (v 2564408 52) (k 6774889 0x616180146 0xb5c264) (k 1532741 0x180729010b 0x29e14d2e6135) (k 5726516 0x3e380146 0x5d82725a) (k 3616855 0x29360146 0x6d23546a43446ea154) (k 7823429 0x40602013a 0x37f854652090536527f0516527e85065)) (Q (N (k 745609 0x43e0702030b01 0x1f44551f20591f00551a6016) (v 5189688 81)) (N (k 3093349 0x124546 0x5f01545ec144) (k 7270487 0x52044c1d024e 0xbb45752c805475205053757903541478527598e254df017514405075)) (N (k 2056262 0x4b0f11381b07020132 0x1284553f42553f21553f0055) (v 6242376 23)) (K 4153447 0x55224d0b4e 0x7ae3646e42647f0058))) (S (T (w 49492 0x3d151603010b) (k 4251749 0x140146 0x7963546f4154) (w 2155076 0x71d3946) (k 6287422 0x30b37 0xc22034c2002428885014) (k 1098068 0x33e38010b 0x1a9a7137) (v 5259320 83) (w 3203173 0x146) (k 7385209 0x4a0b61 0x986464bc4364e20144de8124)) (Q (N (k 573545 0x71d021e39 0xf4244) (k 4763720 0x590f300261 0x92046506e85128)) (N (k 2675573 0x3536071d0b49 0x37416421c1544e214432a064) (w 6873191 0x270b45)) (N (w 1626199 0x1e2f0146) (k 5648725 0xf1b0d32010b 0xca054653283552bd05267af42572c885165b221551a8851446a2134b1412d2c805067b20057)) (K 3711845 0x144565 0x71c144)) (T (v 319816 67) (k 2823559 0x41b0d03010b 0x7f457559837514636587c2658282547bc2446542341048517585e1651f7051546b21445b21348c40798c00770c5050758b80698b60678400658b005619e850548a80466820448a60388a00365a2034) (w 2416741 0x4b370b) (k 6610999 0x2d18070504020f01 0x23005577cec475cea455b3637571235528c05275ce4255cd8175cd4155cc0079cba07728305075cac059caa057ca0055) (w 1368404 0xb45) (w 5562964 0x360146) (k 3453796 0x5306f0146 0xb381715a6a0158) (v 7659609 74)) (Q (N (w 840036 0x3d120d21) (v 5038128 26)) (N (k 2932806 0x5422090146 0x59636458e354) (k 7131493 0x231b0f150146 0x3c0164ce0144271851340f2064)) (N (w 1892469 0x3e0146) (v 6086732 23)) (W 3928167 0x134f020132)) (T (k 159847 0x414a383e010b 0x5682714a00a1285682704a060048) (k 4321941 0x1b1503010b 0x1323440182448381647d615466c144852134866066862056860046) (k 4693 0x19030402150107 0x48448740e38531228512e24547218547008946c087460085416045) (w 6467705 0x402012e) (w 1237316 0x1e3641010b) (k 5374613 0x2518170703010b 0xa64154a60046) (k 3334756 0x534c220146 0x660354) (w 7528549 0x293765)) (Q (N (w 712740 0x1d763f) (k 4903033 0x23090146 0x966464964164584154960144)) (N (w 2805844 0x271b1d0b39) (k 6956133 0x311f05040a1d024e 0xb9457514d05475d5837514a8527520c8517575215419585075)) (N (k 1744983 0x121b1a070146 0x3623642e835436026411025435a164358064) (k 5878629 0x2f18070f2d0146 0xb422681b20516416f85154b56144b4c12c19885064)) (W 3858533 0x670146)) (T (w 450614 0xf3e290146) (k 4620439 0x23222454035857 0x23ac706a8e206823ac705a8e0058) (w 2548020 0x1d0b49) (k 6734693 0x182d07290146 0xada34cce01641ff05134cdc12c) (k 1467749 0x18070b45 0x2da4642d64541c2344) (k 5682005 0x4546 0x68c154adc144) (k 3596421 0x4c525303010b 0xd2052446e004601f85044) (k 631 0x12060c03050201 0x3228567713f8556727985467c8a377c323679e63574fe347f0427537785265dde235ed41752020516539c05155e70145808135f00079efe077ec80753bb050693b805067178850653be050593bd8505739005055ef8049ef6047e40045eec039ee00375e2035)) (Q (N (k 971096 0x25170146 0x1ae238) (k 5169240 0x22090261 0x9d6165)) (N (w 3072324 0xc032002321c) (k 6611525 0xf1203041e020108 0x14a0556727f85467c70375ba036598c3553cc345ddc279dd2277c60275dc2269d9a267b1e265d5e257cea247e0817520a05165e06155e0414577e134e02077dfc069df606719505065df2059dee057de4055de0047)) (N (w 2024292 0x12071d4649) (k 6217798 0x413e4a1d0b49 0x6881f04abe0048)) (K 3703911 0xf031d0b39 0x7a04647d624412c154732135024054720035)) (T (k 83093 0x163d0f2f03013f 0x3c154036144) (k 2822999 0x315010b 0x83c5957de49567c39585e29584819512e134840095006034) (k 2138501 0x29120315020701 0x37e4652343654222654441653e4144442069440067436065) (v 6393912 17) (v 1171504 52) (k 71 0xd0c03060402010b 0xc526872ff85587c324872f685457bfe387bda3472cd052850c6052551a005245b34185680145318135b30089b26087ac6085abc06529b050592900505705b05055a760495a0045a6c039a4003716c035) (k 3084377 0x1a021d34 0x640065) (k 295 0x40306020110 0x38d85587e32387bda357e702851f805255e5818526d05155414135e4008515905055004035)) (Q (N (w 643177 0x729370b) (w 4841560 0xf09550245)) (N (w 2744405 0x450b) (k 6938678 0x111d4946 0xb84254)) (N (k 1622341 0x7010b 0x35048530038533228534a1853461440c6134340085) (k 5882453 0x7054546 0xb40144)) (V 3792940 67)) (T (k 8533 0x290316010b 0xe04850dc3850b62890aa28707c2850cc1850c61340c0085) (w 4571236 0x60146) (k 4951 0x1a0307010b 0x4ba5954124953143954f029533e2444ce1954341540be1344c0095416054006034) (w 6672488 0x183f45) (k 1400937 0x18074a03010b 0x2c01645b92f1250601240e89f016) (w 5628037 0x335c02010d) (k 3510359 0x17380146 0x6c03646583541122546b8164) (k 7725125 0x2d04020b37 0xe6e355ec2059ec005787a055)) (Q (N (w 901448 0x146) (k 5091433 0x1d0b4e 0x97a254)) (N (w 3003236 0x54030146) (w 7201125 0x1d0b4e)) (N (k 1930085 0xf072f0146 0x3c01640f21543ba1443b412c) (k 5874021 0x1f0f02220b01 0x1b585465ab436917205365b78267bd21650d9851442990513508405134bce069bcc067bae065bc20460bb05044bc0030)) (K 4055110 0x121b080146 0x1244550e9852657c62557c41657c21557c0065)) (T (k 254276 0x1e3616010b 0x7012d) (k 4448326 0x1e110146 0x854244) (k 2351174 0x161d4946 0x1823702a480028) (w 6545541 0x133b020c201c) (k 1224777 0x440403021401 0x28e46528c365286265284069282067280065050016) (w 5488777 0x33921) (v 3399740 29) (k 7594071 0x4103161e36020b45 0x5ba376855ba37585530274855ba2f3855b82f2855b9af1853609f085)) (Q (N (w 778580 0x3d2f03013f) (k 4972901 0x551d0b4e 0x978038)) (N (w 2875480 0x530146) (k 7066212 0x146 0x6092f15ad80158)) (N (k 1823109 0x12290703010b 0x376144330134380046344044) (w 6021972 0x1807010b)) (K 3703092 0x3041e020108 0x139054577a03575de265170852555882450ee23577c1697781677061657721597661576a215575214773813779e06779a05979805719a85055794049790047788045780037)) (T (w 516692 0x160146) (w 4710533 0x1d04021c) (k 4999 0x120502030b0107 0x48457538a47523c3755282753cc2444ce17543e1540e21345220795200774c007551a05642405451404851203850003604e034) (k 6807653 0x4c04091d024e 0xd02575b6a475d002751138517505285075) (k 1225317 0x7180302040b01 0x3084552a825b28c25927a2570802553001552ec1342d812d) (k 5648471 0x1e480d0146 0xc78557531e4652ba85175aea1655a41282b885075ae2065) (w 3662180 0x5554221d0b4e) (k 7794807 0x3c3b13320d021201 0x38085485e024552098538582635532485285c922553ba05185ee815532305085c8c055)) (Q (N (k 745861 0x231b1507020301 0x22045519a25b18a25917c25701825521815521014420a1341f812d200057) (k 5190261 0x121b1d0b1c 0x9c43645943449f42669ec2460fa85164089851441e805134a04066a00046)) (N (k 3133764 0x41360146 0x600158) (k 7331941 0x1d0b4e 0x79c354998154)) (N (k 2056516 0x191b0f15070201 0x12a3453aa2473fa147400045) (k 5370759 0x511040602030b01 0x1be855656f6465ab63695ce3652ef85254be8165382144a5e135236134c2c069c2a067bdc065c240462fe044c1e03ec1c03cc16039c14038c12037c02036a420351a4034c00030)) (V 4169816 26))))
abbrev t34:=cp (z57) e23
theorem s70 : d4 z25 z10 t34.word:=n4 t34 (by unfold z4; decide +kernel) (by decide +kernel)
def g93 : List (z0 -> z0):=[t34.word]
abbrev d24:=f9 g93
theorem t90 : ∀ i,d4 z25 z10 (d24 i):=by
 apply t7
 intro f hf
 simp only [g93,List.mem_cons,List.not_mem_nil,or_false] at hf
 rcases hf with rfl
 · exact s70
def w2 : Nat -> Bool:=t2 z9 z25 z10 (Nat.sub (Nat.shiftLeft 1 g75.length) 1) d24 1924 14 t33 s71 11 d65 7
def f49 : Nat -> Nat -> Bool:=t9 z9 z25 z10 (Nat.sub (Nat.shiftLeft 1 g75.length) 1) d24 1924 14 t33 s71 11 d65 7
theorem y9 (s n : Nat) (h : f49 s n = true) : ac w2 s n:=w6 h
theorem b0 : ac w2 0 80:=y9 0 80 (by decide +kernel)
theorem b1 : ac w2 80 80:=y9 80 80 (by decide +kernel)
theorem b2 : ac w2 160 80:=y9 160 80 (by decide +kernel)
theorem b3 : ac w2 240 80:=y9 240 80 (by decide +kernel)
theorem b4 : ac w2 320 80:=y9 320 80 (by decide +kernel)
theorem b5 : ac w2 400 80:=y9 400 80 (by decide +kernel)
theorem b6 : ac w2 480 80:=y9 480 80 (by decide +kernel)
theorem b7 : ac w2 560 80:=y9 560 80 (by decide +kernel)
theorem b8 : ac w2 640 80:=y9 640 80 (by decide +kernel)
theorem b9 : ac w2 720 80:=y9 720 80 (by decide +kernel)
theorem b10 : ac w2 800 80:=y9 800 80 (by decide +kernel)
theorem b11 : ac w2 880 80:=y9 880 80 (by decide +kernel)
theorem b12 : ac w2 960 80:=y9 960 80 (by decide +kernel)
theorem b13 : ac w2 1040 80:=y9 1040 80 (by decide +kernel)
theorem b14 : ac w2 1120 80:=y9 1120 80 (by decide +kernel)
theorem b15 : ac w2 1200 80:=y9 1200 80 (by decide +kernel)
theorem b16 : ac w2 1280 80:=y9 1280 80 (by decide +kernel)
theorem b17 : ac w2 1360 80:=y9 1360 80 (by decide +kernel)
theorem b18 : ac w2 1440 80:=y9 1440 80 (by decide +kernel)
theorem b19 : ac w2 1520 80:=y9 1520 80 (by decide +kernel)
theorem b20 : ac w2 1600 80:=y9 1600 80 (by decide +kernel)
theorem b21 : ac w2 1680 80:=y9 1680 80 (by decide +kernel)
theorem b22 : ac w2 1760 80:=y9 1760 80 (by decide +kernel)
theorem b23 : ac w2 1840 80:=y9 1840 80 (by decide +kernel)
theorem b24 : ac w2 1920 4:=y9 1920 4 (by decide +kernel)
theorem r63 : ac w2 0 1924:=(tm 0 960 964 (tm 0 480 480 (tm 0 240 240 (tm 0 80 160 b0 (tm 80 80 80 b1 b2)) (tm 240 80 160 b3 (tm 320 80 80 b4 b5))) (tm 480 240 240 (tm 480 80 160 b6 (tm 560 80 80 b7 b8)) (tm 720 80 160 b9 (tm 800 80 80 b10 b11)))) (tm 960 480 484 (tm 960 240 240 (tm 960 80 160 b12 (tm 1040 80 80 b13 b14)) (tm 1200 80 160 b15 (tm 1280 80 80 b16 b17))) (tm 1440 240 244 (tm 1440 80 160 b18 (tm 1520 80 80 b19 b20)) (tm 1680 160 84 (tm 1680 80 80 b21 b22) (tm 1840 80 4 b23 b24)))))
theorem r61 : s0 z25 z7 z10 15 :=
 k8 (pairs:=g75) (sym:=d24) (ncuts:=120) (c40:=t33) (dag:=s71) (p10:=11) (f99:=7) (count:=1924) (by decide +kernel) (by decide +kernel) t90 r62 e43 r63 (by decide +kernel)
def g90 : List ℕ:=[0,2,0,3,1,3,0,4,1,4,2,4,1,5,2,5,3,5,0,6,1,6,2,6,3,6,4,6,0,7,1,7,2,7,3,7,4,7,5,7,6,7]
def z73 (x : Fin 8 -> Bool) : Bool :=
 decide (∃ i < g90.length / 2,
  (List.ofFn x).getD (g90.getD (2 * i) 0) false = true ∧
  (List.ofFn x).getD (g90.getD (2 * i + 1) 0) false = true)
def witness : Circuit :=
 ⟨[⟨.or, [0,1]⟩,⟨.or, [3,4]⟩,⟨.or, [1,2]⟩,⟨.or, [10,3]⟩,⟨.or, [5,6]⟩,⟨.or, [12,7]⟩,⟨.or, [0,4]⟩,⟨.or, [2,6]⟩,⟨.or, [15,7]⟩,⟨.and, [8,9]⟩,⟨.and, [11,13]⟩,⟨.and, [14,16]⟩,⟨.and, [7,12]⟩,⟨.or, [17,18]⟩,⟨.or, [19,20]⟩,⟨.or, [21,22]⟩],23⟩
theorem witnessLegal : ∀ g ∈ witness.gates,(g.op = GateOp.and \/ g.op = GateOp.or) /\ g.inputs.length <= 2:=by
 intro g hg
 simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
 rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem witnessCorrect : ∀ x : Fin 8 -> Bool,witness.eval (List.ofFn x) = z73 x :=
 z91 (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem t88 : ∀ r : r8,z7.map (e5 r) = List.ofFn (fun i : Fin 8 => r.val.testBit i.val):=by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem f20 : ∀ r : r8,e5 r z10 = z73 (fun i : Fin 8 => r.val.testBit i.val):=by decide +kernel
theorem mainLower (gates : List Gate) (o : Nat) (w63 : ∀ g ∈ gates,(g.op = GateOp.and \/ g.op = GateOp.or \/ g.op = GateOp.not) /\ g.inputs.length <= 2) (w64 : ∀ x : Fin 8 -> Bool,Circuit.eval ⟨gates,o⟩ (List.ofFn x) = z73 x) : 15 <= gates.countP (fun g => !isNot g) :=
 d53 (vars8:=z7) (goal8:=z10)
  (by unfold r4 z4; decide +kernel) (by decide +kernel) (by decide +kernel)
  (by simpa [show z25 = z6 by decide +kernel] using r61)
  t88 f20 gates o w63 w64
end
end PEqualNP.Outside.L_meta_53100

theorem PEqualNP.Outside.L_meta_53100 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 2, 0, 3, 1, 3, 0, 4, 1, 4, 2, 4, 1, 5, 2, 5, 3, 5, 0, 6, 1, 6, 2, 6, 3, 6, 4, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7, 6, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o legal _ computes
  by_cases hnot : ∃ g ∈ gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.not
  · obtain ⟨g, hg, hgop⟩ := hnot
    have hlow := PEqualNP.Outside.L_meta_53100.mainLower gates o legal computes
    have hlt : gates.countP (fun w => !PEqualNP.Outside.L_meta_53100.isNot w) < gates.length := by
      rw [List.countP_eq_length_filter]
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨g, hg, by simp [PEqualNP.Outside.L_meta_53100.isNot, hgop]⟩
    have hlen : PEqualNP.Outside.L_meta_53100.witness.gates.length = 16 := rfl
    exact ⟨PEqualNP.Outside.L_meta_53100.witness.gates, PEqualNP.Outside.L_meta_53100.witness.output,
      PEqualNP.Outside.L_meta_53100.witnessLegal, by omega, PEqualNP.Outside.L_meta_53100.witnessCorrect⟩
  · refine ⟨gates, o, fun g hg => ⟨?_, (legal g hg).2⟩, Nat.le_refl _, computes⟩
    rcases (legal g hg).1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hnot ⟨g, hg, h⟩)
