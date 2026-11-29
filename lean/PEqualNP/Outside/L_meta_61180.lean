import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61180

def bitMaj (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

def maj {I : Type} (a b c : I → Bool) (j : I) : Bool :=
  bitMaj (a j) (b j) (c j)

def med (a b c : Fin 3) : Fin 3 :=
  max (min a b) (min (max a b) c)

lemma med_mem (a b c : Fin 3) : med a b c = a ∨ med a b c = b ∨ med a b c = c := by
  revert a b c
  decide +kernel

lemma med_diag (a : Fin 3) : med a a a = a := by
  revert a
  decide +kernel

lemma med_bit_compare (a b c : Fin 3) (x y z : Bool)
    (ha : a.val = x.toNat) (hb : b.val = y.toNat) (hc : c.val = z.toNat) :
    (med a b c).val = (bitMaj x y z).toNat := by
  revert a b c x y z
  decide +kernel

lemma bit_agree12 (q r : Bool) : bitMaj q q r = q := by
  cases q <;> cases r <;> rfl

lemma bit_agree13 (q r : Bool) : bitMaj q r q = q := by
  cases q <;> cases r <;> rfl

lemma bit_agree23 (q r : Bool) : bitMaj r q q = q := by
  cases q <;> cases r <;> rfl

lemma two_coordinates {I : Type} [Fintype I] [Nonempty I] (T : (I → Bool) → Prop)
    (closed : ∀ a b c, T a → T b → T c → T (maj a b c))
    (x : I → Bool) (pairs : ∀ i j, ∃ y, T y ∧ y i = x i ∧ y j = x j) :
    T x := by
  classical
  suffices claim : ∀ s : Finset I, ∃ y, T y ∧ ∀ i ∈ s, y i = x i by
    obtain ⟨y,hy,h⟩ := claim Finset.univ
    have eq : y = x := funext (fun i => h i (Finset.mem_univ i))
    exact eq ▸ hy
  intro s
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha⟩ := hs
    by_cases hs' : (s.erase a).Nonempty
    · obtain ⟨b,hb'⟩ := hs'
      obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hb'
      by_cases hs'' : ((s.erase a).erase b).Nonempty
      · obtain ⟨c,hc'⟩ := hs''
        obtain ⟨hcb,hca'⟩ := Finset.mem_erase.mp hc'
        obtain ⟨hca,hc⟩ := Finset.mem_erase.mp hca'
        obtain ⟨x1,h1,a1⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        obtain ⟨x2,h2,a2⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
        obtain ⟨x3,h3,a3⟩ := ih (s.erase c) (Finset.erase_ssubset hc)
        refine ⟨maj x1 x2 x3,closed _ _ _ h1 h2 h3,?_⟩
        intro i hi
        by_cases hia : i = a
        · subst i
          rw [maj,a2 a (Finset.mem_erase.mpr ⟨Ne.symm hba,ha⟩),
            a3 a (Finset.mem_erase.mpr ⟨Ne.symm hca,ha⟩),bit_agree23]
        · rw [maj,a1 i (Finset.mem_erase.mpr ⟨hia,hi⟩)]
          by_cases hib : i = b
          · subst i
            rw [a3 b (Finset.mem_erase.mpr ⟨Ne.symm hcb,hb⟩),bit_agree13]
          · rw [a2 i (Finset.mem_erase.mpr ⟨hib,hi⟩),bit_agree12]
      · obtain ⟨y,hy,hya,hyb⟩ := pairs a b
        refine ⟨y,hy,?_⟩
        intro i hi
        by_cases hia : i = a
        · exact hia ▸ hya
        · by_cases hib : i = b
          · exact hib ▸ hyb
          · exact (hs'' ⟨i, Finset.mem_erase.mpr ⟨hib,Finset.mem_erase.mpr ⟨hia,hi⟩⟩⟩).elim
    · obtain ⟨y,hy,hya,_⟩ := pairs a a
      refine ⟨y,hy,?_⟩
      intro i hi
      by_cases hia : i = a
      · exact hia ▸ hya
      · exact (hs' ⟨i, Finset.mem_erase.mpr ⟨hia,hi⟩⟩).elim
  · let a : I := Classical.choice inferInstance
    obtain ⟨y,hy,_,_⟩ := pairs a a
    exact ⟨y,hy,fun i hi => (hs ⟨i,hi⟩).elim⟩

def validStep (s : Nat) : Prop :=
  s = 1 ∨ s = 3 ∨ s = 9

def level (s : Nat) (a : Fin 3) : Int :=
  ((s * a.val : Nat) : Int)

lemma diff_unique (s t : ℕ) (hs : validStep s) (ht : validStep t) (hne : s ≠ t)
    (a b c d : Fin 3) (eq : level t b - level s a = level t d - level s c) :
    a = c ∧ b = d := by
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
  all_goals first | exact (hne rfl).elim | skip
  all_goals
    have hast := a.isLt
    have hbst := b.isLt
    have hcst := c.isLt
    have hdst := d.isLt
    simp only [level, Nat.cast_mul, Nat.cast_ofNat] at eq
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩

lemma attained (s t : ℕ) (hs : validStep s) (ht : validStep t) (a b : Fin 3) :
    ∃ j : Fin 37, level t b - level s a = (j.val : ℤ) - 18 := by
  have ha := a.isLt
  have hb := b.isLt
  have low : -18 ≤ level t b - level s a := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp only [level,Nat.cast_mul,Nat.cast_ofNat] <;> omega
  have high : level t b - level s a ≤ 18 := by
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      simp only [level,Nat.cast_mul,Nat.cast_ofNat] <;> omega
  let z := level t b - level s a + 18
  have hz : 0 ≤ z := by dsimp [z]; omega
  have zc : (z.toNat : Int) = z := Int.toNat_of_nonneg hz
  refine ⟨⟨z.toNat,by dsimp [z] at *; omega⟩,?_⟩
  change level t b - level s a = (z.toNat : Int) - 18
  rw [zc]
  dsimp [z]
  omega

def path (L : Nat) (n : Nat) : Int :=
  if n ≤ L then (n : Int) else (L : Int) + (n % 2 : Nat)

lemma path_valid (s : Nat) (hs : validStep s) (a : Fin 3) :
    ∃ H : Fin 109 → Int,
      (H 0 = 0 ∧ H 108 = 6 * level s a) ∧
      ∀ i : Fin 108, |H i.succ - H i.castSucc| = 1 := by
  let L := 6 * (s * a.val)
  have ha := a.isLt
  have hL : L ≤ 108 := by
    rcases hs with rfl | rfl | rfl <;> dsimp [L] <;> omega
  have hEven : L % 2 = 0 := by dsimp [L]; omega
  have castL : (L : Int) = 6 * level s a := by simp [L,level,Nat.cast_mul]
  refine ⟨fun j => path L j.val,⟨by simp [path],?_⟩,?_⟩
  · change path L 108 = 6 * level s a
    rw [← castL]
    by_cases hb : (108 : Nat) ≤ L
    · have he : L = 108 := by omega
      simp [path,he]
    · simp [path,hb]
  · intro i
    change |path L (i.val + 1) - path L i.val| = 1
    have unit : ∀ n : Nat, |path L (n + 1) - path L n| = 1 := by
      intro n
      by_cases h1 : n+1 ≤ L
      · have h0 : n ≤ L := by omega
        rw [path,if_pos h1,path,if_pos h0]
        rw [show ((n+1 : Nat) : Int) - (n : Int) = 1 by omega]
        decide
      · by_cases h0 : n ≤ L
        · have he : n = L := by omega
          have ho : (n+1) % 2 = 1 := by omega
          rw [path,if_neg h1,path,if_pos h0,ho,he]
          rw [show (L : Int) + (↑(1 : Nat) : Int) - (L : Int) = 1 by omega]
          decide
        · rw [path,if_neg h1,path,if_neg h0]
          by_cases hn : n%2 = 0
          · have hnext : (n+1)%2 = 1 := by omega
            rw [hn,hnext]
            rw [show ((L : Int) + (↑(1 : Nat) : Int)) - ((L : Int) + (↑(0 : Nat) : Int)) = 1 by omega]
            decide
          · have he : n%2 = 1 := by omega
            have hnext : (n+1)%2 = 0 := by omega
            rw [he,hnext]
            rw [show ((L : Int) + (↑(0 : Nat) : Int)) - ((L : Int) + (↑(1 : Nat) : Int)) = -1 by omega]
            decide
    exact unit i.val

end PEqualNP.Outside.L_meta_61180

namespace PEqualNP.Outside.L_meta_61180

abbrev Phase (k : Nat) := Fin k → Fin 3
abbrev Bits (m : Nat) := Fin m → Bool
abbrev Table (k m : Nat) := Phase k → Bits m → Prop
abbrev Clause (k m : Nat) := Phase k × Fin (m+1) × Fin (m+1) × Bool × Bool

def guard {k m : Nat} (r : Clause k m) : Phase k := r.1
def left {k m : Nat} (r : Clause k m) : Fin (m+1) := r.2.1
def right {k m : Nat} (r : Clause k m) : Fin (m+1) := r.2.2.1
def leftBit {k m : Nat} (r : Clause k m) : Bool := r.2.2.2.1
def rightBit {k m : Nat} (r : Clause k m) : Bool := r.2.2.2.2

def restrictBits {m : Nat} (x : Bits (m+1)) : Bits m := fun j => x j.castSucc

def Forbidden {k m : Nat} (T : Table k m) (r : Clause k m) : Prop :=
  ¬ ∃ y : Bits (m+1), T (guard r) (restrictBits y) ∧ y (left r) = leftBit r ∧ y (right r) = rightBit r

abbrev Bad {k m : Nat} (T : Table k m) := {r : Clause k m // Forbidden T r}

noncomputable def enumerateBad {k m : Nat} (T : Table k m) : Σ t : Nat, Fin t ≃ Bad T :=
  letI := Fintype.ofFinite (Bad T)
  ⟨_, (Fintype.equivFin _).symm⟩

noncomputable def badCount {k m : Nat} (T : Table k m) : Nat := (enumerateBad T).1

noncomputable def clause {k m : Nat} (T : Table k m) (d : Fin (badCount T)) : Clause k m :=
  ((enumerateBad T).2 d).1

lemma clause_forbidden {k m : Nat} (T : Table k m) (d : Fin (badCount T)) :
    Forbidden T (clause T d) :=
  ((enumerateBad T).2 d).2

lemma clause_complete {k m : Nat} (T : Table k m) (r : Clause k m) (h : Forbidden T r) :
    ∃ d, clause T d = r := by
  have h := (enumerateBad T).2.apply_symm_apply ⟨r,h⟩
  exact ⟨_,congrArg Subtype.val h⟩

lemma badCount_bound {k m : Nat} (T : Table k m) : badCount T ≤ 4*(m+1)^2*3^k := by
  letI := Fintype.ofFinite (Bad T)
  change Fintype.card (Bad T) ≤ _
  have le := Fintype.card_le_of_injective (Subtype.val : Bad T → Clause k m) Subtype.val_injective
  have eq : Fintype.card (Clause k m) = 4*(m+1)^2*3^k := by
    simp [Clause,Fintype.card_fun]
    ring
  exact le.trans_eq eq

abbrev Pins (k m t : Nat) := Sum (Fin k) (Sum (Fin (m+1)) (Fin t × Fin (k+1)))
def sel {k m t : Nat} (i : Fin k) : Pins k m t := Sum.inl i
def vis {k m t : Nat} (i : Fin (m+1)) : Pins k m t := Sum.inr (Sum.inl i)
def aux {k m t : Nat} (d : Fin t) (i : Fin (k+1)) : Pins k m t := Sum.inr (Sum.inr (d,i))

def pinStep {k m t : Nat} : Pins k m t → Nat
  | .inl _ => 9
  | .inr (.inl _) => 9
  | .inr (.inr (_,i)) => if i.val % 2 = 0 then 1 else 3

def pinPermit {k m t : Nat} : Pins k m t → Fin 3 → Bool
  | .inl _, _ => true
  | .inr (.inl _), a => decide (a.val < 2)
  | .inr (.inr (_,i)), a => decide (i.val < k ∨ a ≠ 1)

lemma pin_step {k m t : Nat} (p : Pins k m t) : validStep (pinStep p) := by
  rcases p with p | (p | ⟨d,i⟩)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
  · by_cases h : i.val % 2 = 0 <;> simp [pinStep,h,validStep]

lemma permit_sel {k m t : Nat} (r : Fin k) (a : Fin 3) :
    pinPermit (sel (m:=m) (t:=t) r) a = true := rfl

lemma permit_vis {k m t : Nat} (r : Fin (m+1)) (a : Fin 3) :
    pinPermit (vis (k:=k) (t:=t) r) a = true ↔ a.val < 2 := by simp [pinPermit,vis]

lemma permit_aux {k m t : Nat} (d : Fin t) (r : Fin (k+1)) (a : Fin 3) :
    pinPermit (aux (m:=m) d r) a = true ↔ r.val < k ∨ a ≠ 1 := by simp [pinPermit,aux]

abbrev Edge (k : Nat) := Sum (Fin k) (Sum (Fin k) Bool)

lemma edge_card (k : Nat) : Fintype.card (Edge k) = 2*k+2 := by
  simp [Edge]
  omega

noncomputable def edgeIndex (k t : Nat) : Fin (t*(2*k+2)) ≃ Fin t × Edge k :=
  have count : t*(2*k+2) = Fintype.card (Fin t × Edge k) := by
    rw [Fintype.card_prod,Fintype.card_fin,edge_card]
  (Equiv.cast (congrArg Fin count)).trans (Fintype.equivFin _).symm

def endpoints {k m t : Nat} (C : Fin t → Clause k m) (e : Fin t × Edge k) :
    Pins k m t × Pins k m t :=
  match e.2 with
  | .inl r => (sel r, aux e.1 r.castSucc)
  | .inr (.inl r) => (aux e.1 r.castSucc, aux e.1 r.succ)
  | .inr (.inr false) => (vis (left (C e.1)), aux e.1 0)
  | .inr (.inr true) => (vis (right (C e.1)), aux e.1 (Fin.last k))

def nearby (a b : Fin 3) : Prop := a.val ≤ b.val+1 ∧ b.val ≤ a.val+1

def leftWall (p : Bool) (a b : Fin 3) : Prop := a.val ≠ p.toNat ∨ b ≠ 0
def rightWall (p : Bool) (a b : Fin 3) : Prop := a.val ≠ p.toNat ∨ b ≠ 2

def desired {k m t : Nat} (C : Fin t → Clause k m) (e : Fin t × Edge k) (a b : Fin 3) : Prop :=
  match e.2 with
  | .inl r => a ≠ guard (C e.1) r ∨ b ≠ 1
  | .inr (.inl _) => nearby a b
  | .inr (.inr false) => leftWall (leftBit (C e.1)) a b
  | .inr (.inr true) => rightWall (rightBit (C e.1)) a b

lemma endpoint_steps {k m t : Nat} (C : Fin t → Clause k m) (e : Fin t × Edge k) :
    pinStep (endpoints C e).1 ≠ pinStep (endpoints C e).2 := by
  rcases e with ⟨d,(r | (r | b))⟩
  · by_cases h : r.val % 2 = 0 <;> simp [endpoints,pinStep,sel,aux,h]
  · have vc : r.castSucc.val = r.val := rfl
    have vs : r.succ.val = r.val+1 := rfl
    by_cases h : r.val % 2 = 0
    · have hh : (r.val+1)%2 ≠ 0 := by omega
      simp [endpoints,pinStep,aux,vc,vs,h,hh]
    · have hh : (r.val+1)%2 = 0 := by omega
      simp [endpoints,pinStep,aux,vc,vs,h,hh]
  · cases b <;> simp [endpoints,pinStep,vis,aux] <;> split <;> decide

noncomputable def src {k m t : Nat} (C : Fin t → Clause k m) (e : Fin (t*(2*k+2))) : Pins k m t :=
  (endpoints C (edgeIndex k t e)).1

noncomputable def dst {k m t : Nat} (C : Fin t → Clause k m) (e : Fin (t*(2*k+2))) : Pins k m t :=
  (endpoints C (edgeIndex k t e)).2

noncomputable def wallMenu {k m t : Nat} (C : Fin t → Clause k m)
    (e : Fin (t*(2*k+2))) (j : Fin 37) : Bool := by
  classical
  exact decide (∃ a b : Fin 3, desired C (edgeIndex k t e) a b ∧
    level (pinStep (dst C e)) b - level (pinStep (src C e)) a = (j.val : Int)-18)

def wall {P Q : Type} (s : P → Nat) (u v : Q → P) (menu : Q → Fin 37 → Bool)
    (e : Q) (a b : Fin 3) : Prop :=
  ∃ j : Fin 37, level (s (v e)) b - level (s (u e)) a = (j.val : Int)-18 ∧ menu e j = true

lemma wall_exact {k m t : Nat} (C : Fin t → Clause k m) (e : Fin (t*(2*k+2))) (a b : Fin 3) :
    wall pinStep (src C) (dst C) (wallMenu C) e a b ↔ desired C (edgeIndex k t e) a b := by
  classical
  constructor
  · rintro ⟨j,he,hm⟩
    obtain ⟨c,d,hd,eq⟩ := of_decide_eq_true hm
    have hn : pinStep (src C e) ≠ pinStep (dst C e) := endpoint_steps C (edgeIndex k t e)
    obtain ⟨rfl,rfl⟩ := diff_unique _ _ (pin_step _) (pin_step _) hn a b c d (he.trans eq.symm)
    exact hd
  · intro h
    obtain ⟨j,hj⟩ := attained _ _ (pin_step (src C e)) (pin_step (dst C e)) a b
    exact ⟨j,hj,decide_eq_true ⟨a,b,h,hj⟩⟩

end PEqualNP.Outside.L_meta_61180

namespace PEqualNP.Outside.L_meta_61180

def fromBit (b : Bool) : Fin 3 := if b then 1 else 0

def asBit (a : Fin 3) : Bool := decide (a = 1)

lemma fromBit_val (b : Bool) : (fromBit b).val = b.toNat := by
  cases b <;> rfl

lemma asBit_val (a : Fin 3) (h : a.val < 2) : a.val = (asBit a).toNat := by
  revert a
  decide +kernel

lemma from_asBit (a : Fin 3) (h : a.val < 2) : fromBit (asBit a) = a :=
  Fin.ext ((fromBit_val (asBit a)).trans (asBit_val a h).symm)

lemma toNat_eq_bit {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  revert a b
  decide +kernel

lemma fromBit_ne (a b : Bool) : (fromBit a).val ≠ b.toNat ↔ a ≠ b := by
  cases a <;> cases b <;> decide +kernel

lemma bit_lt (a : Bool) : a.toNat < 2 := by cases a <;> decide

def Satisfied {k m : Nat} (c : Clause k m) (g : Phase k) (x : Bits (m+1)) : Prop :=
  (∃ r, g r ≠ guard c r) ∨ x (left c) ≠ leftBit c ∨ x (right c) ≠ rightBit c

def LocalPath {k m : Nat} (c : Clause k m) (g : Phase k) (x : Bits (m+1))
    (a : Fin (k+1) → Fin 3) : Prop :=
  a (Fin.last k) ≠ 1 ∧
  (∀ r : Fin k, g r ≠ guard c r ∨ a r.castSucc ≠ 1) ∧
  (∀ r : Fin k, nearby (a r.castSucc) (a r.succ)) ∧
  leftWall (leftBit c) (fromBit (x (left c))) (a 0) ∧
  rightWall (rightBit c) (fromBit (x (right c))) (a (Fin.last k))

lemma last_or_earlier {k : Nat} (i : Fin (k+1)) :
    i = Fin.last k ∨ ∃ j : Fin k, i = j.castSucc := by
  by_cases hi : i.val < k
  · exact Or.inr ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · left
    apply Fin.ext
    have fit := i.isLt
    change i.val = k
    omega

lemma nearby_equal (a b : Fin 3) (ha : a ≠ 1) (hb : b ≠ 1) (h : nearby a b) : a = b := by
  unfold nearby at h
  revert a b
  decide +kernel

lemma extremes (a : Fin 3) (h : a ≠ 1) : a = 0 ∨ a = 2 := by
  revert a
  decide +kernel

lemma nearby_same (a : Fin 3) : nearby a a := by unfold nearby; omega

def detour {k : Nat} (j : Fin k) (i : Fin (k+1)) : Fin 3 :=
  if i.val < j.val then 2 else if i.val = j.val then 1 else 0

lemma detour_last {k : Nat} (j : Fin k) : detour j (Fin.last k) = 0 := by
  have hi := j.isLt
  have h1 : ¬ k < j.val := by omega
  have h2 : k ≠ j.val := by omega
  simp [detour,h1,h2]

lemma detour_first {k : Nat} (j : Fin k) : detour j 0 ≠ 0 := by
  by_cases h : j.val = 0
  · simp [detour,h]
  · have hp : 0 < j.val := by omega
    simp [detour,hp]

lemma detour_mid {k : Nat} (j : Fin k) (i : Fin (k+1)) (he : detour j i = 1) : i.val = j.val := by
  unfold detour at he
  split_ifs at he <;> first | contradiction | assumption

lemma detour_nearby {k : Nat} (j r : Fin k) :
    nearby (detour j r.castSucc) (detour j r.succ) := by
  have hvc : r.castSucc.val = r.val := rfl
  have hvs : r.succ.val = r.val+1 := rfl
  unfold detour
  rw [hvc,hvs]
  split_ifs <;> norm_num [nearby] at * <;> omega

lemma path_clause {k m : Nat} (c : Clause k m) (g : Phase k) (x : Bits (m+1)) :
    (∃ a, LocalPath c g x a) ↔ Satisfied c g x := by
  classical
  constructor
  · rintro ⟨a,last,selectors,step,leftOK,rightOK⟩
    by_cases mismatch : ∃ r, g r ≠ guard c r
    · exact Or.inl mismatch
    refine Or.inr ?_
    by_cases hl : x (left c) = leftBit c
    · right
      intro hr
      have nonmid : ∀ j, a j ≠ 1 := by
        intro j
        rcases last_or_earlier j with eq | ⟨r,eq⟩
        · simpa only [eq] using last
        · rw [eq]
          exact (selectors r).resolve_left (fun hn => mismatch ⟨r,hn⟩)
      have same : ∀ j, a j = a 0 := by
        intro j
        refine Fin.induction (motive := fun j => a j = a 0) rfl ?_ j
        intro r ih
        exact (nearby_equal _ _ (nonmid _) (nonmid _) (step r)).symm.trans ih
      have leftEnd : a 0 ≠ 0 := by
        exact leftOK.resolve_left (fun h => (fromBit_ne _ _).1 h hl)
      have rightEnd : a 0 ≠ 2 := by
        have hend := rightOK.resolve_left (fun h => (fromBit_ne _ _).1 h hr)
        simpa only [same (Fin.last k)] using hend
      exact (extremes _ (nonmid 0)).elim leftEnd rightEnd
    · exact Or.inl hl
  · rintro (⟨r,hr⟩ | hl | hr)
    · refine ⟨detour r, ?_, ?_, detour_nearby r, Or.inr (detour_first r), ?_⟩
      · rw [detour_last]
        decide
      · intro q
        by_cases h : q = r
        · exact Or.inl (h.symm ▸ hr)
        · right
          intro mid
          exact h (Fin.ext (detour_mid r q.castSucc mid))
      · right
        rw [detour_last]
        decide
    · have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      exact ⟨fun _ => 0, h01, fun _ => Or.inr h01, fun _ => nearby_same 0,
        Or.inl ((fromBit_ne _ _).2 hl), Or.inr h02⟩
    · have h21 : (2 : Fin 3) ≠ 1 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      exact ⟨fun _ => 2, h21, fun _ => Or.inr h21, fun _ => nearby_same 2,
        Or.inr h20, Or.inl ((fromBit_ne _ _).2 hr)⟩

lemma table_clauses {k m : Nat} (T : Table k m)
    (closed : ∀ g a b c, T g a → T g b → T g c → T g (maj a b c))
    (g : Phase k) (x : Bits (m+1)) :
    T g (restrictBits x) ↔ ∀ d, Satisfied (clause T d) g x := by
  classical
  constructor
  · intro hx d
    by_cases h : ∃ r, g r ≠ guard (clause T d) r
    · exact Or.inl h
    have eq : g = guard (clause T d) := by
      funext r
      by_contra no
      exact h ⟨r,no⟩
    right
    by_cases hl : x (left (clause T d)) = leftBit (clause T d)
    · right
      intro hr
      exact clause_forbidden T d ⟨x,eq ▸ hx,hl,hr⟩
    · exact Or.inl hl
  · intro h
    refine two_coordinates (fun y => T g (restrictBits y)) (fun a b c ha hb hc => closed g _ _ _ ha hb hc) x ?_
    intro i j
    by_contra no
    let r : Clause k m := (g,i,j,x i,x j)
    have bad : Forbidden T r := no
    obtain ⟨d,eq⟩ := clause_complete T r bad
    have contra := h d
    rw [eq] at contra
    rcases contra with ⟨p,hp⟩ | hi | hj
    · exact hp rfl
    · exact hi rfl
    · exact hj rfl

end PEqualNP.Outside.L_meta_61180

namespace PEqualNP.Outside.L_meta_61180

def allowed {P : Type} {k : Nat} (permit : P → Fin 3 → Bool) (select : Fin k → P)
    (g : Phase k) (i : P) (a : Fin 3) : Prop :=
  permit i a = true ∧ ∀ r, i = select r → a = g r

def relation {P E : Type} {k : Nat} (permit : P → Fin 3 → Bool) (select : Fin k → P)
    (u v : E → P) (W : E → Fin 3 → Fin 3 → Prop) (g : Phase k)
    (i j : P) (a b : Fin 3) : Prop :=
  allowed permit select g i a ∧ allowed permit select g j b ∧ (i = j → a = b) ∧
    (∀ e, u e = i → v e = j → W e a b) ∧ (∀ e, u e = j → v e = i → W e b a)

def Good {P E : Type} (step : P → Nat) (permit : P → Fin 3 → Bool)
    (u v : E → P) (W : E → Fin 3 → Fin 3 → Prop) (h : P → Fin 3) : Prop :=
  (∀ i, permit i (h i) = true) ∧ (∀ e, W e (h (u e)) (h (v e))) ∧
    ∃ H : P → Fin 109 → Int, (∀ i, H i 0 = 0 ∧ H i 108 = 6 * level (step i) (h i)) ∧
      ∀ i (l : Fin 108), |H i l.succ - H i l.castSucc| = 1

lemma good_of_walls {P E : Type} (step : P → Nat) (permit : P → Fin 3 → Bool)
    (u v : E → P) (W : E → Fin 3 → Fin 3 → Prop) (h : P → Fin 3)
    (steps : ∀ i, validStep (step i)) (hp : ∀ i, permit i (h i) = true)
    (hw : ∀ e, W e (h (u e)) (h (v e))) :
    Good step permit u v W h := by
  classical
  let H := fun i => Classical.choose (path_valid (step i) (steps i) (h i))
  refine ⟨hp,hw,H,?_,?_⟩
  · intro i
    exact (Classical.choose_spec (path_valid (step i) (steps i) (h i))).1
  · intro i
    exact (Classical.choose_spec (path_valid (step i) (steps i) (h i))).2

lemma unary_med (S : Fin 3 → Prop) (x y z : Fin 3) (hx : S x) (hy : S y) (hz : S z) :
    S (med x y z) := by
  rcases med_mem x y z with e | e | e
  · simpa only [e] using hx
  · simpa only [e] using hy
  · simpa only [e] using hz

lemma nearby_med (a b c x y z : Fin 3) (ha : nearby a x) (hb : nearby b y) (hc : nearby c z) :
    nearby (med a b c) (med x y z) := by
  unfold nearby at *
  revert a b c x y z
  decide +kernel

lemma left_med (p : Bool) (a b c x y z : Fin 3)
    (pa : a.val < 2) (pb : b.val < 2) (pc : c.val < 2)
    (ha : leftWall p a x) (hb : leftWall p b y)
    (hc : leftWall p c z) : leftWall p (med a b c) (med x y z) := by
  unfold leftWall at *
  revert p a b c x y z
  decide +kernel

lemma right_med (p : Bool) (a b c x y z : Fin 3)
    (pa : a.val < 2) (pb : b.val < 2) (pc : c.val < 2)
    (ha : rightWall p a x) (hb : rightWall p b y)
    (hc : rightWall p c z) : rightWall p (med a b c) (med x y z) := by
  unfold rightWall at *
  revert p a b c x y z
  decide +kernel

lemma desired_med {k m t : Nat} (C : Fin t → Clause k m) (g : Phase k)
    (e : Fin t × Edge k) (a b c x y z : Fin 3)
    (ha : allowed pinPermit sel g (endpoints C e).1 a)
    (hb : allowed pinPermit sel g (endpoints C e).1 b)
    (hc : allowed pinPermit sel g (endpoints C e).1 c)
    (da : desired C e a x) (db : desired C e b y) (dc : desired C e c z) :
    desired C e (med a b c) (med x y z) := by
  rcases e with ⟨d,(r | (r | which))⟩
  · have ea : a = g r := ha.2 r rfl
    have eb : b = g r := hb.2 r rfl
    have ec : c = g r := hc.2 r rfl
    subst a b c
    change (med (g r) (g r) (g r) ≠ guard (C d) r ∨ med x y z ≠ 1)
    rw [med_diag]
    by_cases matchGuard : g r = guard (C d) r
    · exact Or.inr (unary_med (fun d => d ≠ 1) x y z
        (da.resolve_left (fun h => h matchGuard))
        (db.resolve_left (fun h => h matchGuard))
        (dc.resolve_left (fun h => h matchGuard)))
    · exact Or.inl matchGuard
  · exact nearby_med a b c x y z da db dc
  · cases which
    · have pa := (permit_vis (k := k) (t := t) (left (C d)) a).1 ha.1
      have pb := (permit_vis (k := k) (t := t) (left (C d)) b).1 hb.1
      have pc := (permit_vis (k := k) (t := t) (left (C d)) c).1 hc.1
      exact left_med _ a b c x y z pa pb pc da db dc
    · have pa := (permit_vis (k := k) (t := t) (right (C d)) a).1 ha.1
      have pb := (permit_vis (k := k) (t := t) (right (C d)) b).1 hb.1
      have pc := (permit_vis (k := k) (t := t) (right (C d)) c).1 hc.1
      exact right_med _ a b c x y z pa pb pc da db dc

lemma wall_med {k m t : Nat} (C : Fin t → Clause k m) (g : Phase k)
    (e : Fin (t*(2*k+2))) (a b c x y z : Fin 3)
    (ha : allowed pinPermit sel g (src C e) a)
    (hb : allowed pinPermit sel g (src C e) b)
    (hc : allowed pinPermit sel g (src C e) c)
    (da : wall pinStep (src C) (dst C) (wallMenu C) e a x)
    (db : wall pinStep (src C) (dst C) (wallMenu C) e b y)
    (dc : wall pinStep (src C) (dst C) (wallMenu C) e c z) :
    wall pinStep (src C) (dst C) (wallMenu C) e (med a b c) (med x y z) :=
  (wall_exact C e _ _).2 (desired_med C g _ a b c x y z ha hb hc
    ((wall_exact C e a x).1 da) ((wall_exact C e b y).1 db) ((wall_exact C e c z).1 dc))

lemma relation_med {k m t : Nat} (C : Fin t → Clause k m) (g : Phase k)
    (i j : Pins k m t) (a b c x y z : Fin 3)
    (ha : relation pinPermit sel (src C) (dst C) (wall pinStep (src C) (dst C) (wallMenu C)) g i j a x)
    (hb : relation pinPermit sel (src C) (dst C) (wall pinStep (src C) (dst C) (wallMenu C)) g i j b y)
    (hc : relation pinPermit sel (src C) (dst C) (wall pinStep (src C) (dst C) (wallMenu C)) g i j c z) :
    relation pinPermit sel (src C) (dst C) (wall pinStep (src C) (dst C) (wallMenu C)) g i j
      (med a b c) (med x y z) := by
  rcases ha with ⟨la,ra,ea,fa,ba⟩
  rcases hb with ⟨lb,rb,eb,fb,bb⟩
  rcases hc with ⟨lc,rc,ec,fc,bc⟩
  refine ⟨unary_med _ a b c la lb lc,unary_med _ x y z ra rb rc,?_,?_,?_⟩
  · intro eq
    rw [ea eq,eb eq,ec eq]
  · intro e ueq veq
    exact wall_med C g e a b c x y z (ueq.symm ▸ la) (ueq.symm ▸ lb) (ueq.symm ▸ lc)
      (fa e ueq veq) (fb e ueq veq) (fc e ueq veq)
  · intro e ueq veq
    exact wall_med C g e x y z a b c (ueq.symm ▸ ra) (ueq.symm ▸ rb) (ueq.symm ▸ rc)
      (ba e ueq veq) (bb e ueq veq) (bc e ueq veq)

lemma good_relation {P E : Type} {k : Nat} (step : P → Nat) (permit : P → Fin 3 → Bool)
    (select : Fin k → P) (u v : E → P) (W : E → Fin 3 → Fin 3 → Prop) (h : P → Fin 3)
    (g : Phase k) (hg : Good step permit u v W h) (fixed : ∀ r, h (select r) = g r) (i j : P) :
    relation permit select u v W g i j (h i) (h j) := by
  have allo (p : P) : allowed permit select g p (h p) := by
    refine ⟨hg.1 p,?_⟩
    rintro r rfl
    exact fixed r
  refine ⟨allo i,allo j,fun eq => congrArg h eq,?_,?_⟩
  · intro e ee ff
    simpa only [ee,ff] using hg.2.1 e
  · intro e ee ff
    simpa only [ee,ff] using hg.2.1 e

lemma table_of_models {P E : Type} {k m : Nat} (T : Table k m)
    (step : P → Nat) (permit : P → Fin 3 → Bool) (select : Fin k → P) (visible : Fin (m+1) → P)
    (u v : E → P) (W : E → Fin 3 → Fin 3 → Prop)
    (steps : ∀ i, validStep (step i))
    (closes : ∀ g i j a b c x y z, relation permit select u v W g i j a x →
      relation permit select u v W g i j b y → relation permit select u v W g i j c z →
      relation permit select u v W g i j (med a b c) (med x y z))
    (models : ∀ g (x : Bits m), T g x ↔ ∃ h, Good step permit u v W h ∧ (∀ r, h (select r) = g r) ∧
      ∀ i : Fin m, (h (visible i.castSucc)).val = (x i).toNat) :
    ∀ g x y z, T g x → T g y → T g z → T g (maj x y z) := by
  intro g x y z tx ty tz
  obtain ⟨a,ah,as,ax⟩ := (models g x).1 tx
  obtain ⟨b,bh,bs,by'⟩ := (models g y).1 ty
  obtain ⟨c,ch,cs,cz⟩ := (models g z).1 tz
  let h := fun i => med (a i) (b i) (c i)
  have hr (i j : P) : relation permit select u v W g i j (h i) (h j) :=
    closes g i j _ _ _ _ _ _
      (good_relation step permit select u v W a g ah as i j)
      (good_relation step permit select u v W b g bh bs i j)
      (good_relation step permit select u v W c g ch cs i j)
  have permits (i : P) : permit i (h i) = true := (hr i i).1.1
  have hwalls (e : E) : W e (h (u e)) (h (v e)) :=
    (hr (u e) (v e)).2.2.2.1 e rfl rfl
  apply (models g (maj x y z)).2
  refine ⟨h,good_of_walls step permit u v W h steps permits hwalls,?_,?_⟩
  · intro r
    change med (a (select r)) (b (select r)) (c (select r)) = g r
    rw [as,bs,cs,med_diag]
  · intro i
    exact med_bit_compare _ _ _ (x i) (y i) (z i) (ax i) (by' i) (cz i)

end PEqualNP.Outside.L_meta_61180

namespace PEqualNP.Outside.L_meta_61180

def labeling {k m t : Nat} (g : Phase k) (x : Bits (m+1)) (A : Fin t → Fin (k+1) → Fin 3) :
    Pins k m t → Fin 3
  | .inl r => g r
  | .inr (.inl i) => fromBit (x i)
  | .inr (.inr (d,r)) => A d r

def readOut {k m t : Nat} (h : Pins k m t → Fin 3) : Bits (m+1) :=
  fun i => asBit (h (vis i))

lemma last_value {k : Nat} (r : Fin (k+1)) (h : ¬ r.val < k) : r = Fin.last k := by
  apply Fin.ext
  have hr := r.isLt
  change r.val = k
  omega

lemma labels_good {k m t : Nat} (C : Fin t → Clause k m) (g : Phase k) (x : Bits (m+1))
    (A : Fin t → Fin (k+1) → Fin 3) (paths : ∀ d, LocalPath (C d) g x (A d)) :
    Good pinStep pinPermit (src C) (dst C) (wall pinStep (src C) (dst C) (wallMenu C)) (labeling g x A) := by
  apply good_of_walls pinStep pinPermit (src C) (dst C) _ _ pin_step
  · rintro (r | (i | ⟨d,r⟩))
    · rfl
    · apply (permit_vis (k := k) (t := t) i _).2
      change (fromBit (x i)).val < 2
      rw [fromBit_val]
      exact bit_lt _
    · apply (permit_aux (m := m) d r _).2
      by_cases h : r.val < k
      · exact Or.inl h
      · right
        have hr := last_value r h
        change A d r ≠ 1
        rw [hr]
        exact (paths d).1
  · intro e
    apply (wall_exact C e _ _).2
    simp only [src,dst]
    generalize he : edgeIndex k t e = tag
    rcases tag with ⟨d,(r | (r | w))⟩
    · exact (paths d).2.1 r
    · exact (paths d).2.2.1 r
    · cases w
      · exact (paths d).2.2.2.1
      · exact (paths d).2.2.2.2

lemma descriptor_wall {k m t : Nat} (C : Fin t → Clause k m) (h : Pins k m t → Fin 3)
    (hw : ∀ e, wall pinStep (src C) (dst C) (wallMenu C) e (h (src C e)) (h (dst C e)))
    (tag : Fin t × Edge k) :
    desired C tag (h (endpoints C tag).1) (h (endpoints C tag).2) := by
  let e := (edgeIndex k t).symm tag
  have verified := (wall_exact C e _ _).1 (hw e)
  simpa only [e,src,dst,Equiv.apply_symm_apply] using verified

lemma good_path {k m t : Nat} (C : Fin t → Clause k m) (h : Pins k m t → Fin 3)
    (g : Phase k) (hg : Good pinStep pinPermit (src C) (dst C) (wall pinStep (src C) (dst C) (wallMenu C)) h)
    (fixed : ∀ r, h (sel r) = g r) (d : Fin t) :
    LocalPath (C d) g (readOut h) (fun r => h (aux d r)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ok := (permit_aux (m := m) d (Fin.last k) _).1 (hg.1 (aux d (Fin.last k)))
    apply ok.resolve_left
    simp
  · intro r
    have ok := descriptor_wall C h hg.2.1 (d, Sum.inl r)
    simpa only [desired,endpoints,fixed] using ok
  · intro r
    exact descriptor_wall C h hg.2.1 (d, Sum.inr (Sum.inl r))
  · have fit := (permit_vis (k := k) (t := t) (left (C d)) _).1 (hg.1 (vis (left (C d))))
    change leftWall (leftBit (C d)) (fromBit (asBit (h (vis (left (C d)))))) (h (aux d 0))
    rw [from_asBit _ fit]
    exact descriptor_wall C h hg.2.1 (d, Sum.inr (Sum.inr false))
  · have fit := (permit_vis (k := k) (t := t) (right (C d)) _).1 (hg.1 (vis (right (C d))))
    change rightWall (rightBit (C d)) (fromBit (asBit (h (vis (right (C d)))))) (h (aux d (Fin.last k)))
    rw [from_asBit _ fit]
    exact descriptor_wall C h hg.2.1 (d, Sum.inr (Sum.inr true))

lemma represented {k m : Nat} (T : Table k m)
    (closed : ∀ g a b c, T g a → T g b → T g c → T g (maj a b c))
    (g : Phase k) (x : Bits m) :
    T g x ↔
      ∃ h : Pins k m (badCount T) → Fin 3,
        Good pinStep pinPermit (src (clause T)) (dst (clause T))
          (wall pinStep (src (clause T)) (dst (clause T)) (wallMenu (clause T))) h ∧
        (∀ r, h (sel r) = g r) ∧ ∀ i : Fin m, (h (vis i.castSucc)).val = (x i).toNat := by
  classical
  constructor
  · intro hx
    let y : Bits (m+1) := fun j => if fit : j.val < m then x ⟨j.val,fit⟩ else false
    have hy (i : Fin m) : y i.castSucc = x i := by
      change (if fit : i.val < m then x ⟨i.val,fit⟩ else false) = x i
      rw [dif_pos i.isLt]
    have restricted : restrictBits y = x := funext hy
    have paths (d : Fin (badCount T)) : ∃ a, LocalPath (clause T d) g y a :=
      (path_clause _ _ _).2 ((table_clauses T closed g y).1 (restricted.symm ▸ hx) d)
    choose A hA using paths
    refine ⟨labeling g y A,labels_good (clause T) g y A hA,fun _ => rfl,?_⟩
    intro i
    change (fromBit (y i.castSucc)).val = (x i).toNat
    rw [fromBit_val,hy]
  · rintro ⟨h,hg,fixed,his⟩
    have eq : restrictBits (readOut h) = x := by
      funext i
      have fit := (permit_vis (k := k) (t := badCount T) i.castSucc _).1 (hg.1 (vis i.castSucc))
      exact toNat_eq_bit ((asBit_val _ fit).symm.trans (his i))
    rw [← eq]
    apply (table_clauses T closed g (readOut h)).2
    intro d
    exact (path_clause _ _ _).1 ⟨_,good_path (clause T) h g hg fixed d⟩

end PEqualNP.Outside.L_meta_61180

open PEqualNP.Outside.L_meta_61180

theorem PEqualNP.Outside.L_meta_61180 : (letI : ∀ X : Prop, Decidable X := Classical.propDecidable
∀ k m : Nat,
  let F := Fin k → Fin 3
  let V := Fin m → Bool
  let maj := fun (x y z : V) (i : Fin m) => (x i && y i) || (x i && z i) || (y i && z i)
  ∀ T : F → V → Prop,
  (∀ g x y z, T g x → T g y → T g z → T g (maj x y z)) ↔
  ∃ t : Nat, t ≤ 4*(m+1)^2*3^k ∧
  let P := Sum (Fin k) (Sum (Fin (m+1)) (Fin t × Fin (k+1)))
  let sel : Fin k → P := Sum.inl
  let vis := fun (i : Fin (m+1)) => (Sum.inr (Sum.inl i) : P)
  let q := t*(2*k+2)
  let med := fun (a b c : Fin 3) => max (min a b) (min (max a b) c)
  ∃ (step : P → Nat) (permit : P → Fin 3 → Bool)
    (u v : Fin q → P) (menu : Fin q → Fin 37 → Bool),
    (∀ i, step i = 1 ∨ step i = 3 ∨ step i = 9) ∧
    (∀ r a, permit (sel r) a = true) ∧
    (∀ i a, permit (vis i) a = true ↔ a.val < 2) ∧
    let lev := fun (i : P) (a : Fin 3) => ((step i * a.val : Nat) : Int)
    let wall := fun (e : Fin q) (a b : Fin 3) =>
      ∃ h : Fin 37, lev (v e) b - lev (u e) a = (h.val : Int)-18 ∧ menu e h = true
    let allowed := fun (g : F) (i : P) (a : Fin 3) =>
      permit i a = true ∧ ∀ r, i = sel r → a = g r
    let R := fun g i j a b => allowed g i a ∧ allowed g j b ∧ (i = j → a = b) ∧
      (∀ e, u e = i → v e = j → wall e a b) ∧ (∀ e, u e = j → v e = i → wall e b a)
    let good := fun (h : P → Fin 3) => (∀ i, permit i (h i) = true) ∧
      (∀ e, wall e (h (u e)) (h (v e))) ∧
      ∃ H : P → Fin 109 → Int, (∀ i, H i 0 = 0 ∧ H i 108 = 6*lev i (h i)) ∧
        ∀ i (t : Fin 108), |H i t.succ - H i t.castSucc| = 1
    (∀ g i j a b c x y z, R g i j a x → R g i j b y → R g i j c z →
      R g i j (med a b c) (med x y z)) ∧
    (∀ (g : F) (x : V), T g x ↔
      ∃ h, good h ∧ (∀ r, h (sel r) = g r) ∧
        ∀ i : Fin m, (h (vis i.castSucc)).val = (x i).toNat)) := by
  classical
  dsimp only
  intro k m T
  constructor
  · intro closed
    refine ⟨badCount T,badCount_bound T,pinStep,pinPermit,src (clause T),dst (clause T),
      wallMenu (clause T),?_,?_,?_,?_,?_⟩
    · exact pin_step
    · exact permit_sel
    · exact permit_vis
    · exact relation_med (clause T)
    · exact represented T closed
  · rintro ⟨t,_,step,permit,u,v,menu,steps,_,_,closes,models⟩
    exact table_of_models T step permit sel vis u v (wall step u v menu) steps closes models
