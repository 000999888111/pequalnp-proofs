import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100079__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xff00ff00cc000000cc00000000000000ff00ff00cc000000cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0ff00fcf00000cc00000000000000fff0ff00fcf00000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff0ffa0fcf00000cc00000000000000fff0ffa0fcf00000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(26, 58), (26, 90), (40, 104), (42, 58), (42, 106), (50, 58), (56, 58), (56, 120), (72, 104), (74, 90), (74, 106), (82, 90), (88, 90), (88, 120), (96, 104), (98, 106), (112, 120), (114, 122)]
def r1sG : List Nat := [26, 26, 40, 42, 42, 50, 56, 56, 72, 74, 74, 82, 88, 88, 96, 98, 112, 114]
def r2sG : List Nat := [58, 90, 104, 58, 106, 58, 58, 120, 104, 90, 106, 90, 90, 120, 104, 106, 120, 122]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [81544691202664]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x5820cea5
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028280004040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000140014001400140014001400140014020200000202000002020000020200005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xce38e8e3bf03f037df8208fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcebae9e7bf97f7ffff869afff96
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (50, 58), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 84), (70, 86), (72, 104), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (82, 90), (88, 90), (88, 92), (88, 120), (96, 104), (98, 106), (100, 108), (100, 116), (102, 110), (102, 118), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 22, 26, 26, 28, 30, 30, 40, 42, 42, 44, 46, 46, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 72, 74, 74, 76, 76, 78, 78, 80, 82, 82, 88, 88, 88, 96, 98, 100, 100, 102, 102, 112, 112, 114, 114]
def r2sG : List Nat := [84, 86, 58, 90, 92, 62, 94, 104, 58, 106, 108, 62, 110, 58, 116, 62, 118, 58, 120, 62, 124, 84, 86, 104, 90, 106, 92, 108, 94, 110, 84, 86, 90, 90, 92, 120, 104, 106, 108, 116, 110, 118, 116, 120, 118, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [85959984691816, 66101029005370, 112382889846868, 96886882718810, 125681051128922, 112348664321128, 50707699356730, 85891531565146, 81544756483176, 125474084377690, 86020380584020]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 3 => 2
  | 4 => 6
  | 5 => 39
  | 6 => 131
  | 7 => 42
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9efa3b2005e704ae
  | 4, 0 => 0xf6325815e085009bb2c4bd0e994786754f958b61325abce7
  | 5, 0 => 0xfd2c3f9dec0e61e1e8ea72c7e199d510d804597fd0d05402cebed6aac7c5fa2ac6909a67c675e249b1621cb2ae029481ace438e9a5215daea310107597af372993a5a4838992d9dc853305c5806a5bf57cfdd71b7bbadaf176e0eaaf6de2c6d3608db33b5fa3d0d959587bb949b0a42c48a1f8303fe0dec83d5ccbfa3bc075c83818a8163225c23f218581211e6d657f18be7e1d17608e601311f551
  | 6, 0 => 0x72d8795172c6fc95721a0e6b70b5af5c6fb17db66d492a826a12ba9469a9113f672c3e166554d610641f764d638ee1825e2e1a3a5de930955a52e0c759c88df7572f81a65672e950556cd20e5204903b4c3355634900c2cb47d0e34d447971ea427ffe9d4074a3713c94abfa38ed4b97365b9890321fc6b131349e7b3134806930b00ba02f2285752ded25b22cc3c1982c0bc92f28dd5a3c2863fb7d24ddc689235af808233de51b227115a62208855820e16c1020b6c2f51fd30ae51e7f40b41c041e2e19c44d031756431316aba0df150713f511d0d4880bd32a630b71c0cb0b71a2b90b6f3cfd07abe1c70794ed70065f8dad045555b7017a20cc0114de3f
  | 6, 1 => 0xf8bc6304f77c9c79f6e4d8ccf1baf8f2f14685faf0caa90fef1d8f74ed920626e6d7f8b1e68bc02ce6641d04e630d416e42f692ee28b4b38e1c87bdce13aaa4ce0379701dc59b548da2dd32dd935c62ed7dcbb9cd53f521ed3864eabd37497c9d2f2f7e6cdd96a53ccbbaca8c5837416c0e5ddb8bd6a906fb9965a73b8114d91b6dbedceb69011aeb6213bcdb4ef6a46b07a5041affe837bae5a0ed7adb1ba19abe7c392aab263cfa8715d44a7c69533a419e321a1ad7019990ca5d2950589cf941b813093a5a48390e8d0e18eac80a88a933ef7895ddf348870eb7683f0f7ea83e9febc8091dd527ebd19ab7bebb8af7af34eaa78a8109f77c76deb74da41bc
  | 6, 2 => 0xfdfd1678fb8257c8fb022fce
  | 7, 0 => 0xfb022fceef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451abe7047f6afb03a38a95904f9a6db65159f0900429eb586be9ea5623e989b57019629d1cc91edaff88ed5037683f0f7ea77c76deb743552236b3ea21163fab46e635d6ed160b05f565672e9504900c2cb47cb630845cf79b544996c48407e18383b20f4e134e3af23313480692faee1db2ebb9d352cdfff61183a16db17d70c3014e06d24112cbf77
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008800880088008800880155540001555400015554000155540002a282a282a282a28220022002200220055555555000000005555555500000000aa00aa00aa00aa00000000000000000154015400000000015401540000000002a2800002a280000220000002200000055555555555555550000000000000000
  | 0, 1 => 0xaa000000aa000000aa000000aa00000141414141414141414141414141414142aaaaa802aaaaa800000000000000000550055005500550055005500550055008888888888888888888888888888888941400001414000014140000141400002200000022000000220000002200000054500000545000005450000054500000
  | 0, 2 => 0x8888000088880000888800008888000141400001414000000000000000000002220222022202220222022202220222055500000555000005550000055500000a0a0a0a0a0a0a0a000000000000000004554455445544554455445544554455402a802aaaaaaaaa802a802aaaaaaaaa91115555111155551111555511115555
  | 0, 3 => 0xaaaa0000aaaa0000aa000000aa000001111111111001100111111111100110000002aaa80002aaa80002aaa80002aaad5505550505050505550555050505050aaaa000000000000aaaa0000000000015555555555540000000000000000000002a802a802a802a802a802a802a802a85050505050505050505050505050505
  | 0, 4 => 0xaaaaaaaa00000000aaaaaaab55415541554155400000000000000002a802a802a802a802a8000002a80000055550000555500000000000000000000aa88aa8800000000aa88aa880000000000000000000000015555555555555556a802a8022002200220022002200220054505450545054505450545054505450
  | 0, 5 => 0xaaaaaa0000000000aaaaaa000000000155555555555555555555555400000002828202028282020282820202828202055555555000000005555000000000000aaaa0000aaaa0000aaaa00000000000155555554000000000000000000000002a802a80220022002a802a802200220044444444000000004444444400000000
  | 0, 6 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0001540154015401540110011001100110022222aaaa2222aaaa2222aaaa2222aaac444444444444444444400004444000000000000aa00aa0000000000aa00aa01414141414141414155555555555555568282aaaa8282aaaa8282aaaa8282aaa91111111111111111111111111111111
  | 0, 7 => 0xaa88aa88aa88aa88aa88aa88aa88aa8814141414141414140000000000000002aaaaaaaaaaaaaaaaa802a802a802a80555500005555000044440000444400008888808088888080888880808888808155555554015401555555555401540156a802a802a802a802a802a800000000044444444444400004444444444440000
  | 0, 8 => 0xaaaaaaaa000000008888888800000000444400004444000044440000444400022222222222222222200220022002200555055505550555055505550555055508888888888888888888888880000000155555555111111115555555511111112aaaaa802aaaaa802aaaaa802aaaaa8055554444555544445555444455554444
  | 0, 9 => 0x88aa88aa88aa88aa88aa88aa88aa88ab11111001111110011111100111111002aaaaaaa800000002a802a800000000054540000545400005454000054540000aaaaaaaaaaaa0000aaaaaaaaaaaa000154015401540000015401540154000002aaaaaaaaa802a802aaaaaaaaa802a8005050000050500000505000005050000
  | 0, 10 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a151515151515151515151515151515152aaaaaaaaaaaaaaaa82828282828282855555555444444444444444444444444aaa0aaa000000000aaa0aaa00000000044004400440044004400440044004402aaaaaaaaaaaaaaaa22222222222222244444444444444440000000000000000
  | 0, 11 => 0x55555555505050505555555550505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201066080803
  | 4, 0, 0 => 0x830080404205804042848040c0828040420380408182834
  | 5, 0, 0 => 0x43839d00a18e020e0142060e0c9a9b183859a50828b9900a181073001420c101c0284185c01650c0871500a5010e16014302160c9a86043890050c3839100a1060a20014302141c02841e3858d5
  | 5, 0, 1 => 0x441810e0ea18107004d460a2e9c028604385a65089470b48a1918e0e014602145c028418284805441060a2ea1810e0e014206181402840c3908050c0870900a181201601421f1c2c1a860438f005
  | 5, 0, 2 => 0x1062d2e014302401c02821e285805583070b48aac60e16a9420c102c028652394005
  | 6, 0, 0 => 0x1030c1cd003000c3070b660180040c38b9900c01922081860b600186021cc00300081860e24018004563070b00c0020c622ce806001060e2e7403000c3010b300180040c3050700c011040c307306001030c60009b00081860e1635802f0c3070b00c0170618385aa6
  | 6, 0, 1 => 0x3010e16740300441030e166580040c2cc8026c0030c16613806001030c1c540300081860e70018004283070b00c0032c183858060018e0c042c0300441060e167580040c3058326c0020c16740136001810e161c030008dc60e169180040c385b600c002061839a806
  | 6, 0, 2 => 0x1030c14c003000c3010e160180040cfc70700c0060e16753806001030c1601f300441030c1c2d80040cf470b06c0020c1c2de006001030c1cec0300741870b32018006043859900c00206181cc006001860e609c03000819c8e160180040c3188b00c002061838b806
  | 6, 0, 3 => 0x1060a167403000c3010e2e018004823c70b00c0020618384806001918c1c2c03000818620160180040c3839900c0020c1c5c0246001030c1c780300441030c1c5d80040c30b8026c000041828b805001060e0e7403000c385994e01803a0c3070b00c002401838b806
  | 6, 0, 4 => 0x1860e2e9c0300001810e0e0140040c3074600c00206183a2806008830c04385b000c3010b004d80040c3181800c0020618383806001a2021c2c0300081860e166980040c2859900c011040c305936001810e16001b00081860e8601800618385a700c0210618394006
  | 6, 0, 5 => 0x1030c0e009b000c0878e1601804b363070b00c002061828b806001034a1c2c03000818598320180490c0870b00c0020c1cc0e806008830c1c2d3b000c305a7004d80040c3838006c00206182e4006001060b30740300081860e1699800618385c700c0020652385806
  | 6, 0, 6 => 0x1030c1d46830008186200e018006180850b00c0020c1e285806001030e9e64030008385993a0180040c3074e00c0020618398006001061f1c2c03040c0870b000dc022081860a16c0030c04383806001864d1c2c0300083260e160180040c3981900c011040c307076
  | 6, 0, 7 => 0x1060e6a740300081860ea801820c1c2cb8048e00206183a780600103251c2c0300083050b2e018004183859d00c0035318385806001860e0e9c0300081810e0e0180040c3071000c00206185cc006001030c1d480300641030c160180040c7060b00c0030c1c2c8806
  | 6, 0, 8 => 0x441030c1661800618285a700c002061c2cc806
  | 7, 0, 0 => 0x186021c2c0300441030c1c2d80040c3058026c12b861838580708186561c2c03840c3070b3a01e1040c3070b00eb820618385807001030c1c5c03040c3070b0141c20618385a800e1030c1c2cc8070819f8c1c2c03840c32a8e1601c0040c3070b00c1030c1c2c3807
  | 7, 0, 1 => 0x8186021c2c03840c3078e1601c2067a3070b00e1030c1c2c0247921030c1c2c0380081860a1601ac040c3070b00e1031b18385807090030c1c2c0380081860e0e01800618385a700c1034418385807081860e16001b846e1860e1601c2410c3070b00e1030c1c2d8007
  | 7, 0, 2 => 0x40c3859900c0020c1c2ce806961030c1c2c0380081860e60018206183a88b00e1030c1c2d3807001030c16600322081860e1601c206183859700e1030c1c2c02a7
  | 8, 0, 0 => 0x20618385806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 53
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc006db3c0fc01fe07f0f00fd806db3ff0001fff800038fe000000000001e1f800000000001b3fffffe00000
  | 0, 1 => 0x38007801f03c03c79dc73f03ffe00000000e3f9e1ffccc86cd06edb80000019c0730000000001b00000019c07f
  | 0, 2 => 0xc006000681b8000000000000c00cd066db800e001fc07f0f00f1800003fffccffe493ffffff8781fcffe7ffe5f91
  | 0, 3 => 0xf03f007801f33203301bb6c0fc0ff807e003c03c7fdff3f000007f8003fffc0000000ffc70187800fc3fc386238c
  | 0, 4 => 0x3fff8001fc3ce3fe000000038fe7801f3c0fc0000000cc80007efe00000001fffff0000cc006db03c03f79df7f
  | 0, 5 => 0xf000007ffe03fffffffff800c00c16761cfff0001fe000f03f007f8003ff0000000000000cc787fb33200001bb00
  | 0, 6 => 0xffffffff81fc00e3f801b6ccfc6ff86ffbb321b341a06e0038fe0001f03c03c7fffff0fc0ffe77fcccde4cbe4491
  | 0, 7 => 0xccbeff7efffbc3fc3800000fffffff87ff3c0fc001a06ecc06c106e1bbff1c07fff830038fe787e033218001bb6e
  | 0, 8 => 0xffc00006ec00c0e401e4011cc86cd006db03ce3fffdfffcc86cd06ec03ff1b35fffeef03ffe7ffffff2ff35ffb7f
  | 0, 9 => 0xffc7cd87edbf001b301bb6effc000787e030018019e07fffff007ffffc00e001e1ffcfff8fe7ffff3c0fc006200c
  | 0, 10 => 0xff3ff1fff1ff3e1bf79ff7fffffffe771cfff1b341bb6e0f00007f7e0000e0c9e0490ffffff86edbb321b3400000
  | 0, 11 => 0x3ff03c7ffff3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x848ccc2aedb3e8fd57fe97fdf9ffdeffdffff82a9fffa4a5fcfe505b629782a9ebfa4da1f55efa5ffffffff556db
  | 0, 1 => 0xa03c547aa5f17c4fc79dc73ffffffd55b6e97f3f9ebffccc8ecd2eedb9684d479c873800c442aa5b3687d57be97f
  | 0, 2 => 0xc80e452ea5b9684d4714053cc8ecd2eedbbe8fd57fe97f5f13f1c5514dedcccf544935a1f5585016cdfc6eb45691
  | 0, 3 => 0xfa3f55ffa5ff323330bbb6c05c0aa005a03ffcfefffff7fa20007fa493ffffff556db5a030185000e83b0386238c
  | 0, 4 => 0x1f5580016fffffff556dba5fcfe7afff3e8fd575405bede0aa7efe90000000aa924a5ecee7affb37e7ff7bff7f
  | 0, 5 => 0xffe0aa7ffe93fffffffffff5e13d1e761cfff82a9fffa4fa3f55ffa5ffff82a955680a5ecee7affb3320220bbb24
  | 0, 6 => 0xfffffffffffe97f3f9ebffccdceef2effbb323b34bbb6e001c540001617c4fc7bfd775fd3fbe77bcccdc4cb44491
  | 0, 7 => 0xedfeff7efffa83b03840288ffffffffffffe8fd57fe97fcc0ec52ee5bbff8eaffffa7a5fcfe7afff3323b34bbb6e
  | 0, 8 => 0xffe0aa7ffe90c8c44344011cc8ecd2eedbbfffffffffffcc8ecd2eedbbffbbbdfffeefffffffffffffaff77ffb7f
  | 0, 9 => 0xde8fcdafedbf323b34bbb6effe0aa7ffe93687d57be97ffffffffffffe97f3f9ebffcfffcfe7ffff280b0106210c
  | 0, 10 => 0xff3ff5fff5ff7e7ff7bff7ffffffff77befffbbbdfffeeffe0aa7ffe9085c0c940490ffffffffffff323b341124a
  | 0, 11 => 0x3ffcfefffff7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 89 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 89 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 89 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 89 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 21
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc694a9dc74da5fb6638ee18244cb320d
  | 6, 0 => 0xfba11f5be399ed5fcf097fc5cbfa0de6c9dcc0d1c44f0aa1a44baa91995690ca989b57018d5c9d228d33426f8329b9df7829dace726941796806fd8b66e4770a4d2160bd47cb63083238b51c1f376cbd14e06d24
  | 7, 0 => 0xffa47019ce6306498a8e20287d9312505f44859727880699
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80100801008010080100
  | 6, 0 => 0x8010000000000000000000000000000000000000000000000000000000000000000000
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 39 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 39 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 42 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 42 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (37, 101), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 58), (51, 59), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 84), (69, 85), (69, 101), (70, 86), (71, 87), (71, 103), (72, 104), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (82, 90), (83, 87), (83, 91), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 104), (97, 101), (97, 105), (98, 106), (99, 103), (99, 107), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118), (112, 116), (112, 120), (113, 117), (113, 121), (114, 118), (114, 122), (115, 119), (115, 123)]
def r1sG : List Nat := [20, 21, 22, 23, 26, 26, 27, 27, 28, 29, 30, 30, 31, 31, 37, 39, 40, 41, 42, 42, 43, 43, 44, 45, 46, 46, 47, 47, 50, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 69, 70, 71, 71, 72, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 82, 83, 83, 88, 88, 88, 89, 89, 89, 96, 97, 97, 98, 99, 99, 100, 100, 100, 102, 102, 102, 112, 112, 113, 113, 114, 114, 115, 115]
def r2sG : List Nat := [84, 85, 86, 87, 58, 90, 59, 91, 92, 93, 62, 94, 63, 95, 101, 103, 104, 105, 58, 106, 59, 107, 108, 109, 62, 110, 63, 111, 58, 59, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 84, 85, 101, 86, 87, 103, 104, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 90, 87, 91, 90, 92, 120, 91, 93, 121, 104, 101, 105, 106, 103, 107, 101, 108, 116, 103, 110, 118, 116, 120, 117, 121, 118, 122, 119, 123]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [87063808064104, 126784639620197, 97990706091098, 60676721103930, 85891548669268, 67204854340154, 47773848069480, 97990706096218, 51811522860602, 126577907749978, 84925183639124, 112382906689876, 112348681168232, 51811908604986, 126784857723994, 82648514574952, 51811522532410, 126578699293786, 85960001534824, 76094731074132, 87063805973605, 126646224573544, 47774639608890, 97991612065882, 86995354937434, 86020128986472, 126706759580264, 51811908408378, 126578699102298, 86996280497242, 86995354937428, 51811521816634, 84924914088552, 109054444976744, 60676721895482, 83821377043284, 59572914508858, 60709888349268]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 63
  | 6 => 648
  | 7 => 2066
  | 8 => 936
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xef99836
  | 4, 0 => 0xf88710d59820eb7f5f01397c5d401b39569f335c2fec7ef22baf2212
  | 5, 0 => 0xff89aaf9f935d8caea3c9f6adfdd9e46ddb04e59da3c1b78d9e8eb1dd89737ddc9980b20c8946d7fc071282fb7f50176b62c0adeb5f4d018b5609e5cae371ed7adebe10ca1d9cde38c857ee3892d478887cc04a886c0168f7a6a2b3e7635ec3c736ec2767062cb506f41a3e16be249bf6a59265a669d5f4e64b619e163b7b7955e395024585a6a855676e95e560ad01a52167c7a4b041fa448e24ff54644ef0742d000074117405540af0663405c396739b3c61d37597c23318276e92bdb82cf2b9913692a06a5f525224e8220d70d221b8ea56b189af56c162892ff144cde3b13089d201024aa3d0db2f7d70d5493610d313a8d077508fe075074dc
  | 6, 0 => 0x17f6bf5a17e6ffa4174c6363170caac61623239115f797c615cf6dc51553285d1511612714e6531a14a160ad14820ea5147b072312f62ab6124988431227029f11cc76e711166d0f1103f1250f6ff2450f5a3bb50f16fb550ef7a0fd0ecc7aac0ec930df0e47d33e0dcd03be0db140450d4025d70c4eb0900bb430b00b37d2940afd79a90aa78ee60a2f024c0a08416309d210e409ce30d909a901a909a55b300984466e08f7d8d908aa1fb9086cc8810863b3ff084cc21507a9187506e8a886066808b20518b6fd050ec69b047c4d10047949ec0453b61d044024150414f92903eb20ac0367a84601dccffe01c6b55201b1e6520190ece2011a79b4003fdc58
  | 6, 1 => 0x318c9118311fd28030d8569630b638fd30ad0758303904592fcb6a602fc7ee0c2e08aea22db2f07e2d1202492cf927352c6866752be8beab2bdedbce2b9cd1982ab2ebc82a6dbd5c2a2b817029f2476b296bb0d4295ee8312902c3f128fb7df028b9055a27ffac6d27ec9db9279412a9273825c0270d918627005a8626f3995326bd8f5626270b9025d8422d2546dc5224e690f424d2b3922480e47b243729162398fbd72239690821fe232b2185799e2165b4d42107619320f437b520ce38fb2053eaa41facaefc1f8dc9211da5d55e1d7e6b2f1d4585011d1310e81d07eda61bfd05dc1b09a1551af5c6261ae76c3e1a7c48b8197a182b1975e40f18fe1a48
  | 6, 2 => 0x483f3084482fdca2480c69d947e96257476d901b476c8662474a1e60469eea32469df1b045d08528453a3b24451f977544e65d7044d153d244d1162d44a580b9447fbcc1441b9c8443e80a1443bc76a7424e3b3541a476e84112901540d44b2440bc6e7b3fda365d3fafe1663f7eeaf13da66a743d2e54ad3cd6709f3cc953333cb683bb3c83480e3b6307fc3ad4b8ff3aac2c0e3a467f953952d105388128f2385bb93038540fd937fea78d37fb2b2d37b4486c37a6f09d372acfc53701c37136cfb70536aac16b36929cfc366fd6a235b390c2352b654534865fdf3393d51c32ebeb0f32ca0ff832b2b10a32a8b6293270836c326262e2324bf9a6323081b2
  | 6, 3 => 0x5e570b9c5e1666555ddcfa6a5dd6a4715d3febd55d3d6f455c6d7e335c04f1c95bdf13d55bc5d10a5b5c4ae95aef8d5f5adb45d35ac5dacf5a9fcb6e5a22d7b25989cd9f5960bc74594449a4594311d4593278155912f1fe591270ca58351cc958104311580faa3357abe35557514d17566a081f5555bc4c555348b454dfb03854c32a99547897df5476762e5426508b53d25379537ee97e523d8d24522f30925208e56050b3ce755083e005507c2b114ff625354f0795044e99625d4e2c18c34dc7882e4db47f194d9787324d5bede64ca040c04c77b3484c71f4414c34695c4b06844d4a722e714a2b2ba14a219f00490631db48e7f28048dcd567485d97cd
  | 6, 4 => 0x74f86a3574979d61749457da7494156a741d8a6b741cb3e7741a191f72feaf1872d47e9a72a44a3f7253c563724ec12771e08d077106f45370c9151a70b86e0070ab459c706566887020f34c7009635a6fe5bf1f6f3533fc6f1c74b16f1626326edc7f0c6e0285ca6d717e6f6d6e146b6c8ff7f26c15f5f26bf1a79e6beb75f36b7687476afd4fab6add63436abd9c4c6aa0d4ae69efa3fe6959434868e03a3d6807925567d056d06786c2d56771090c6726051766b242ad66482d8964fa8ce463f4c9f3638b147662e3415162ba4e02628b6c5f6273d2f8623b4ee661d9fc266197a8815ffc8eae5ff32fcd5f8db6415f0ccc9d5ecebcc05ec0473e5e6cf089
  | 6, 5 => 0x8edf23dc8e567f028d9e0afb8cf978fa8cdb9e198c6295148c01536a8bf0eb428bcf7a088b6da1058b29a01c8b2422d18a5d387b8975300e89589c53892d4788890e09fe88ae79e58876c714883c450287fbc5e487ede12b874803aa8674263d8565d79a853bfdba84d28b5384ca418b84a21a2683ba11b983b9503483a75826834b9a9a833ed3bd82cf677e819a73f7817078e48086f014805a86237ff3c7527f83abaa7f7bdb637f54d1e87ea6a0ab7d5807007cbf41307bc612d07b9cbecc7b56a1de7af2edbc7a84d42f7a715c9a7a5847507a2ea6e1794a3ffc78d42ba9789afcba7690d2737687823f764bdec4757cb6ad756cf2637561cb867540c42d
  | 6, 6 => 0xad4b1556acde5b1dabcc06f5ab2cf01fa919d6b3a912a838a8c621cea88ce7c9a87ad5a0a8268405a6c33470a6873e17a626ce0ba5940d64a56ff566a5514e80a4c4b3d0a3e46ebaa3a21b15a33609c6a29d2f65a225edf4a1cf8953a1c302efa1683c42a0f7e346a0f495aa9f2052209e2d2f5a9de3d38e9ddce72b9dc782e19d588c439d4553c19c37ba849b98ebb19b4e0d169ada3b579acc53f29ac1b0b29abcd2dd994051c798fca8d497fc14d297ec4790977228ba96ddce8996dbb0a0964ad707942e0aa493b109d4938a8715935ffc41931da21a92a81689925612df915a94a691351b58911044a090c1a2fd906ece738f8bb3668f8a75da8f348fdc
  | 6, 7 => 0xc5ac1577c53009ffc4badccdc405e489c4009e3ec35ce37bc22470cec18e893ec1286115c11ed75ac0959fe3c067cfb8c01f2e6dbf822b65bf5f408abf446e33bf191d62bf0d7173bef38e65bd433311bd367591bd0666c3bcaf58ddbc9598ebbc882c23bbdce0babae0779cbab405a2ba80ddd3ba2f803eba1a5619ba0d560bb9d3af3eb964072fb96108cfb8f756e3b7787f9db73abc5ab6b5b419b696eb4db5dfb8d9b5d69e87b53515ddb5050964b49b77beb3fb02fbb3c7c284b3b288cfb3a8e8dab39f8bcbb386fd04b3856edfb37d4853b2412dc4b21a17efb20a6c61b1c02771b0ecda97afcc88a8af607babaf41d720ae9274d3adf4fb33ad53efd2
  | 6, 8 => 0xdb48fb73db38a892db008aabdab18f2fda45e8f9da12ad4cd9c44134d950010fd8bd7810d7ed516fd78df8cbd56e4a1ed547fb39d53655dbd4d30c8dd4581d34d43a26a9d422023ad3e669d4d3361101d3144097d30db5ead279167bd25ae25dd236c2d6d232331ad1e9e6b8d1c1b12fd12d4ba0d0f281bbd0e3481bd0597536cfffe8aacf963701cf5cfcfccf1e8063cebbd889cd67ac9fcd57534acd3da889cd22c84fcc7b0e6acbea7c49cbdd043fcbb9cd70cbb707a0cba6c32dcb98b5cdcb94e89dcb7dcd9bcb308372cb2effdacab14746caa16787ca14efe2c98b56cbc97823e9c971c97bc9439cb4c90e4ecdc8953b9ac7f4a432c6e596bac5cf0c20
  | 6, 9 => 0xf8e6fb20f8d36f49f880a269f69d2f09f5ee9596f5e8d7e1f5d78a13f4f87a3ff4c6ada1f490ecd5f3323dbff26f1576f20f6635f0f69517f066c5b9f00ea5bdeed32fd6ee71ee2cee5fae43ede87bc8ecc25f31ec261583eb56ed6cea6c60a6ea49b1acea20fdd5ea0b450ce9c3a3c5e9588eede7ac0757e74f12ace704dad0e6e12b12e69a245be62a4ff5e617f2e8e5ecfd0be55bd21be540d7fbe5229816e4fbeba0e465df80e445ac0ee3f83333e36144d8e32a9976e2f08640e2e837e5e28af75fe2336c3ce13985d8e1173b6de0530d16e01d0005e000dcf2df4548b4df026578de9e7375de986f54dd7bb09ddc324e9cdbd7c590dbcca223dba0352b
  | 6, 10 => 0xff8d8d43fe167bc1fd1ce449fd12633efc584d5efbae5de2fa5ce252fa260a14
  | 7, 0 => 0x6da9beb06cb4f9006a7373d067fba6506702c4b06477c68062261d506088b0005f64e7405edd874059b8de90593684105593a4405566afd0549c272054191a10531292b052a474c051def140508f76c04ea104704c8ed3704c274a204914bfd047e33be045ad5920453a716043937500414f92903dde23e039d8bc8037b898703688d65035e78b50342b742031d5df90313334202d6b59702c3a51a02a5da07029cf2ff02884e510285c8da024a685702225ac9020cd09101d9bbc601c0a2e701626240015be155014b17eb0145ee0800fdca7800fd4d7500e3454100bd337000b040de00a76d26009cca1d00957acb006a4c53005a07ef003959e70026efe0
  | 7, 1 => 0xda8d0900d16ba5e0d1410b50ca660d80c902a490c88061b0c7697f70c703de10c60c8a70c451f2e0c18f2de0c0c0fe80beef12f0bb963950bb16cc90ba052fb0b840eb90b802fe30b79fa100b5dff560b4e86960b47ee570b4507a70b37d2940b37ca880b1c73410aef37990aec1de60ae55fd30ac65b250ab1d04f0aa420360a91929f0a8682730a6cb8d80a3974680a35e04f0a15f3e70a129a3c09e8b8d709e815d909c6d57d09a901a9098f4acd093d95ef091f35f4090b87f8089a90f10891d3ec087bc6d5085d631f083f91a807de760e07dca6b807b3f6a507a961d3079798d6076b1da6075b52c50708e1420703f3cf06eb86ba06e6a5af06e51c2a
  | 7, 2 => 0x1588fb13157ca56d15670eae14e9bf2214de0a0414a557e0149189b6146ac20b143cdd4213f7d32513f3707213cca60e13b644a213870ab21385109f137367a5131e5e411300b68012d65d8612c994d312a87f7812794529124f981e124b489e12456c1d1243219912373fbc122f385d11fd0d5211ed677b11949130115dfbf9115b715011523d8b11333a971129b4bb11191dab1100ace410ffcc9c10feabb910fa400110c2f50510aec022109402711090d49310820ec210711859106f59aa105286ac10048b0e0fc21ad20fb5dcca0f03be340f00ef090f00e8f20ef3b7fd0ef32bf10e9ae28d0e977a600e46261f0e393a150e34febe0e150fb00e0bb6c3
  | 7, 3 => 0x1e22fe391e1e5e521df8bd821db2dd391d84e1061d79596f1d63285b1ce97c7c1cd1546f1cbc460c1c9b82401c9097a41c8d0fad1c8bd1f21c71e4881c4774511bf5e1041bb75dc71ba487b41b5a390f1b4594e01b10e6f41b072cbb1aefe2661ae187861ad6e1dd1a8af6b41a82b8fc1a4307a91a39ebfb1a1bdaef1a0c677b19fed26a19f6988819edad7f19cc3351196d72f61927999719011df918e545f218c30b6f188ddd5718639dcd1823ad111815c0da17c643f8179f56e017498e5f17219a4d171e1a7d1706d02816d5794f16ba2c2216a045db165ad6cc163d2d17162a77ff1626f008161db57d15e7beba15e1007b15c9631715c14435158ea45c
  | 7, 4 => 0x2604191425fe02b425ba81a225b64e9e259602d12534f6d3251ff9a024dc2bde24d2d63e24d1ae5b24b64aa324a7126b246cacb82457c97324115f1d23eeb04a23daaaca23d7913623d66c0123a126b023a0e5d4239e6b4b237cdf75237c2733233bb58923283cb8231151c22304fb0d22ee679722cbbd5722c9928a22bed460227764612246f047221de1df220acf9e21d7fe3c21af3d4421aef5ac218d87cb217942e72174f911211686482100b33520e6a09b20d7c66920cf6a4720b3af6f20ae55402086e9f0207ba2a32078c91f206a95232014f6c6200418631fc13bd91f5c86281f3b29621f0ebbb21efd96b61eeae19e1ec922211e89ccb61e502afe
  | 7, 5 => 0x2cc663a72cbc7aba2c9b14692c4f87552bf013192bba257a2bb31bf82ba14e5f2b895bc02b5f5dba2b57f9062b41ce8e2b30777a2b0759e62b03cfe62ae907422ae2ad042adb17f52acf5be02acd8b622abb391d2aafe87f2a974a332a81916a2a71b0ff2a6230c02a5c92ff2a23f4e029ffda8d29f8957f29f7b27f29e3487529dbb78d29d8b8d129c11cd4297e2b15293a71f929018c1128e7344628ccdb7c28c747de28c4323e28a985ec289969d02879f2b5286a1f73280700db27fd4f1127daf61927cddfab27c5edf3279ef90527805611277ca5ed274327e326df6f2a268e3f462671e17126668a4326653d7e265d7657263cde682634f4c4263428a3
  | 7, 6 => 0x33a2557d339b8194338ca3333363fb943352c396334720653315346132dee43232bdc41632b0d2f132988ce5328181fc327dfa05326cc3e332607e9c325632be32385ea932226dfb31e7888831db9e16316cfbee313a5c54311d507831088aed30fc9c9530e893b330cc821c30c76a7a30c18748308657923084f21b307563bc3065364c3037f13330166e86300cc547300855542fd329222fca71a22f9746aa2f4f3ae72f497c342f3605002f324b102f0fa6db2ee83a8a2edc79862ed0eb082ec3067e2eae8b412ea2529b2e6d20802e6b717c2e5b0b2a2e5488252e50538c2e2c747f2e0e63d32de1a7bd2db7a5782d920e5c2d8fa4172d3c4e342cd3970b
  | 7, 7 => 0x3ad32c653ac8ab9f3ab4e73a3a7ddcbe3a69aa0c3a6769953a5873ea3a12801f3a0ea2003a04e49639c4b5a939b6d15139b6142539ab11f4398eef7039866fdb3976a0a93969f3d6395d73d2395d477e395cdeed3949bba73940867939316fc639023eba390150a338b37c9b3878e26b38697423386169bc382d9bbf380bdca0380135dd37b0ce0737970a7e3783701d372e54cc372418d33714f1c436c2c61036b1bf2b363948c73633f71235a094a8357a787a355f2be7353cf9ff352a87163511e8b534fe19b334f2d6df34dbcbf634bb60df34b1ebf234b07cb8349c32e3348b41c9347ab70e346fc1b13449c6413442dad0343c79b9341521d833a88a1d
  | 7, 8 => 0x428bfec1428abde4427afdc5422c28b8421ddd714207394041dca50e41c1df4a417fc094416c2cd94128b85840f8443e40ec2fb740d865e540be48424080d437406732c9403073ea4019330d3ff50f153fa462ac3f66c3a93f20301d3f1870c53f1495483f0028873ed82e5f3ed3e4373e7a741d3e365d9a3e2400eb3df1af803dede61e3dc114fa3dbcd7213da2b6373d96ae563d8a41553d76b57e3d6d90453d45f12b3d459d153d3b064c3d2ab8d13d0b30453cd70c963cc78af23c97c1f93c766e513c763adf3c5f2e903c3222413c1464d73c018eec3bf4c93a3bbfd1513bb7bdcc3b801cbc3b41eb9b3b3596cf3b1b967c3b000f0e3af7f12a3ad32eb0
  | 7, 9 => 0x4b2032574b1ddb444aa582d64aa167104a77870c49dd75b749b5e44b49b20cd0498c6bec497461a6496e2537496638ed495a5de8494dc8ea49489e2a493db084493c1125491384b748e36a4a4891a869484b38dc48471d16483e998a47fc9c3147f4ffc147575b0e472c79c2472b46ac4729ca9d471f10cd471a17ac46ec3db946eb99b446b854d246998366468e74ce4634331746189aea46163cbf45ec0c4145eb763a45b5c21a4598f8e7458512f945553f884552fee7453e4e044537fad14523356844f1bd3d44e90a1544b670734474265b445e0ad84410d9a143f6006e43c02be143947847434e2aa4433104b14301bf1642eea78f42ba03f842b13e16
  | 7, 10 => 0x54b6764c5497707f54907275548765b65476faa35465cdfe5462dc165410e65d53fe502253e2c52953bfc4f653b74a9a53a4f46553877f18536a91e2533c50985325fc0252b97b36529265b7525990e1522f72ed521c8ef852112df6515f63465149e0dc5143c95d510e3f3a510ba27b510786b550dcb163508cb812505711a45025c54b50145d9c4fda814b4fce385c4f85a9594f2f8ef04eddeff44e53b6504e50438c4e2c18c34e1425e84e04f6154deb8f024daf738d4d9e9b624d9b1f0e4d745a754d1e74774cbe08404cafc42b4ca055284c87408b4c83a5fa4c37c6724c35c23b4c30b8a94be803844be2eb4c4bd606374b8c37a74b526d134b467cb2
  | 7, 11 => 0x5cf5910d5c7f2fd35c6f06355c2afb815c13b8715bf9ce315be9bf4c5bcfa0de5bc1c96e5b56835f5b3fd6e45b2f385c5ad2b60c5abff3265aa9b1995a9addfb5a5679105a1bbdbb5a04736659e6eac659b96e7759b0721d5986251659775ad45973576b595931ac593f69f9593190ac58b6388d585f81d55829c5eb5810bbf357e3f66c57b392b15760a7835756bf36574f0173572a3662571d59b75706c12f56fee7b256cf2e8f56b5173b56b3e7e056a325ad569aa0ae56996fef566de42456522feb56515fdf563011c755eca32755e5f96d5596417f556ef3b35564b11755440f995540c7ae5517ad0b54ff352254f1538154f0ea9854d16d1a54c5c3a1
  | 7, 12 => 0x67f50e0767dfa94067b495fe678eeb5e6770f19467626fc1673f4c28673ef015671245e866fc8cd366e9484066c3e852666906cc663dce856602d47965f834e665cb6ba36566451d64e4a61b64d481e5645d12ab640f48356401096263face0463e67dd563d7187c637b8abd630a18df62f2ad8e6279d8166236c44d622700646219dbb5620cfb8261b5560761b2090b611354e860f9d6d7606b45c5601b9ea35fe289355fd6dc105fbf91bb5fbf51515f77a7ea5f57bf115f4173ee5ef15f8d5ee1c7e15ece81bf5ec9502f5ea905645ea340ce5e8fe5905e84028c5e7a70745e21f32a5ddd22a35dbf7c615d8b50955d43336e5d378f395d343a3d5d2251fb
  | 7, 13 => 0x708f8134708c04e0707fc9aa706079157041b6be703e3a6a703d20ac6fe02be06fdf303b6fbcbc376fb0790f6f7b38ca6f61bd9c6f0d31046efa4ef66eeaaa406ed9ebf36ea37a076e93a4626e7efb006e6c0d696e6463096da50fba6d884ea76d5c33046d4a59a46d25bd346cfe579d6cf638bd6cf2899a6cec92016ca2f2a26c91e0be6c8a5b1b6c7766d76c5f0b096c55282c6bfb4b7e6bb3172d6ba5a53a6b828e3b6b7f01cc6b7687476b72a6146b72371e6b34f9f16b12ba756b04a4196abfb9166ab5e7476a9942516a5d6d8d6a09992e69d17f0b69944ca769837526693ba1c868e89494689745af687ffb5a6875f8cb686eb7e9681828b067f86621
  | 7, 14 => 0x79802c0d797f781b796f7775796ca7a079332b7c7929a6147911f3f078c5d11c78a679a978865aee787729be786ac26e781d3cfb7791050e776d562d7756b3d077210dc97713c9a17708e95a76f2570576cb073e76a42ad476573ac376547652758df98c756ed0747566af2775517b82754b7675754a76b374fcac3d74bbd4ba7480cfe8746f70fc746eb0957468dbe8743ee0ce741e300773f21ba573c50db8736e5d0673631c9173405c567321822a7319d35c73199b927318b35072e6cfca72bce2ca72b2e13a72b15712727fd65072562a0c721be5d9721a85c371f18ee771b9222871b5487e71afdf0e718fe5f4716ac3be715367b1710571fe709b34bc
  | 7, 15 => 0x815f1644815e45788159c9f08142ead8813e4678813bbc6e812ad0cf80c9e8bc80b062338096d1e3809451948090e31c806297bd804fcc118031dae5802b49f27ffa9d427fecd0fb7f9565377f34ac6f7f16c98d7ee2ae6c7ebd748f7eb5b3787e8f65687e8830077e5bbcb07e1cc0b37e0913087e01dd267dd0fff87d7fd5b67d7f39fa7d65569f7d475ee27d2cd0197d2177ed7cfc958b7cf9946c7cea88a37c9beb867c5a822b7c4a36d27c35fc257bff4cd57be6b32d7bc612d07bbd82d77b7562417b71c0b17b6057077b4e07a07b35e3317b205a2c7a94adbc7a36b69c7a33cbf27a292f177a18cae879f6d08479f31e1879c0691e79a807f8798b8680
  | 7, 16 => 0x87ef607b87e2d2c087bd0df287b53e8387aacd86879154e7877ae3988775b44a876543ae875bae16874acd008742d58c872c744a86e9adc286d2dcde86cc72ee86c4cffe8698f625869169978687d54986543c5d8647bd1d8645f25585cf1f05857a9b80856331c08550838c854dafc3852758b684e66f2484bd741484a63bd984a2a9738496dc3b848f9194847892e484518e92841b1ca483e9d2f583e42eb083b3d10983ae5f9e8395fa128391d15a83631c42833473b682ee477482cfe15e82c4879382aa160b829bc4ac828b4d8e82688dbc8266625e82649a2082632a1a821ac346821844638215a08081d05a2781ab1ba081a8115581a40185816145a2
  | 7, 17 => 0x8f203fe48f0fd9888eef412e8ebddac68e51afca8e441ff08e3dd48c8e26ef948e26bfae8e24fbd48e0bc07a8dc931fe8dc0fb368da56d178d93fd858d581d288d391bff8d38fc838d32f1478d2a907c8d126c0d8cef61e18cd964bb8cc120bc8cafb00e8c5bedf68c20ee4c8c0fcc978bff3b448befe1b18be421fe8bd8affb8bbf66068ba885288b9e1faa8b4cafeb8b41456d8b2393b98adaba358ad410d78a55d2268a5080b98a344baf8a2f526189fc154189d827e989b5f81089b4ce2489a4f14a898c180c8959ec9e895177728949df098943d5b088f0527d88de689b88dc4f8288d3e42b88b0944588856b3a8882b6378850a225884a06e7880cee86
  | 7, 18 => 0x966c1a70966ae86f96673857965f42d89659883f95d7360a95a3c70c95738f3a955aa24e9555fc96955524c4954d9552950e478c94dd5ea594d7cd7594c5185d94bff6309464037593ff3e4593e5cbe993da54a1939290c4937bc7e4933652cc9303171f92f47ab592cbdb9a927f31be926ace639267466c92655ae99248a434924010ff922e796f9221ab10920fd1ec91d10b0191cd47c691a1805b91945fd99162ab099146956391415855913fc5b2913362cd9113a2ba9110fd6590fc68cc90fb7e4b90faa97290f0952e90dcb83e9066cae390660a74901edd42901e67d3901c17b59004c8ca8ff611ae8f9cdb348f7116658f5a87fa8f4c2bd98f473661
  | 7, 19 => 0x9fc1b3f69f9b53939f73db939f7086619f473ef19f3825b49f22ad409f0120089ee33ce79eddb0b79edd66de9e7462ac9e4b06549e36d2649e1e2fe69e1a3caa9e0b91d79dede79d9dec55739dbfc3e49dbd96649d56dcac9d2c109c9d1299bd9cf785229cbc98229cb6c4159ca0039b9c8253ef9befbcf09bd8a1b89b680f909b58c9a59b14c1819b0e5f319ae143e99ab3a5e79a9081629a8db0ae9a79d5be9a6649e79a61f4169a5d01ff9a552cae9a3e723999a96ef6999572f69982f66d9964da9a994f053598f6efde98f6b6c898ede31198dcbe0e98cd05709886f9ef9852573a98318004981f8bc4980bffed97ec0a0897dbfc7c96ec295d96cc2a19
  | 7, 20 => 0xa7beda6da7a34756a76d6ab2a7501816a7474a8ea6b712faa6a1a139a699e0a7a66dbff2a6608e51a638dc61a616e4bfa610798ba60b2c13a5fdff43a5df2d46a5d9f735a5d2feb3a59c86faa597a390a57dbc0da571eccba5475634a52e01a8a50c81cfa500c3e0a4ddcd2ca4d55030a46a0129a46037bda4536275a44f2b4aa447573fa401d783a40160d4a3ea7592a3c54633a39daa41a391dc37a378b4b9a359989fa323c780a2feb719a2c6791ca2b19b44a2754b28a257ab6aa23c6f93a235a56da1d567b1a1d49452a1bba7cca1af4b50a17cfcbda16d477ca147638ea1237ddaa1147e11a0e190a5a0dff563a0c97d86a0c6f477a07a6f98a020cf0b
  | 7, 21 => 0xb044a1abb01f7f16b0040d53afbdde2cafa095e0af750a15af52cb6aaf489187af153b88aeb1f0d4ae42d19aae322b3fadf88a58ade460c9adbefb81ada54cd5ad9bf522ad5da6dcad3a037dad17eb54acef2883acc4bd5cacbd1471ac9d4b7eac8c4250ac65e7a8ac5bd2c7ac2d1129ac1afb15ac137f86abf6a317aba17a17ab8d39dcab739c09ab5f7f49ab53afa1ab392a54ab2b35feab1e6490aa8ab377aa85986baa7b3ef3aa5056b2aa34e810aa1d5a1ca9de45e6a9cf8fa6a9c19100a9be5ca7a999d69aa975b853a9430d46a92d2baba92d13a9a92cf8e1a8d2b317a8c8c70fa8564541a84fa4dfa84c7657a830697da82e5aaba82dbc4aa7f529a7
  | 7, 22 => 0xb846c6edb8364a28b8328c42b7f81430b7c8b347b7b5fe2fb7a1f54db78e6097b78a7264b754e947b710088cb7071ed1b6fcd834b6d0dfbbb6c626e1b6bd53e4b6595b28b629fb5cb6223002b60de1c1b5d52153b5cf45d4b5c72fceb5a4d64fb58526fbb55bb435b5582c3eb54488cab5422f97b530286ab51290e2b50de9bfb50cda0bb50a61c8b48a66c7b4098ec8b3ea3733b3e0c6e7b3c72958b37d6ce8b374fb76b363f10bb2e6f780b2d5cd26b2cda23cb2b0923cb2ab3aa7b256d965b2115aa0b1ea7882b1e2c690b1d378c2b1c5f320b1b2d846b1935d20b14dfac3b12eba5eb123c7cdb11c225ab112c5bab0e1f19db0c7f7c4b0b93c27b070b436
  | 7, 23 => 0xc1a7f180c18f8f05c17e92afc1609695c15d3254c11c134cc0c99b53c0b3447cc05b6139c047c27ec03e47a5c00bd42ebff9f808bff9e813bfd91259bfb90573bfb78c9abf83f7c1bf7ad17dbf5f408abf16cc31bf127549bf08a825beedb58fbe958af2be901873be7605d9be3316a8bdd1ba64bdce535ebda3342ebd816734bd7c0a4ebd339cbebd166e26bcf52ed7bcb499b3bc6486b8bc53f60abc2d3522bbfa41b6bbe2090bbbccee3cbbc864ccbbc3745abba7e2a8bb83fe2cbb424277bb3418a8bb1884c3bae4bf4cbace1b3bbaa2c51eba2c554eba1a5619ba0ae387b9d0372db9775bf1b94cd0e8b9388b3db9375b9fb90b3b70b8f1c043b84bc6d0
  | 7, 24 => 0xc90d41efc8c84686c8a2afbdc86f33eac8605c18c84a9a33c7fd67a1c7e6de3bc7d6f5bac7b1a5d8c7adb006c76058dbc7508212c7383d11c72cc71fc6ebced0c6ea729bc6e5d93ac6e1bd74c68f7498c67ed741c66b68c6c65c40bac64ed787c6354925c628f1cdc61e73d1c5b4b80ac59b4121c56630fac55a2346c5464492c537b917c5321e52c53154c8c52bd675c5186684c490a242c4843f77c47e3942c465a25dc43be9b6c42598aac3ede37cc3ec82f8c3d27677c3b5201bc3418c63c33afd29c3376a2fc3246cf4c313fc70c2f8ab36c2d18c7bc2aac395c295c503c28c3965c25696b2c24e5a2fc244f79fc22a08b0c2236c9fc2217747c1ef4465
  | 7, 25 => 0xd107ce69d0f9b3c2d0e9fa4fd0d19668d0c93758d04e8caed045cd86d02cc86ad02833bad0100f4bd001ffc4d000c238cfe00e55cfcce651cfaadc3acf47edd7cf03fb04cf007eb0cefcf6b9cec838b8ceb75b5dceb69ae2cea4dce7ce860bb7ce183ed9ce143b7dcdf7db18cde4a846cdd59e19cd846b84cd7b9949cd71b66ccd679067cd30a384cd2dcdf1ccb0237dcc8bc1fbcc6737a0cc669e25cc4a92edcc496e56cc478247cbedf5bbcbdc9702cbc5e90bcb9fec7acb91f61acb761153cb48f4f9cb37c3b0cb214f4fcb1e4658cb176c72caf15b03cad384d9ca3efc4eca155beeca0578e5c9f7080bc9e741a6c9cf63c2c992870bc9517423c945605b
  | 7, 26 => 0xd72631afd7244ef1d715d519d71006a7d6cee20ad682427ad670a0d3d66adc9dd633f60ad6193a7dd6037abbd600ba5dd5fe0f03d5bf832dd5998810d582a74bd5669d3bd5411c2fd515bb5fd4eae177d486754ad4717f40d46a1c4fd46229a9d45cea96d43ee6d4d42dbc0fd40d082cd4035e0ad400d373d3e17c61d3d7d611d3d6489fd3bf3db6d3bef083d39c51fed39c40ead393ee78d34c6c91d2f57a52d2efe387d2ccfe06d2bf91f9d2b771aad29b90dad28a48fcd275bea4d2606753d240b5b8d2239776d2053240d202a09cd1f036bad1ebd38cd1e9c3d5d1a91410d16d7dc2d15e44fed15ac8aad14fa6c8d140a754d130158dd124ce39d12462ec
  | 7, 27 => 0xde096a95ddf25f6fdde397fcdddfbb85ddbba01fdda7b50cdd7740f2dd69221ddd6512d8dd5f9754dd455094dd416c6add0b76a4dcc11cffdcae06e2dca5f28adca588b8dc9f5b07dc7f5a22dc48edbadc3103e0dc2f9540dc198727dc16dd87dbfc2142dbef145fdbbbd8b2dbb49797dba99926db7d4b5cdb78bcafdb57c61adb4c28afdb48fb73db42a050db17a115dae8fa02daa84752da9b2f8cda706628da23af82d9ec8cf9d9c529f5d9bea2ced9b69e25d98e2eb4d969bdaed939cb3bd8c02ba6d8b3a6c1d8726130d8540ed5d847f1a2d83d9c09d825779ad8034276d7f90f4ad7eff94dd7e9df34d7c464a3d7c0e84fd79fc674d75e0c44d739dc77
  | 7, 28 => 0xe58cdcf2e575d4bfe5661d35e55f3bdfe4d7559fe491634be485ba91e47c4251e453c108e440f4e9e3fe676ce3e115d3e3d9d697e3aa4360e3932ba4e37f4679e3452758e3375186e31ab5a9e2f63e9ee2dbfd61e2a5312be26e299fe2225662e2106125e1e899f6e1de88a0e1db0a1ce1a96f2de1a2321ce19c86b9e18d4dece182e072e17f25fde16e2fa4e13de105e11b01c6e0e9f8b1e0dd078ce0c069efe0a04c60e02fe6a6e02ea024e0277a65e01c9ac7dff0c459dfdf8bdfdfc13122dfc005fcdf6f9a27df565032df358e02df1f8867df0d2c60ded644f6deaba988de8b973fde717c6ede6cf44bde5a3219de50faa1de4dad80de495e59de1622ac
  | 7, 29 => 0xec84cd3dec1a5c24ebea2dceebdb1f48eba38b26eb81f638eb693e5beb477ce2eafbe6e4eae63e18eab89a10eab87239eab46117ea5ac554ea59e22cea5099ceea4dbb54e9f0726be9d6bf0ce9d38161e9d2a346e9c8c069e9c52779e99f4477e99d712be988f496e984d8d0e973ebefe96eb876e8ff6100e8f75c4ae8eb90d0e8b96856e8a85c02e8a59ddce878840de857d366e854dd24e83f33b2e82947f4e7f9ecdfe7e545a2e7d97a98e7d186bee7ce666ee7962871e7911db5e772088ce744fa7de6ebad45e69d1a69e693c195e668c321e603d098e5fdd998e5e99108e5d3c32de5d309aae5c79adee5abbc3ae5a54dede59bc692e59b297be592816b
  | 7, 30 => 0xf3c522d2f3c3f0e4f3a93316f3667e36f29d48ebf27cd53cf270447af264f621f26323a3f2536c16f2467e6df234ecb7f1ee5b8bf19ff405f180fe26f14c2303f14bf770f0e9b193f0e7b5d2f0ca90eaf0b3f493f0a6bfd4f0a4b23ff08ed00df0806e1df05a6807f0497d27f042d506f008d9a9efd50b66efceab52efc020d8efabf436ef5a62ccef2bee39ef189e53ef08c131ee9f484bee5d2287ee587d50ee232b98ee10b70dee0f2c2aedc8dd90edc161b4edbd4aadedbb4d49edb5ee6dedb54efbedb4ffc6edb1d2a7eda63b9ded9e5d65ed8889f2ed853575ed784389ed565736ecfdd758ecdf4bdaecc11b7becb0f16cec951fcaec8dda0aec8630b2
  | 7, 31 => 0xfc699d43fc5978d2fbaa49f4fb60c495fb44f4a7fb3a3182fb3400ebfaf72a31faebec65faab7d3ffaa06856fa7ade33fa6d2ca9fa0e9511f9f6ba5df9dc8960f9d9ac9df9d2d0b7f9b12052f9573119f928661ef8e4b3acf8d54773f8c94348f8b26794f88a6de2f8633169f85763bff8494708f8452433f83ca36cf7bb82e7f7ae3510f7958be8f75b0221f7481018f72cb833f71e18f8f7107282f70d37abf6b5523af6af56e8f684706df6728ad6f665e77af5fee8bbf5ef30d3f5aa601df590d538f54c801ef53ae9b1f5353541f4f61812f4d3bca8f4cee2faf4c27326f4b8e350f4b52652f494a606f48dc47df47c8197f4328f65f4216b0bf3e65ab9
  | 7, 32 => 0xffe7ba53ffaaea1cff8e5b83ff3a73d5feff169ffe8323fafdffbc67fdb3b671fdacc1effd9c6aa0fd942647fd1521c2fd116057fd0886c5fcd8aa7bfcd81474fc792c06fc6ba056
  | 8, 0 => 0x168f19c115ecdf7b15c9f8f41526407d14e4c63814d8760714a557e0143b447a13e03d4013d5d67113741cbf13525e1412afea6012621fea12034bf411f56dd811a74fbc1134d98b1133706110fb98ac10cf47f71063e3d8100673930ff72b020f8b0a810f4b63b70f3fa5900ebc67fb0e6e27760dadfa5a0c5d09e50c3965cf0c0d30c80bfe0a830b907baf0b0c56a20b0609310a944c7d0a7c280e0a1fa6d609de22d109362f25090539cd089092cb0833f08107d6e69c07a8ecb8072f7f9a0703f3cf06e1b52404d9263804782a160455b239039fa6b5034fb32f030285c302c61e3b02364b0c02211b0c021425eb0207384501203cb5011ae94c00274461
  | 8, 1 => 0x2ae1f8ba2a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28b34ca628775138286ba29d27b71d74279ef905264ef7d7263c19f42617efd52603f20d2592bbe825050bbd24b7414724adcced247c3e7f24582c8423d66c0123d4433c23c8f7f1237cdf752337f35b21b1134021973671211ed87820e76f1520d7c66920d53b2f20d44a15209f6777207f55312073dbac1f233dd11f1de2f31e7a9e281e1e5e521d6cc1251d29cf891cf51ab41ceb37d71ca7503e1c726da01bcad3701b5611741ac0a6871a69146e1a19358c19cec221198c7073194af0fa191da051190c087619056fde18be3e001884162217beeb92179e92531795e897
  | 8, 2 => 0x3c1a0eb13b860e3b3b833cf43b6409d33accaced3ac0c3fa3ab903833a4ff25939fd135939a40a0839a231d33969f3d6394fb8b4392c4c5d3918c5e238bf936638b598033878e26b379bce5137933a55378e462f3758d8c13740a3f836703f893670394336652eb036650291360b263135d682b234f2412834ee810e3415ef493380ffa732d3b47832b0d2f1327bf053326090e23242a89b322fe9df3209bee4316461b03157935130f8a76830ef0df9304d10ac2efd20052ecb0af82e8161812e5ad0f42e33970b2e1d54c32de250752dc2dfc42d8fa4172d8ab2772d85324f2d3767d92c6d94d32c54b4db2c15bd4a2c07c3d52b6edaf12b61d0852b1fd485
  | 8, 3 => 0x4d625a1e4d1f0d0a4c976bcf4bb054c54b7de2204b79a6c14b68370a4b1a6c944a3e1242493fdda948f2133348c49ed048812873485d335648262bfc479eb2bf4750e8494747e7a84732c7a147311ff74729fcca4719203d46a7880d46a00c7e467d24f3462e36a145ec0c41454ab35b451c491b44a1f91244542e9c443d19be4340ea8c431145a4422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d412e2e314129e34b41270551411db98440cb005240c24e1740bb7374404bf1994005044c3fb6052e3f6bf1183f4c73e93f3c68383f236fb03ed3e4373eb9d19d3ea9d6383e8e344a3e70b6583d4653de3cecc7523cd658e83c82caf5
  | 8, 4 => 0x5e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d85382e5d5a6afc5d2251fb5d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c84385a5c09abb45be9bf4c5bc117205bbbe13e5b75e7395b104e755b0a368f5b03cc9f5abc8ed05ab1743c5aa50f235a9e160e5a659f515a5db14f5a3189ca59e3bf5459ae262458d9d41758afec955843cc145759a0dd57273c3756e4d51856cab36256bc14ea5628883b5627727b562090c755b56957555817c954faa4b654acda405497707f536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f651e8ca4851b693ab4fd860234fd5168d4f47666b4f402cf04ef8d9b44d654bd9
  | 8, 5 => 0x6ccba2d86c9dac1a6c7230226c6fb5386c62fde76be756ea6be59fe46ba28d866b6945db6ab65cf36aad1ab56a3769326a08f33d69f4777369a020e96990f250698745fb694327da68cac9576810f87c67fe436467f4ec4c679d2e7c66a00faf6633c4bb661c891c65a9e55465a3f96a65a071736589e6d0657e3cb1655ad61765386bc5650d0185648b31c764551b28641f1403640b0b216388f31c637cf86f632f3cb562ece91062e4a824629d57ab6256236e623d59bb61ef8f4561ea5a3f61c4ca0961aab76f619d587e6176ff9361705634615cecf961437d3a6119ebcc610435b360de9ed75ffebdc45fe8db155f42f66a5efb95e65ed814615e917944
  | 8, 6 => 0x7adff66a7a915ed17a7d51517a5260d57a4dbe1a7a4a86af79fcbc3979e4cdcf79dacc407999b958796de2c778bbf1df789c2ad678684b4e7845acd6781bbe8877f911f87780824677666fac7761408c775fe21d7718055976f5200b769239d8767fbeac7656ba3b763302ef7610422375f5044775ae762f757993917546e97a74b531aa749a912074755ecb744b2fc67432ac4a742490e1741abbac73effae773e2a59b73d6544573c806ee739aba4d737eae2a72f0848b72d47e9a723112c271e3484c712eded371246430709f29e0709007b36ffb47d66fefbffa6fed42076fc605806e9f6f316e6463096ddf9bf86ddf391b6dc9ac696d7021b16ce1db26
  | 8, 7 => 0x8a4cadd08a31c0758a2c30a9898adeb0890870db887fc3178836d17687d44ae6878bfb77873abcfc873a7812869920c38679d8ee863e8dca862c0e7885d3cf8785d2e5c485618e7784a4eb09846c584a84554d618429fe2383f51b8583a7510f8379858d8335bccb82912c538245fc6c81825f16814eb243813494a080f867438096d1e380761e00805cdfa18040ebe5802bb5fe8028538a7f4e6f717f4caa8d7eb1fcf27e66cd0b7e64327c7e439ce07e29b6107e29734e7e1902957dc3de7e7dbe67387d8efbe07d7af2fe7caee35a7cacc4a47c6b15987c5cd0ed7c5b23ec7c35fc257bf5a68f7be224367b71e4607b6994847b560a617b4f81ea7b34b1e6
  | 8, 8 => 0x9a24df759a1f04419a1ae87b99f3538199e605dd99b0d3c299563c299953801d98ede3119856c76d980b9786973ed5bb973e1753971b78fa971576b396c7ac3d96bfd52d96598bf09631d63d95f6170295dafd7595b644f095a5e40294c2039894ba15be946db52f943c37c093ef512a93ed392e93bd7363936e5d7d92e0a5cc92b76c1d9292db56925f47ca924c0e4492251e7692043f4f913ca0a890f3b9b090bb5efa9016997d90063eec8fd5b8278f50254b8ed83cbc8e8a72468e53f6198e51afca8dbb17a38d7050208d0962348cf9d90f8cf5db518cac0e998ca08ee28c39ef2c8bf9ac1f8bd8affb8bd5dd3d8b313f378ad60a1f8a80765f8a59084f
  | 8, 9 => 0xaba72f48ab8d39dcab8343f3ab74272cab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa0ea173a9dcb0daa9167427a8d2b317a8adeb37a8a06769a89c5e09a87d0737a86d7689a7b45779a7a34756a7451c10a7149313a69ea38aa6132c8fa5979a20a570bcdca54897d8a53e5d47a4df6420a493f4f9a445f1fca3bc95ada390573ea2dc573ea2b5914ca2856c09a2801d8da23a47c4a22ad984a1f93924a1227608a0cdf1f5a0580e3aa01ea3699fdffdca9fb759849ea809f79e7fde839e57715f9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79cf57c319c702a6a9c35912b9c2db8489b2729919af4a6149ac5a49b9a6fb155
  | 8, 10 => 0xc0b1d38bc0847af0c01f313fbf932072bf45b7d7bf344d4bbe9151c1bdadf2e6bd29a123bd0b56b6bcfc50b1bceb6dddbcd86f7ebca76cc7bc61b383bc2f8825bbec2fc5bb73ec4ebb57e24fbb004d94baf6b536bac7e909ba7e2584ba6412eab94a71c2b91526ddb8fca74cb8a6039ab87c35b6b7f3667ab7304f88b6e81122b6b87180b6ad522db5c96880b4c678f3b3a73663b36f1e86b359fd8cb3491b5db3294770b2fefee4b2eae545b2b08fa7b29d1a79b270e6dfb1c7f7b8b1b9b89cb1aaa775b1935d20b1835a13b12b8a76b0ba412eb0a24d24b074c118aed3962eae42d19aadeac070adb40031acfa78fdac857047ac36fad4abd6dc81aba938e9
  | 8, 11 => 0xd3803890d303e22ad2ffd68cd2ef3c3dd2e7ae7fd2cc32a8d2239776d220727dd1bae1c4d18f0176d170931fd134612bd0c5d5bfd0a58c92cfe6e6c3cfa4cb5dcf7e006acee4c0d7ce88a557cdfdc547cd94c6eeccc3229fcb9ed109cb56f0a8cb53f772cb510693cb4a5d35caa8a944ca6f605dca5fb61aca247a61c9723d2ac95ae30ec954b4f9c93813c2c8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7b2b977c78ef939c74fc98cc749d4ecc665ab70c5abd77cc57e8c6bc50d2899c4fea445c4c3a943c4852277c397ce49c33e8f23c30c1d85c2938dd3c2797b39c25b793ec24a4dcbc23db30dc2054b3fc1c7c6d9c1905420c1666d39c1162fb5
  | 8, 12 => 0xe3e7eb29e3db6be9e39c45fae2699555e25122e0e1b418c1e17f6a1ee15a8946e144e1cae11b01c6e02ff8c6e0119ff1dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfae7212df80c0bcdf7e4a35df632782df3590d5df333469df3041e7deea97d0ded08536dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dbfc84aadb9cc1d4db78bcafdb6181a4db22e5a3db194a79db17a115db1011a3da67937eda3bba91d980a4dad965f631d9572f2ed92f797bd909a4cbd8bf007fd8a058a1d8233b4ed76b586dd7575791d74a8cf3d744e4e4d7244ef1d64c5e49d5a17579d56e1b5dd553ab03d513ef94d4f48d21d4950c5cd46d5c29d436f57fd4289873d3e96be5
  | 8, 13 => 0xf54c801ef50052a3f4eb2b32f4e5aef1f43ab31cf42ebc7ef412b20ef3af6996f3481209f2d80fa1f2b86089f29d48ebf2355aabf2301733f1551f9cf0ca0198f09436ceefbf048eefa70086ef8f5aa1ef56e089ef463ff4ee9ef714ee7ae469ee43f5cfee40ed3bedc89cd9edaebc5ded4cb68ced407379eb9a0147eb937f53eb6e52dfeb693e5beb5d2db6ea5ac554ea35bd9ce9f35729e9dfcb52e9b49d18e9b0e5b2e98d012ee8b74285e857eb01e7c3012de7ab06f8e7ab016fe7a23e5ee7919837e7489cb8e6c9add1e6b6c017e60659a2e5e6e061e5d309aae5b3348ae59bb07ae548998ee5439b84e4fa4eb6e4ee52bee4c3df4fe48b24f7e43e99c8
  | 8, 14 => 0xff8781e4ff4ee851ff42f187fea82cddfe9888c1fe4a5a22fe1aa226fe120a71fdf36a02fdcbb131fdae81a5fcfd74c7fc481500fc1715cdfbfa4a8afbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa8ae9a3fa551912fa3b72c5fa15893bfa0434e2f9eda84ff9cf5244f98187cef9305a69f8213c27f7e43a7df7705476f6ba45b7f65a6128f61b22a4f60d202bf5fca222f5d284e5f5b7f4c5f589f083
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9cd087d4bc9544dabc56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35aa83b7faaa17977990a7af9c904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fff0ff00ff00ff00ff00fcfc0000fcfc0000cccc0000cccc0000ffffffffffffffff0000000000000000ff00ff00ff00ff000000000000000000a0a0a0a0a0a0a0a00000000000000000ffffffff00000000ffffffff00000000fcf00000fcf00000cc000000cc000000ffa0ffa0ffa0ffa00000000000000000
  | 0, 1 => 0xffff0000ffff00000000000000000000fcf0a8a0fcf0a8a0cc008800cc008800fcf0fcf0fcf0fcf0cc00cc00cc00cc00ffff0000ffff0000ffff0000ffff0000fcf0eca0fcf0eca0cc00cc00cc00cc00ffaaffaaffaaffaa0000000000000000a8a0a8a0a8a0a8a08800880088008800ffaaffaa00000000ffaaffaa00000000
  | 0, 2 => 0xf0f0a0a0f0f0a0a00000000000000000f0f0f0f0f0f0f0f00000000000000000ffffffff00000000ffff000000000000f0f0a0a0f0f0a0a0a0a0a0a0a0a0a0a0ffaaffaa00000000ffaa000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccccccccccccccccc
  | 0, 3 => 0xffaa000000000000ffaa000000000000ffffffaaffff00000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fff0fff0fff0fff00000000000000000ffaaffaa00000000eeaaeeaa00000000ff00ff00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 4 => 0xffff0000ffff0000ffff000000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000f0f0f0a0f0f00000f0f0f0a0f0f00000ffffaaaa00000000ffffaaaa00000000cccc0000cccc0000cccc0000cccc0000ffffffffffff00000000000000000000fc00fc00fc00fc00cc00cc00cc00cc00
  | 0, 5 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0fcfcfcfcfcfcfcfcccccccccccccccccf0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000ffff0000ffaa000000000000ffaaffaa000000000000000000000000ffffaaaaffffaaaaffffaaaaffffaaaa0000ffff0000ffff0000ffff0000ffff
  | 0, 6 => 0xff00ff00cc000000cc000000cc000000fff0ffa000000000fff0ffa000000000ffffffff00000000cccccccc00000000fcf0fcf0fcf0fcf00000000000000000fff0ffa0f0f0a0a0fff0ffa0f0f0a0a0fca8fca8fca8fca8cc88cc88cc88cc8800000000ffffffff00000000fffffffffff0ffa0fff0ffa00000000000000000
  | 0, 7 => 0xffa0ffa000000000ffa0ffa000000000030f030f030f030f33ff33ff33ff33ffffffffaa00000000ffff00000000000000ff00ff00ff00fffffffffffffffffff0f0a0a0f0f00000f0f0a0a0f0f00000ffffffff00000000cc00cc0000000000ff00ff00ff00ff00cc00cc00cc00cc00ffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 8 => 0xcccc8888cccc8888cccc8888cccc8888ff00ff00ff00ff00ff00ff0000000000ff00ff00ff000000ff00ff00ff000000cccccccccc00cc00cccccccccc00cc0000000000fffffffffffffffffffffffffcf0f0f0fcf0f0f0cc000000cc000000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafff0fff0fcf0fcf00000000000000000
  | 0, 9 => 0xcccccccccccccccccccccccc00000000cccccc00cccccc00cccccc00cccccc00ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f000003333ffff3333ffff3333ffff3333ffffcc33cc33cc33cc33cc33cc33cc33cc33cc008800cc008800cc008800cc008800ffffffaa00000000ffffffaa00000000
  | 0, 10 => 0x333333333333333333333333333333330000000000000000ffffffffffffffffcc000000cc000000cc000000cc00000033333333cccccccc33333333ccccccccffffffaaffffffaaff00ff00ff00ff00ff00ff00cc000000ff00ff00cc000000ffffffffffffffffff00ff00ff00ff00ffffffaaffffffaa0000000000000000
  | 0, 11 => 0xff00ff00ff00ff00ff00ff00ff00ffffeeffeeccccccccffeeffeecccccccccc88cc8800000000cc88cc8800000000ffffffffffffaaaa00000000000000000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a000000000ffffffff0000ffffffffffff
  | 0, 12 => 0xccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8f0f0f0f0f0f0f0f0f0f0f0f000000000fff0fff000000000fff0fff000000000f0f00000f0f00000f0f00000f0f000000000005500000055fffffffffffffffffcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0f0f0a0a0f0f0a0a0ffffffffffffffffffeeffeecccccccccccccccccccccccc
  | 0, 13 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000cc88cc88cc88cc88cc88cc88cc88cc88ff00ff00cc00cc00ff00ff00cc00cc00ffffffffcccccccccccccccccccccccc0303ffff0303ffff3333ffff3333fffff0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000
  | 0, 14 => 0xffff0000ffff0000cc000000cc000000fcfc0000fcfc0000fcfc0000fcfc0000ffaaffaacc88cc88cc88cc88cc88cc88ffaaffaaaaaaaaaaffaaffaaaaaaaaaafff0fff0f0f0f0f0fff0fff0f0f0f0f0ff00ff00ff00ff00ff00aa00ff00aa00ffffaaaaffffaaaaff00aa00ff00aa00ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 15 => 0x550055ffffffff00550055ffffffffffffffff00000000ffffaaaa00000000cccccccccccc0000cccccccccccc0000fff0aaa0f0f0a0a0fff0aaa0f0f0a0a0f0f0a0a0f0f0a0a0f0a0a0a0f0a0a0a0ffccffccffccffccffccffccffccffccff00ff0000000000ff00ff0000000000f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0
  | 1, 0 => 0xfcf0a8a0fcf0a8a0fcf0a8a0fcf0a8a0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000f0f0f0f0f0f0f0f0f0a0f0a000000000fff0fff0f0f0f0f0000000000000000033332222333322223333222233332222fffaffaa00000000fffaffaa000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 1 => 0xffaaffaa00000000ffaaaaaa000000003333aaaa3333aaaa3333aaaa3333aaaaccccc8c8ccccc8c8ccccc8c8ccccc8c80f0f0f0f0f0f0f0f00000000000000003333cccc3333cccc3333cccc3333ccccffffffff00000000ff00ff0000000000ffff0000fcfc0000cccc0000cccc0000ffffffffffffffffffff0000ffff0000
  | 1, 2 => 0xffffccccffffccccffffccccffffccccffff0000ffff0000cccc0000cccc0000fc00fc00fc00fc00fc00fc00fc00fc000f0f0f0f0f0f0f0fffffffffffffffffcccccccccccccccccccc0000cccc0000fcfca8a8fcfca8a8fcfca8a8fcfca8a8c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 1, 3 => 0xffffffffcccccccc0000000000000000ffaa0000ffaa0000ffaa0000ffaa0000fefeaaaafefeaaaaeeeeaaaaeeeeaaaa33003300330033003300330033003300ffffffffff00ff00ffffffffff00ff00f000f000f000f000f000f000f000f000ffff0000ffff00000000ffff0000ffffccccffffccccffffccccffffccccffff
  | 1, 4 => 0xfcfcfcfcfcfcfcfc000000000000000033337777333377773333777733337777ccdd0055ccdd0055ccdd0055ccdd0055fff0fff0f0f0f0f0ff00ff0000000000cc88ffaacc88ffaacc88ffaacc88ffaafcf0fcf0fcf0fcf0ccc0ccc0ccc0ccc0fff0ffa0fff0ffa0fff0ffa0fff0ffa0ffffffffffffffffcccccccccccccccc
  | 1, 5 => 0x55005500550055fffffffffffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0fccffccffccffccffccffccffccffccffff00ff0000000000cc00cc0000000000cccccc88cccccc88cccccc88cccccc88ffffffaaffff0000ffffffaaffff0000ffffffffcccc00000000000000000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 1, 6 => 0xffaaffaaffaaffaaf0a0f0a0f0a0f0a0ffffffffffffffffffffffff00000000ffffffffff00ff000000000000000000fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0fff0fff0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffff0000ffffffffffff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00ff00ff00ff00ffff00ff00ff00ff00
  | 1, 7 => 0xff00ff00ff00aa00ff00ff00ff00aa00fff00000fff00000fff00000fff000000f0f5f5f0f0f5f5f0000000000000000ffffffffffffffffcc00cc00cc00cc00ffff0000ffff0000ff00000000000000ccff88aaccff88aaccff88aaccff88aaffffaaaaffffaaaa0000000000000000f0f0a0a0f0f0a0a0e0e0a0a0e0e0a0a0
  | 1, 8 => 0xf0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0ccccddddccccddddccccddddccccdddd00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fccaaccaaccaaccaaccaaccaaccaaccaaf0f0f0a0f0f0f0a00000000000000000fcfca8a8fcfca8a8cccc8888cccc8888ffffffffffff0000ffff0000ffff0000
  | 1, 9 => 0xccc0cc80ccc0cc80ccc0cc80ccc0cc80cc880000cc880000cc880000cc880000ffffffffffffffffffaaffaa00000000ffffff00ffffff000000000000000000cccccccccccccccccc88cc88cc88cc883322ffaa3322ffaa3322ffaa3322ffaaffaaffaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffcccc0000cccc0000cccc0000
  | 1, 10 => 0xf0f0a0a0f0f0a0a0ffffaaaaffffaaaaccc0ccc0ccc0ccc0cc00cc00cc00cc00f0f0f0f0f0f0f0f0f000f000f000f000cccccccccccccccccc00cc00cc00cc00ccccaaaaccccaaaaccccaaaaccccaaaaffaaffaa00000000ffffffff00000000eeaaeeaa00000000eeaaeeaa00000000cccccc88cccc0000cccccc88cccc0000
  | 1, 11 => 0xcccc3333cccc3333cccc3333cccc3333f0f0f0f0f0f00000f0f0f0f0f0f00000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffaaffaa00000000ff00ff00000000000000ffffffff00000000ffffffff000000000055ffffffff00000055ffffffffffeeffee00000000ffeeffee00000000fcf0eca0fcf0eca0fcf0eca0fcf0eca0
  | 1, 12 => 0xffffffaaffffaaaa000000000000000033330000333300003333000033330000ffffaaaaff00aa00ffffaaaaff00aa00fffafffafffafffa0000000000000000f0f0f0f0f0f000000000000000000000f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f033ff33ff33ff33ff33ff33ff33ff33fffff0fff000000000ff00ff0000000000
  | 1, 13 => 0x3322332233223322332233223322332200ff00ff33ff33ff33ff33ff33ff33fff0f0f0f0f0f0f0f0ffffffffffffffffff00ff00ff00ff00f000f000f000f000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff00ff00fc00fc00cc00cc00cc00cc00ffff0000ffff0000cccc000000000000
  | 1, 14 => 0xcccc0000cccc0000cccc000000000000ffff0000ffff0000ffaa0000ffaa0000ffffffaaff00ff00ffffffaaff00ff00fffafffaf0f0f0f0fffafffaf0f0f0f0f0a0f0a000000000f0a0f0a000000000fffa0000fffa0000fffa0000fffa0000fffff0f0fffff0f0fffff0f0fffff0f0ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 15 => 0xcccccccccccc8888cccccccccccc8888ffffffffcc00cc00cc00cc00cc00cc0033773377337733773377337733773377c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffaaffaacc88cc88ffaaffaacc88cc88ffeeffaa00000000ffeeffaa00000000ff00aa00ff00aa00ff00aa00ff00aa00ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 2, 0 => 0xff00ff00ff00ff0000ff00ff00ff00ffcc00dd55cc00dd55cc00dd55cc00dd55f0f0f0f0f0f0f0f0c000c000c000c000ffffffaaffff0000ffff0000ffff0000fffaffaafffaffaa0000000000000000ffaaffaa00000000cc88cc88000000000000ffff0000ffffffffffffffffffffcccccccccccccccc3333333333333333
  | 2, 1 => 0xcccccccc33333333cccccccc33333333cccccccccccccccccccc8888cccc88883333333333333333ccccccccccccccccfffffffffffffffff0f0f0f0f0f0f0f00000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffffaaffaaffaaffaaffaa0000ffaa0000000000000000ffffffffffffffffffff
  | 2, 2 => 0xffffaaaacccc8888cccc8888cccc888833cc33cc33cc33cc33cc33cc33cc33ccffffffff00000000cccc00000000000033aa33aa33aa33aa33aa33aa33aa33aa00ffff0000ffff0000ffff0000ffff00cc55cc55cc55cc55cc55cc55cc55cc55ffffffff00000000ff00000000000000cccccccccc88cc88cccccccccc88cc88
  | 2, 3 => 0xffffaaaaffffaaaaffffaaaa00000000cccc5555cccc5555cccc5555cccc5555ffffffff0000000000000000ffffffff33ff22aa33ff22aa33ff22aa33ff22aaffffaaaaffffaaaaffffaaaaaaaaaaaaffffffaa00000000ffaaffaa00000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0ff0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 2, 4 => 0xffffffaa00000000ff00ff0000000000ffccffccffccffcc000000000000000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ffffffaaffffffaaffff0000ffff0000ccddccddccddccddccddccddccddccddffffffaa00000000ffffaaaa00000000
  | 2, 5 => 0x55000000550000005500000055f0f0f0f0f0f0f0f0fff0fff0fff0fff0ff00ff00f000f000ff00ff00f000f000fcfc0000fcfc000000000000000000000000ffff0000ffffffff0000ffff0000fff00000fff00000ff000000ff000000f0f0e0a0f0f0e0a0f0f0e0a0f0f0e0a0cccccccccccccccccc88cc8800000000
  | 2, 6 => 0xffffeeeeffffeeeeffffeeeeffffeeeeffaaaaaaffaaaaaaffaaaaaaffaaaaaacccccccccccccccccccccc00cccccc00a0a0a0a0a0a0a0a0f0f0f0f0f0f0f0f0ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000fffffffff0f0f0f0fffffffff0f0f0f0eeeeeeaaeeeeeeaaeeeeeeaaeeeeeeaa
  | 2, 7 => 0xfafaaaaafafaaaaafafaaaaafafaaaaaccff0000ccff0000ccff0000ccff0000333333333333333333ff33ff33ff33ff00005555000055550000555500005555afaaafaaafaaafaaafaaafaaafaaafaaafafafafafafafafafafafafafafafafcccccccccccccccccccc000000000000ffffaaaacccc8888ffffaaaacccc8888
  | 2, 8 => 0xfcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0aaaaaaaaafafafafaaaaaaaaafafafafccccffccccccffccccccffccccccffcce0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffffcc00ffffcc00ffffcc00ffffcc00ffffffff00000000ffffffff0000ffffffffeeaaffffeeaaffffeeaaffffeeaaffaaffaafaaafaaaffaaffaafaaafaaa
  | 2, 9 => 0xccccccccccccccccccccccccfffffffffff0fff0ff00ff00fff0fff0ff00ff00ffffaaaa00000000aaaaaaaa00000000cccccccccccccccccc000000cc000000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000
  | 2, 10 => 0xeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaaffffffffffffffffcccccccc00000000ffffffaaffffffaaffffffaaffffffaaffff0000ffff0000ffffffffffffffffeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaff00ff00ff000000ff000000ff000000ffffffffffffaaaaffffffffffffaaaa11115555111155551111555511115555
  | 2, 11 => 0xffccffccccccccccffccffccccccccccffffffaaffffffaaaaaaaaaaaaaaaaaaffff0000cccc0000cccc0000cccc0000fff0fff0fcf0fcf0fff0fff0fcf0fcf0ffffffaaffffaaaaffffffaaffffaaaaffffffff00000000ffaaffaa00000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0
  | 2, 12 => 0xa0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0333333333333333333333333ffffffffeeaaeeaaeeaaeeaa0000000000000000ffffffffffffffff000000000000ffffff00ff00000000000000000000000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaaaaaaaaaffffffffaaaaaaaaffffffff
  | 2, 13 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f000550055005500550055005500550055fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0afafafafafafafaf0000000000000000faaafaaafaaafaaafaaafaaafaaafaaa0000ffaa0000ffaa0000ffaa0000ffaa30f030f030f030f030f030f030f030f0
  | 2, 14 => 0xffffffffffffffffffff000000000000ccc0cc00ccc0cc00ccc0cc00ccc0cc0033000000330000003300000033000000c000c000c000c000c000c000c000c0000000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaa
  | 2, 15 => 0xfcfcf0f0fcfcf0f0cccc0000cccc0000ffff0000f0f00000ffff0000f0f00000bbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccfefeaaaafefeaaaafefeaaaafefeaaaa00ffffff00ffffff00ffffff00ffffffffffffffffffffff00ff00ff00ff00ff
  | 3, 0 => 0xffffaaaaffffaaaaeeeeaaaaeeeeaaaaff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000fff0ff00fff0ff00fff0ff00fff0ff00ffffaaaaffffaaaaffaaaaaaffaaaaaa33333333333333333333ffff3333fffff0f0f0f000000000f0f0f0f000000000
  | 3, 1 => 0xf000fffffffff000f000ffffffffff0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa000000000000000003030303030303033333333333333333cccc0000cc000000cccc0000cc000000ffaaffaaffffffffffaaffaaffffffffffffaaaaffffaaaafafaaaaafafaaaaa
  | 3, 2 => 0xf0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc000000000000000000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaa00000000ffffffff00000000cccccccc
  | 3, 3 => 0xaaaaaaaa00000000ffffffff000000000f0f0f0f0f0f0f0f0f0f00000f0f0000ffff0000ffff0000fff00000fff00000f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff00000033333030333330303333303033333030ccccc0c0ccccc0c0cccc0000cccc0000aaaaaaaaffffffffffffffffffffffff
  | 3, 4 => 0xffffff00ffff0000ffff0000ffff0000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc0ffaaffaaeeaaeeaaffaaffaaeeaaeeaaffffaaaaffffffffffffaaaaffffffffccccccccccccccccccc0ccc0ccc0ccc000ff00ff00ffffff00ff00ff00ffffff
  | 3, 5 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030fcf00000fcf00000fcf00000fcf00000aaffaaaaaaffaaaaaaffaaaaaaffaaaaf3f3f3f3f3f3f3f33333333333333333ccccccccccccccccccccccccc0c0c0c0ffffffffffffffffcccc0000cccc0000cccc0000cccc00000000000000000000
  | 3, 6 => 0xffaafaaaffaafaaaffaafaaaffaafaaa0000ffff0000ffff0000000000000000030f030f030f030f030f030f030f030f11551155115511551155115511551155fffffafafffffafafffffafafffffafaffffffff00550055ffffffff00550055ffffffff333333333333333333333333ccc00000ccc00000ccc00000ccc00000
  | 3, 7 => 0xff00ffff00000000ff00ffff00000000ccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc000f0f00000f0f0000000000000000000000055005500550055555555555555555500ff00ff0000000000ff00ff00000000fca8fca8fca8fca8fca8fca8fca8fca8ff00ff55ff00ff55ff00ff55ff00ff55
  | 3, 8 => 0xff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaa00ff00aa00ff00aa00ff00aa00ff00aa0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffcc00cc00ffffffffcc00cc00ffffaaaaeeeeaaaaffffaaaaeeeeaaaa0000555500005555555555555555555503030303030303030303030303030303
  | 3, 9 => 0xeeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaffffffaaffffffaaffffaaaaffffaaaaccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccffffaaaaffffaaaaffffffffffffffff00000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ff
  | 3, 10 => 0xffff0000fff00000ffff0000fff00000ffeeffaaffeeffaaffeeffaaffeeffaacccccfcfcccccfcfcccccfcfcccccfcfffffffaaaaaaaaaaffffffaaaaaaaaaaeeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff00000000fcfc0000fcfc0000fcfc0000fcfc
  | 3, 11 => 0xffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000cf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fccffccffccffccffccccccccccccccccffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ffeeffeeffeeffeeffeeffeeffeeffeeccccccccccffccffccccccccccffccff
  | 3, 12 => 0x555555005555550055555500555555ffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffff000f000f000f000f00003333000033330000333300003333ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa
  | 3, 13 => 0x33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc00cccccccccc00cc00cc00cc00cc00cc000000ffff0000ffff3333ffff3333ffffccccffffccccccccccccffffcccccccc3333333333333333fffffffffffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 3, 14 => 0xccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaffffffffffff0000ffffffff00000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafcc00cc0000000000cc00cc0000000000fffc0000fffc0000fffc0000fffc000000ff00ffffffffff00ff00ffffffffff
  | 3, 15 => 0xffffffff000f000fffffffff000f000faaaaaaaaaaaaaaaaffffaaaaffffaaaaffaaffaa00000000aaaaaaaa00000000cc00cc00cc00cc00ccccccccccccccccffffffffcccc0000ffffffff00000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccffffffccffffffccffffffccffffff
  | 4, 0 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00cccccc00ffffcc00ffffcc00ffffcc00ffffffffaaaaf0f0a0a0ffffaaaaf0f0a0a0333333333333ffff333333333333ffff0303ffff0303ffff0303ffff0303ffff00000000000000003333333333333333ff33ff33ff33ff33ff33ff33ff33ff33
  | 4, 1 => 0xfcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0cccccccccccccc00cccccccccccccc003300ff003300ff003300ff003300ff00ffffaaaa000000000000000000000000afafafafaaaaaaaaafafafafaaaaaaaaffff3333ffff3333ffff3333ffff3333ffffffff00000000ffccffcc00000000cc00cc00cc000000cc00cc00cc000000
  | 4, 2 => 0xccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000cccccccce0e0a0a0e0e0a0a0e0e0a0a0e0e0a0a0ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 4, 3 => 0xffffffffcccc0000ffffffffcccc0000cccc0000cccc0000ccccccccccccccccaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000fffffffff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000000000fff0fff000000000fff0fff0cccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000
  | 4, 4 => 0xccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fffffccccffffcccccccccccccccccccc0f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff
  | 4, 5 => 0xeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa0000fff00000fff00000fff00000fff0fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0ff00ff00cc00cc00ff00ff000000000033333333333333333333000033330000ffffffffff000000ffffffffff00000033ffffff33ffffff33ffffff33ffffff00ff00ff00ff00ff00ff00ffffffffff
  | 4, 6 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00ff00ff00ff00ff00ffffffffffffffffffaaffaaffaaffaaffaaaaaaffaaaaaa
  | 4, 7 => 0xf0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfc0000555500005555ffffffffffffffffff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff0000000000ffff0303ffff0303ffff0303ffff0303ffffffaaffffffaaffaaffaaffaaffaaafafafaf00000000afafafaf00000000
  | 4, 8 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0ff00ff00fff0fff0ff00ff00fff0fff0ffffff00ffff0000ffffff00ffff0000f0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffaaffaaffaaffaafaaafaaafaaafaaaffffffaaffaaffaaffffffaaffaaffaacccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00
  | 4, 9 => 0xffffffffffffffffffaaffaaffaaffaacc00cc00cc00cc00cc000000cc000000eeeeaaaaeeeeaaaa000000000000000000cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00cccccccc00cc00cc00cccccc00cc00cc000000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaa
  | 4, 10 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaffffffff00ff0000ffffffff00ff0000ffff0055ffff0055ffff0055ffff0055ff00ff00ff00ff00cc00cc0000000000ff00ff00ff00ff00ff00000000000000f0f0f0f0f0f0f0f03030303030303030ffffccccffffcccc0000000000000000
  | 4, 11 => 0xcc00cc00cc00cc00cc00cc0000000000ccffccccccffccccccffccccccffccccffff0000ffff0000f0f00000f0f00000fffaaaaafffaaaaafffaaaaafffaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf
  | 4, 12 => 0xffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000fff0aaa0fff0aaa0fff0aaa0fff0aaa0cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafa
  | 4, 13 => 0xccff00ffccff00ffccff00ffccff00fff0f0f0f0f0f0f0f0c0c00000c0c00000cccc000000000000cccc000000000000eeeeaaaa00000000eeeeaaaa00000000cc00ff00cc00ff00cc00ff00cc00ff00f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff00005555000055550000000000000000
  | 4, 14 => 0xf000f000f000fffffffffffffffffaaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff0033333333330033003333333333003300fffffffffff0fff0000000000000000000550055005500550000000000000000
  | 4, 15 => 0xfffff0a0fffff0a0fffff0a0fffff0a0000f000f0f0f0f0f000f000f0f0f0f0fffffff00ffffff00ff00ff00ff00ff000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f00000000000ff00ff33ff33ff00ff00ff33ff33ffaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeae
  | 5, 0 => 0xcccccccccccc0000cccccccc00000000bbaabbaabbaabbaabbaabbaabbaabbaaccccccccccc0ccc0ccccccccccc0ccc0ffffaaaaffaaaaaaffffaaaaffaaaaaaff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000fffffffff0f0a0a0fffffffff0f0a0a0fffaffaafffaffaafffaffaafffaffaa
  | 5, 1 => 0xcccccccccc000000cccccccccc000000ffccffcc00000000ffccffcc00000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000ccccccccccccccccccccccccffff000fffff000fffff000fffff000f
  | 5, 2 => 0x33ff000033ff000033ff000033ff0000cccccc00cccccc00cc00cc00cc00cc00cc00c000cc00c000cc00c000cc00c000ff00ff00ffffffffff00ff00ffffffffff00ff00ff00ff00cc000000cc000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c00000000000000000fff0fff0fff0fff0aaaaaaaafafafafaaaaaaaaafafafafa
  | 5, 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000fcfcccccfcfcccccfcfcccccfcfcccccccccc0c0cccc0000ccccc0c0cccc0000ffccffccffccffccff00ff00ff00ff00
  | 5, 4 => 0xccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0fffafffa00000000fffafffa00000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ffffffff00000000ffffcccc0000000000550055000000000055005500000000
  | 5, 5 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333fffffffff0f0f0f0f0f0f0f0f0f0a0a0f0f0a0a0ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fffaaeeaaffaaeeaaffaaeeaaffaaeeaa
  | 5, 6 => 0xcccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccffccffccffcccccccccccccccccc00005555555555550000555555555555ffaaffaaffaaffaaffaaffaa00000000
  | 5, 7 => 0xfffffffffcfcfcfc0000000000000000fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffcc0000ffcc0000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00550055555555550055005555555555fffffffffffffffff0f0a0a0f0f0a0a0cccc0000cccc0000cc000000cc000000ccccccccffffffffccccccccffffffff
  | 5, 8 => 0xfffcfffcfffcfffc0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0ffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaafcfcececfcfcececfcfcececfcfcecec00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffccff00ffccff00ffccff00ffccff00
  | 5, 9 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0f33333f3f33333f3f33333f3f33333f3fffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00ccffaaaaaa00000000ffaaaaaa00000000
  | 5, 10 => 0xf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffcc000000ffffffffcc000000f0f0f0f0f0f0f0f0f0f0fffff0f0ffffffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccc00cc00cccccccc0000000033333333333333333333333300000000
  | 5, 11 => 0xffaaffaaffaaaaaaffaaffaaffaaaaaa0000000000ff00ff0000000000ff00ffabababababababababababababababab0000ffff0000ffff00ffffff00ffffff00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000cccccccccccccccc
  | 5, 12 => 0xf0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333333333ff333333ff333333ff333333ffffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaffcfcf0f0fcfcf0f00000000000000000000fffff000fffff000fffff000fffff
  | 5, 13 => 0xffffffff00000000ffffffff33333333fffafffafffafffafffafffafffafffaffffffffffffcccc00000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000c0c00000c0c00000c0c00000c0c00000fffffffffcfcfcfccccccccccccccccc
  | 5, 14 => 0xff00ff00ff33ff33ff00ff00ff33ff33cccfcccfcccfcccfcccfcccfcccfcccfffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330
  | 5, 15 => 0x33333333ffffffff33333333ffffffffffffccccffff0000ffffccccffff0000cc888888cc888888cc888888cc88888800000000ffffffff00ff00ffffffffffffaaffaaf0a0f0a0ffaaffaaf0a0f0a000005555ffffffff00005555ffffffff0000000000000000ffffffffffff0000ffffcccccccccccccccccccccccccccc
  | 6, 0 => 0xffff000000000000ffff00005555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff00000000ff00ff0000000000ff00ff00ffffffffffffffff333333333333333333333333333333330000000000000000fffffaaafffffaaafffffaaafffffaaafffffffff0f0f0f00000000000000000
  | 6, 1 => 0xfcccfcccfcccfcccfcccfcccfcccfccc00000000ffaaffaa00000000ffaaffaa00ff00ff00ff00ff33ff33ff33ff33ffccc0ccc0cc00cc00ccc0ccc0cc00cc00ffffffffffffffff0000ffff0000fffffeaafeaafeaafeaafeaafeaafeaafeaaffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000
  | 6, 2 => 0xffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000ccccccccc0c0c0c0ccccccccc0c0c0c0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffc
  | 6, 3 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00ffccccccffccccccffccccccffccccccff000000ff0000000000000000000000
  | 6, 4 => 0xffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccff00f000ff00f000ff00f000ff00f000fffffffff0f0f0f0ffffffff00000000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000
  | 6, 5 => 0xffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f000000f0f00000f0f00000f0f00000f0f0000fffffcfcfffffcfcfffffcfcfffffcfcfffff0f0ffff0000fffff0f0ffff0000ffffffff00000000f0f0f0f000000000fffff0f0fffff0f0ffff0000ffff0000
  | 6, 6 => 0xccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffffffffffffffffffffccccffffcccc
  | 6, 7 => 0xfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0
  | 6, 8 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000fffffffffffffffff000f000f000f000cccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 6, 9 => 0xffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffc0c0c0c0ffffffffc0c0c0c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2004003
  | 4, 0, 0 => 0x80c038044030080340440080c02c044008070180a4008010240440200701805400801010034
  | 5, 0, 0 => 0x201c0607404500025048110401e50000804824088055000230481108821500002030200741b50000c020110601b50001f048110401e5000020041d0101650000c020180101650000c02012034055000020301c0601b50000c0441a0640550000203018010175000020480602816500015048100500f500013048110400f5
  | 5, 0, 1 => 0x2048240880550000c04835074345000020303306005500002030070c80550000c0341d0c40450000203011060305000020482f0882150000c020070b8055000270482d04026500002048060741b5000020300d0b00450002b048110402a500002030120340a5000020a40c034045000020341d0a00450002704419074265
  | 5, 0, 2 => 0x20483b0880550000c0483a074345008110dc1d0140f60000203039074345000020300d074045000020302f06405500008048110881e5000080481101805500002030070b80a50000203012038055000020e0070180550080c0dc1d014166000150482f0400f50000203401074045000270482f0402650000c0d811060055
  | 5, 0, 3 => 0x20304207404500002030410340450000c02011064055000080480601416500002030190744050000c0fc11060055000020301202c0550000203038034045000020301d0f80450000c0d82f06005500002048110881e50003d048110400f5000250482f040215000020302f0603050003c0080c0341d5
  | 6, 0, 0 => 0x2030120c8050598000080c048110605060000c020120880505980009c120444f07426600048030120444e0158000084d130100740f60000c020120444b0158000080c0480d07405600002030111281d0158000080c0482f12405600048030120444701580009c460441007426600025114110401d085800030080481111005600002030120bc1008580010c27048110401d6
  | 6, 0, 1 => 0x20485a0bc10015800030080485904005600012044100745803d800030120bc220c40560002704811074570998000080c0443707405600025048110401d0858000080c0482f138056000270e012044100998001580c020120442260000203055074040598000080c1142f0400560000c04811074540158000080c14c110400460080c1482207405059c000080c1442f040046
  | 6, 0, 2 => 0xc118660401d0998001941219022074056000630080c048110418000080c0bc180140460000c048620d41d015800054120441d15c0f600002030120341d011800184560080c048106000150e0120441003d800008120bc570a00560000c020120446001580009c110401d17c2660000c178120445d01580008c0c048110405c6000560080c0481016d8001200c04811040056
  | 6, 0, 3 => 0xc1c0110401d0158001206f1b81104005600002030120446d1418000080c1b0100744060000c0201115c5f01580003008048111ac0560000c04835074161a1800158020301204014600002048110746a0158000080c0e4690746860000c0201204467015800030121984f0742660000c0201204410141800054110401d17c0f60000c0441a040390158000082f0405f0a0056
  | 6, 0, 4 => 0x20e012018050598000080c1e40d0740560002704810074260598000080c0487804050600002048621dc1d015800008121d8100741b6000021bc6e0bc100158000080c048111d4056000020a4120440601580003012044100c450600002030731d0180158000080c0bc1817c0560000209c120b4100158000080c1cc3806005600002030720bc100158000080c1c411040046
  | 6, 0, 5 => 0x80c048220740520dc000080c0482e02816600002030120bc820158000308104811040056000020301017c0505d800054120401d03c166000020181d17c0505980003012040801fc0560000c0206c044100158001f80c0482f04005600025048111f41d0858000080c1f012040056000020485a1ec100158000080c048570141760000203012044100c18000080c1e82f060056
  | 6, 0, 6 => 0x203038044190158000081204489074056000020487804028015800048110407f0a005600002030110341d011800030650e0110600560000203018074040d1800030110d41907405600002030120bc7d015800030080485701416600056008120bc100a180000888048100500f60000203033048100158000080c0488706005600086030120bc850158000300804884040056
  | 6, 0, 7 => 0x3c0080c0601d0598000308f134110400560000c0bc1017c310158000080c04811238056000560080c0482f0618000080c0482f2340560000c02012040052318001580c020110405f60000c0200704005059800008120441d22c0560000c0201204455015800030120bc570c40560000c22810074040598001580c020120445760000c0201017c050598000081204401074056
  | 6, 0, 8 => 0x2030120bc9801580025c080481108805600008048110409601580009412044220742160080c1e41106005029c000080c254100741b6000940300804810015800030360481104005600002030121e018015800030080481124c0560000c048110607f0158000080c048922440560000c02012044900158000080c048220281660000c04c12044100158000080c0482f0405c6
  | 6, 0, 9 => 0xc02012044a01a180003008134110400560000c048850749f059800008270482f040056000560080c0481005d8001580204806074166000022781204410141800008122740601416600002030120bc9c015800048110181d0c40560004803012044220158000080c048590400a60009b030790bc1001580002012044220140f6000020309a0601d06d8000081204410074996
  | 6, 0, 10 => 0x2030120743e0158000080c0e41d0586860000203012044a501580000812190220741b60000c020121e0100158001580c0201204016600002030a40401d01180000812044a30a00560000203019074050598000080c268900741b600002030122881d0158000301213c1d09816600002030620e41d0158000080c2842f0600560000c0201204410079800030460401d098166
  | 6, 0, 11 => 0x3011064ac07405099c001200c048112ac0560000c02012088800158002a8080481108805600002030120444e14180002012044980a00560080c04822074a9059c000080c2a01c06005600056030120bc100c58000301204435074a7600002030120bca60158000080c048781b40560000c048111b47f0158000080c01c2e07404600002030120444714180015802030110641d6
  | 6, 0, 12 => 0x804811088280158002d80c044190742660000c1e410074b50598000080c0482f2ac0560080c1e4b41541d015c000080c2cc19074056000b208c12044220158000080c0341d014046000b109412044100858000080c2c0110401d6000af0080c04810059800030122b8100740560000216810074040598000306c044350740560000c048780403101580003008044ad17c056
  | 6, 0, 13 => 0x20303806004059800008c004811040b9600023030bf04410015800008be0482f0400560000203012040052f58000080c0e01203405600002030122f01d0d1800048bb044100742660000c2a008044180158000080c044ba17c056000020481016c280158000301504811040b9600002048b804096015800008290481108821600002030122dc100598000080c04811040506
  | 6, 0, 14 => 0x20300d0601d011800094120441d15c21600002030120605b0158003140c048110401d6000020301017c0a059800094380481104021600002030c40401d0158000080c0481130c05600002030460bc100158000080c04810140c26000020300d0745f0158000080c2a020074056000020301230405059800030650482f040056000020301215c0a059800020121d811040056
  | 6, 0, 15 => 0x203012044ca015800030120bc100d4056000020301132419015802030123201d01416700025044100745f08580009c120446b0742660000c048c7040310158000080c0e0110601b600002030120bcc60158000080c0482e0741b600002030070400a0598001200c0481115c056000021bc6e044101418000080c0482f13c056000020302f11c5f01580000812040140a0056
  | 6, 1, 0 => 0xc02012044d00158000300804811040216000020301206014015800008121d8690740560002704810074800998000080c0482f33c0560000c02012044ce01580025002030120400a6000940080c0601d011800030cd048110402a60000c1e4110601d0858020307904418014b970000c048620e81d0158001200c0441017c056000021b810074cc059800030080481132c056
  | 6, 1, 1 => 0x2048110181d01580003008048572000560000c02045044100158000080c3581d0101660002909c12044100998000080c354d40740460000c020510441001180000812044d30a005600002134100740f059800054120401d2000f6000d203012044100158000308f0481104005600002278121e01001580003079044d106005600002030120401d101800008120442203c0a6
  | 6, 1, 2 => 0x48030120400505980015802030120bc476000020301221c10015800048110401d36c05600029054120441003d800030120405b0c40560002504810074210598001200c0482f0400560000c020102005f0158000301204410368056000560080c0480d07580002012168110400560000c364120446d0158000300804811138056000020301236018015800008d703012040056
  | 6, 1, 3 => 0x233001204410015800020110405f0a0056000561200c04811041800030080484c04005600002030121040d0158000080c04439074a7600012044352581d1a180003008048dd2440560000c02012044100158000080c0487811c056000b2008120bc2201580003012370110400560000c020110600501180009c120441807426600002048220500503d80002012044570a0056
  | 6, 1, 4 => 0x804811190220158000080c04811088506000020481d1a8050598000080c0484207405600002030bf0bc100158000487604435074056000022a0120181d01580003012040140c4056000020481137c1d01580003008048d504005600002030120441007980005412044180740f6000020482f0602801580009412378100742160000203041060040598000080c04878138056
  | 6, 1, 5 => 0xe503079044100158000307a02011060056000b6030120bc10099800008aa04811088056000020a412018050598000080c0481c040e4600025048100742138d80015802030123881060006f0206e044100158000081204028014176000150481124c1d03d8000080c0482f3840560000c020110605f01580009445378100740560000c048110407f015800030e00401d010166
  | 6, 1, 6 => 0x15134110401d03d8000086f1b87804005600002030622f01d0118000080c0481801417600002030120bc1006d8000080c044e90740560080c048100142605dc00020120402801416600002048622581d01580004811040e807426600002030120bc100c18000080c01c200740560005603008048102018000080c0641d20005600002030120441039d8000080c0482f398056
  | 6, 1, 7 => 0x20300d074040598000080c3b01807416600002030120bcd4015800008123ac10074056000ea048110401d0158000080c0bc100e405600002220120bc1003d8000300804811040e46000020a40c044190158000482f040280c40560000c020120447d0158000080c048112ac5060005602012044100a1800008110641d0a0056000020303801c2e015800000020300d074045
  | 6, 1, 8 => 0xc0481106810015800030120bc180c4056000020304d044102e580003008048113bc0560000c020120442e0158001580c020120441860000203012044a30158000080c0482f2b4056000652f89a0401d0158000080c0441d3b80560000204801074050598000080c0bc2217c05600812044c80740503dc00030080446d17c056000ed03008048100158000300804818014166
  | 6, 1, 9 => 0x27048113dc1d09980009c0804811040056000083d812044100158003d40c1e4110400560000c3d0123cc10015800008c00482f0400560000c020120449c01580000812168110400a6000023c812070100158000300804811260056000020301211c5b0158003c4080486404005600002030120bcf0015800030360482f0400560000c054120bc10015802030120601d098347
  | 6, 1, 10 => 0x80c04810098b905dc000080c048d50400a600002030d50601d0118001200c3e41104005600002030100341d01180005412044103e00f600002030120bc4b0158000080c0441017c5060000c020121b40505980003008048620600560000203012044320158000080c0482f1100560000c048100c40505d8000080c0481115c50603008048100142a059c000480607431014166
  | 6, 1, 11 => 0xc02012198100158001200c04811040506000020301130c5f015800008be0481c0400560000c0fc120441001580003008048101a405600002030121e02201580003012044221fc056000021d8110e41d015800030110641d0c40560000201c120181d01580015802030120bc226000f20201204410015800030fa04811040056000610080c048100158001580c020120446d6
  | 6, 1, 12 => 0x4803012040800158000080c0481014016600002030120bc6b0158000081807428010166001010541204410075800008120341d0a00560002504810074800858000080c0482f04050600002030120441d40180203079188550740570000c02012044ab0158000080c0482f3fc0560000c1e4113f81d01580003008048113f405600002030123f01d015800030fb04811214056
  | 6, 1, 13 => 0x2030200740405980012012044100a005600002030110401d41d8000080c048782ac0560000203012045060158000080c061050740460010402012044100158002f80804811040056000020a40c060040598000080c04811041036000020482f11c280158000080c048d8040056000020a40c0480d015800030120441040805600002048100a00a0598000080c0bc5717c056
  | 6, 1, 14 => 0x12044100750a085800008110181d17c056000021b0112581d0158000080c0602c0101660000c020120444f01580008c0c1e411060056000020301d3840405980000909048110400f600002030120600a05980042025048110401d6000020e012044060158000080c0481134c0560000c02046044100158000a4250481104021600027048110401d099802030120341d014267
  | 6, 1, 15 => 0xc2a0082681001580003065268100741b60000c0201204510015800030120450f074056000022f89a0401d06d8000080c0482f4380560004803012044180158002285a04410074046000020306c0bc1001580005412130100740f600025048110601d0858000080c048114341d60000c0201243010059802030790601d01434700015048110401d03d800048110401d42c266
  | 6, 2, 0 => 0x2030120451401580003012044571fc0560080c048100282a059c0000812044960749f60000c228d50401d0118000080c0482f154056000020a41237822015800008f6048110400a6000560080c0482f15d80002012040800a00560000204410075130158000080c044182e40460000c02007044100158000080c0484701417600002030120451201580004911044100740f6
  | 6, 2, 1 => 0x2030120bc900158000080c1e01017c0560000c0441017c7f0158000080c0482216c05600002030121b40a05980000812044c80740f6000560080c0bc1017d8000080c0491811c056000020301204517015802030790601d0148370000c020120400a0598000080c0441d45805600012044104541d03d8000080c0487815c05600002030d4074040598000202b04811040056
  | 6, 2, 2 => 0x225c120bc22015800008120bc102580560000c0482f11c3101580046c27048110402660000203072044102e5800008120449d0180560000c048100c40a059800030fa048110880560000c0601d0c40405980003008048182000560000c46812044100158021e4111541d0140f700002030120401d465800030120341d0c4056000563480c048110418000080c0482f24c056
  | 6, 2, 3 => 0x2030110641d01580008c0c048110402160000c1e4de0601d0158001200c0487804005600002030120bca01a18000080c1342f040056000aa07c12044100158000080c2841106005600002030120881401580002012044180a00560080c048100142a059c000080c0481147005600056008d703012041800008120bc220140f60005600812044060758001200c048111b4056
  | 6, 2, 4 => 0x2303045044100158004800c048110400560000c048101fc0505980003008048113840560011f0301204410099800030080482404005600002030120451e01580003012044100751d600002030120701006d80c1e410074260101670000c02012378100158002c8250482f04005600002030120400405d8001f80c04811040b960000204806074040598000080c048a0074346
  | 6, 2, 5 => 0x27048110881d099800030120d46907468600002030f9044101418000300804811398056000020302f2b45f01580015802030121e0106000020480d0041d0158001580c048110407f6000020482f26028015800030080486d2000560000248c121901001580000922048110400f60000c020120452101580003008048100101660000c0f412044100158000080c1e42f060056
  | 6, 2, 6 => 0xc020110403901580022008048110400f60000c0488a0bc100158000080c04929060056000aa094120441001580005412044220740f6000020482f0882801580003008048110401b60000c0201204528015800020120446d0a00560000c02012188100158000301249c11040056000020301807526059800030110401d49405600002168d50401d0118000092404410074056
  | 6, 2, 7 => 0xed1580c02012041800030080482e01416600012044224541d03d8000080c04810200506000020301016c5f0158000080c01c110400a6000024ac12044100758000092a0401d0101660000c02012044ad01580009c12198100742660000c020110885f015800008121d82f040056000020301215c5b0158000080c048113040560000241012044100158000300804811350056
  | 6, 2, 8 => 0x2030100505f0158000080c048220141760000203012044ba0158000080c4b4100741b60000204811040281418000080c0481415c0560000c02012044f001580204806074054b0167
  | 7, 0, 0 => 0x208c0c0481115c0570080c048110881d014a780000c048110d41d15c0570000c048110403a07405700002030120881d0101670000c0e012044100d405700002030124301d15c167000b609c120441007426700002030120444108805700131030080481104005700002030120453013805700002030380490c0401670003c0080c0481007416700002030120442f15c0570000203012044104bc057000020312e04810074057
  | 7, 0, 1 => 0x24e00c048110400570000203012188bc0740570000c1e4110601d0c40570000203008048111b4057000b6030120442207426700002030510401d20004700002048110401d0a0217000024dc0c0481111c057000020313604811060057000b208c0c04811040057000020301204535074057000560080c1cc120401d7000560080c048114d0107000020301218841060057000020301113c1d17c057000024cc110401d4c8057
  | 7, 0, 2 => 0x203038048114400570000c044100d41d17c057000020a40c0481104021700002030120441d4f40570000203012044224f00570000203012044104ec057000020310c0401d17c1670080c04879044100140a800002030740481115c05700002030450401d20005700002048110413a0a005700002030110bc1017c057000000080c0480d0740560000c02012044100a0057000020301204539074057000560080c048101a41d7
  | 7, 0, 3 => 0xc02012044100c4057001080080c048110401d70000203140048110400570000c0493f044100c405700002030a82681d15c0570000c044ad0745f0c405700002030a80e09a0400570000203012268100741b70000c04822074800c4057000020313604811154057000000080c0481002816600002030121381d200057000000080c0601d0101660001204498074280c405700002030114f81d17c0570000208c0c0441017c057
  | 7, 0, 4 => 0x2144110401d0a00470000c020120441021405700002030740441017c0570000203012044220741b700002030121882207405700002048115141d0a0057000560080c048660401d70000203012045440600570000250c1204422074057000020a40c04811124057000020301204530040057000000080c0482f11c05600002030120446b074057000020485a0401d200057001420301204410074057000025040c04811040057
  | 7, 0, 5 => 0x2030120454b060057000020301204410528057000020492a04410074057000020a40c0481016c057000020481d15c800a005700002114110401d0a00570080c1e411060550740580000c04811041490c4057000020e012040800a005700002030120341d01416700000094120441007421600002030120441d5200570000c02012044101fc057000020301251c10074057000020303801c11040057000020301204410518057
  | 7, 0, 6 => 0x203012044180742170000203152044100740570000204811088f80140f700002030180748001404700002048111381d0a0057001510080c0482f040057000020301204410540057000001200c0481104005600002030120454f0740570000c5387904410074057000020301204410534057000020a40c14411040047000020482e0181d01416700002030120454c074057000022c40c048100141670000c0201204410244057
  | 7, 0, 7 => 0x20a40c04811138057000022f8120401d0141670000203012044184e8057000020301108839074057000020a40c04857200057000020301254c22014167000020301204556074687000020a40c114110400570000203038048100281670000222012044220740f7000025540c3e41104005700002030a10482f04005700154008120442207405700002030120455312c0570001204422074280c40570000203012040800140a7
  | 7, 0, 8 => 0x20315f0441807405700002030120441057805700002030120455d074057000020315c1b0100740570000256c0c04811040057000020a412168110400570000c0e15a04811040057000024880c048110400570000203011564100e405700056008b10301204410700002049580401d0a00570000c194120401d01416700002030120441055c057000020307904444074057000020401d2005f0a00570002903012044220c4057
  | 7, 0, 9 => 0x204811040280140a700002030510441807404700002030120441001450700002030120441007564700002044180742801404700002030460401d01416700056008be048110401d700002030110601d015637000020301204562040057000b603012198100742670080c048110881d0149f8000020301204561060057000023c412190f0074057000020301204160200057000560080c0481154c227000020a40c0408017c057
  | 7, 0, 10 => 0x2030120413a0148c70000204811040285a4057000020304504418074057000121d8110401d0c405700002030380481820005700002030120601d5a00570000203051044100b0047000020a412044570a00570000c04811041670c40570000203012044d106005700002048dd2441d0a00570005603065048110401d700048030380481104005700002030120441d5980570000203051048110400a7000020301204410015657
  | 7, 0, 11 => 0x208c0c0482f04005700002030a80481c040057000020485a04418074057000560080c118110401d7000021bc0c04811040507000020306c04410074057000020a40c048dd244057000020316f0401d5b80570000203012044575b405700002030125b0910740570000203012044100156b7000020484c0401d0a0057000020301213c1d014167000020496a044100a00570000c04811040f80c4057000020a40c04418014047
  | 7, 0, 12 => 0xc05412044220740570000208c0c048100141670000c048100d41d01416700002030180748017c057000ed15802030120881d700002030121897407405700002048112601d5cc0570000204811041600a0057000020a4110405f0a0057000020a40c0484c04005700002030100e46907405700002030110401d5c805700002030120401d5c405700002048d50401d0a0057000025540c048110405070000204811041700a0057
  | 7, 0, 13 => 0x560080c048110bc107000021bc110401d5e40570009b030790444407405700002030100757817c1670008803008048110400570080c04811040050980a8000021bc6e0401d2000570080c044180740509804800002030120401d3301670000c4d812044100c4057000020e012044180a0057000020a40c048d5040057000025dc12044100740f7000020301204576074057000560080c0481113c1d700002030120441d5d4057
  | 7, 0, 14 => 0x131049800401d0a005700002030120457f07405700002048110881d0980f7000025f8120442207405700000030080481020005600002030120441003c0a70005600823030120441070005603012044100d41d70000203012044105f405700002030110602c0140470000203012044100757c700002030115ec1d17c0570000203011074e10140470000203074048100141670000203012044180140a7000020497a1d811040057
  | 7, 0, 15 => 0x560080c1d012044107000020301204455074057000b603046044100742670000c020124301104005700002030120400d074057000020a40c1c811040057000026081216811040057000020a41204464088057001010081204422074057000020307a0601d20005700002030120441d60405700002044180745f0a0057000020301213018074057000025540c04810200057000432d80c048110401d700002030125a811060057
  | 7, 1, 0 => 0xb6030120444f074267000020318604410074057000026140c0481007405700002030120bc1011c0570000c19412044100741b7000560080c2a09a0401d700184030120441007405700002031830441807405700002030123781d15c057000022f812044100741b70000203038048de040057000020301204418580057000020a40c0441817c05700002030100601d010167000020301235418074057001310a40c04980040057
  | 7, 1, 1 => 0x21e8110601d0a00570000255412044100a005700002030120441d62c0570000c0e0080481020005700002030120458a074057000b209412044100742170000c62412044100c40570000203038048113840570000c020121b8110400570000c048110401d0c4217000021bc291b8110400570000002012044100a00560000c2a0080481104005700002030120401d0148c7000020301262011040057000020481161c10258057
  | 7, 1, 2 => 0x56008120401d20028700002030380481148405700002030120449307405700002030120444115c0570000203038048100101670000203012044c64f00570000203012044900740570000c048110891507405700002030de0401d17c0570000c048110401d63c057000020498e0401d6340570000c048110413a0c405700086030122141d2000570000203012044100158c7000020318204811040057000020301254c10200057
  | 7, 1, 3 => 0xb6030120441d15c267001950080c048110400570000203011074e117c057000b603038048110402670000203012130930740570000c1e4110601d01426700194158020301204080700002030380486d2000570000203012044bc075937000020a40c1e81106005700131030126001807405700002030121f41d200057001920080c048110400570000203012041912000570000c048110401d640057000020301207457010167
  | 7, 1, 4 => 0x203012044574f005700002030100745f0101670003802012044100a005700002048110409607405700002030111041017c057000021bc6e044180740570000c144110401d0c40470000203012040140140f7000020303804811398057000020a4120bc100a005700002048bb04410074057001980080c04811040057000ed0080c049970401d7000291f80c04811040057000560082903012040807000020319604811040057
  | 7, 1, 5 => 0x20a40c048112080570000203012045990740570000003008048110600560000c02012044100140a700002030113501d014047000b209445044100740570000c0481d15c800c40570000c02012044100142670000c114110401d0c40570080c04811040050282a800086048112141d0a00570000c0e012040800c4057000020481154c100a0057000b20080c0482f040057000020a41204028014167000860080c04439074057
  | 7, 1, 6 => 0x203038048110401b700194158020481104028700002030121881d15c057000021bc6e044550740570000203011074e617c0570000203011040bc074047000020e0120446d0a0057000020303804862040057000020319c0401d17c05700002048111f41d0a0057000020499b044100740f700002030120441d6680570000c048111381d0c405700002030120416d01416700002030070401d010167000b6030110401d17c267
  | 7, 1, 7 => 0xc0401d2005f0c4057000020a40c048111f4057000560080c0481807480700002030120446d0140a700056008290481104028700002030110405f4f0057000560099f03012044107000020307a0441d38405700002030120401d67805700002030120893a20005700012168110401d0c4057000860306c0448507405700002030120441d15c1b7000025540c04811060057000860a40c04811214057000026741204410074057
  | 7, 1, 8 => 0xed008120401d0a005700002030620401d17c057000120441d15c280c40570000204818074280141670080c0487904410014b9800002031a3048110400570003804811040280c405700002030a8268100741b700002030123e42f040057000026880c04811040057000560080c048110416d700002030122d0180740570000c044100d439074057000020304d044100740570000203012045a107405700002030110401d680057
  | 7, 1, 9 => 0x2030112b41807405700002048dd044960740570000203012045a40740570000c04811040310140a7000ed65002030120400570082903012040050981680000c044180743101404700002030110e41d15c057000020304d130100740570000203038044100e405700002220120441d15c0f7000020a40c0482f06005700002030110401d17c1b70000222038048110400f7000023940c048110400570000c0487904410074217
  | 7, 1, 10 => 0xc0496a044100c40570000203012061050740570000203012045a9075a870000269c12044100740570000c0201204464040057000020301204553060057000ed008290301204005700002030122d0550740570002903012044570c40570000c048dd2441d0c40570000203012045a6074057000020a40c0481801416700002030110401d6940470000c0e00804811060057000020303804811350057000940080c04810074047
  | 7, 1, 11 => 0x9b030790401d20005700194158020301204418700002030a84b41007405700002048626b4100740570000203012044106b005700002030121041820005700002220110401d17c0f700002030120441d6ac05700002030122601d200057000560080c0481007416700002048110b81d0a0057000110401d17c280c40570000c0484c0401d0c405700002030123742f0400570000203012045aa074057000560081204418074287
  | 7, 1, 12 => 0x203012045215b405700002030120441d6c4057000020a40c048110b805700029030110405f0c405700002030120801d01416700002030113501d17c0570005600829030120441870000260c6e044100740570000203012045531540570000c048d50401d0c405700002030120441c08805700002030120749c200057000022f812045b0074057000020a40c0481123405700002030126bc1d6b805700002030380442217c057
  | 7, 1, 13 => 0x2030125e811040057000022a80c048110400570000203012074e1014167000ed0080c048180740570080c048100742603c16800002030120401d6d40570000c0e012044180c40570000209c120401d2000570000203012044106d00570080c0481807405098168000020a40c048110405c7000026cc0c0482f040057000020301204080014b97001b203038048110400570000203038048112b40570000c048110401d160057
  | 7, 1, 14 => 0xc048110415607426700002030112b41d17c0570009b1e4110401d0a0057000ed158020303804810700002030121041001416700002030380482e01416700012044640881d0c4057000020a40c048100141770000204811104180a0057000560080c048de0401d700002031b70481104005700002048112601d0a00570000c02012044100142a70000c1448a0441007404700002048110881d015b67000020301204422540057
  | 7, 1, 15 => 0x20a40c048112600570000203012045bd07405700002048110881d015bc700002048110881d3980570015503008048110400570000203012044106ec05700002030110601d6e80570000c054120441d15c05700002030126e41104005700002048110749c0a00570000c054380481104005700002031b804811040057000020307904455074057000ed1580203012074577000023c429048640400570006f0300804811040057
  | 7, 2, 0 => 0x20301204410704057000122285a04410074057000020a40c0481127005703079044100740509804800002030122441d70005700002030120bc104f00570000003008048111b4056000b6030120401d0981670009b0a40c1e411040057000560080c04811074e170000c044180745f0c4057000020481104028014b97001bf048110401d0a005700002030120442255c0570000203012045be0740570000203038048113c0057
  | 7, 2, 1 => 0xc02012044a004005700002030120456208805700002030120401d7100570000c020120449a04005700002030120413c014167000ed15802030100745f7000020302e0745f0141670006f1b8110401d0c4057000560080c04811104107001c30301204485074057000025540c048111b4057000000080c0482f088056000020301204410524057000027080c04811040057000560080c0482f0400570000203012074e6014167
  | 7, 2, 2 => 0xc048110401d72405700002048620601d0a0057001940080c04811088057000023c4121901807405700002030120441d72005700002031c704410074057000020481154c220140f700002031c60481104005700002030790449007405700002030113c01d17c057000020a4270481104005700002048110881d0a0057000020a40c049180400570000203012044107140570000225c12045530880570000c054110401d17c057
  | 7, 2, 3 => 0x56030120401d200317000020a40c048620600570000203012045cb0740570000203012044413840570009b03079044180740570000203038048111100570000c0488a04410074057001ca0080c04811040057000560080c048110413c7000020306c044220740570000c1e8110601d0c40570015503012044100c405700002030120401d06c1670000c0209e048110400570000c0201204410014047000560080c04811074e67
  | 7, 2, 4 => 0x29030120bc100c405700002220120401d03c1670000203012045cf04005700002030380481112c057000560080c048620401d7000120401d0a031014167000027380c04811040057000020301204418014b970000203012045cd074057000025540c048780400570000203012044107300570000c02012044100600570080c0481104005098b980000203012044101fc0570000c0e008048111b4057000021bc0c04878040057
  | 7, 2, 5 => 0x27500c04811040057000290301204031014167001b203012044105b405700002030123501d01416700002030111101d17c0570000203012040f805005700002048dd1d89107405700002048760441007405700002030120441074c0570009b03008048110400570000c0488a35410074057000020303804822014167001d2048110401d74405700002030100e41d0141670000209c120441807405700002048110401d740057
  | 7, 2, 6 => 0x560080c044100e41d70000c048111f41d0c405700002030110744b17c0570000203012044220b005700002048101a41d0a005700056048110401d0a03170000275c12044100740570080c048620601d0142680000204811041a90740f700002031d6048110400570000203012045d50740570000c0481154c100c4057000023d40c048110400570000203012044f7074057000021cc120401d0a005700002030110601d015267
  | 7, 2, 7 => 0x20301218841040057000020303804859040057000020a40c048101a4057000560a40c04811040317000560080c048113501d7001db048110401d7680570000c764080481104005700002030220745f014167001941580c04811040317000020a40c1cc12040057000560080c0e0120442270000203012045d807405700002030121881d384057000b2094120447d0740570000c0e0120446d0c4057000020a40c04811298057
  | 7, 2, 8 => 0xed030120401d0c40570000c0481807431014167000020301204410075e4700002048110881d78c05700002030450441007421700002031d9048111b405700002048660401d0a005700002048117881d0a00570000c020120441017c057001e1030120441007405700002031e00481104005700002031df0441807405700002049de0441007405700002030127741807405700002030117701d17c05700002030122b41d014167
  | 7, 2, 9 => 0x2030120441079c057000022f8120401d2000570000203073048180740570000c054120401d014167000020301254c22200057000560080c048112b41d7000020a40c0486604005700002030120440607405700002030124e857200057000000080c048110405060000c020120441001468700002798120441007405700002031e504410074057000022c40c0481020005700002030120881d0148c7000560080c044220745f7
  | 7, 2, 10 => 0x80c1e411040550740580000c1e4116001807405700002048110401d7ac057000940080c0482207405700002030104e88017c0570000c1e808048110400570000c0201204410174057000020a40c048112ac0570000c048110b81d0c40570000c194120401d2000570000203012045ea07405700002030120606907405700056030120441807431700002030123c01d014167001e90080c048112801d700002030127a010074167
  | 7, 2, 11 => 0xc048111ac35074057000020301204410074217000027c412044100740570000203012248110400570009b030110401d7c005700002048112582207405700002030120441d7bc057000560080c048117b810700002030460401d20005700002031ed04410074057000022a0121d8100740570005603015048110401d700002030120454b0400570000203012045ec074057000022c412044100a0057000560080c0482e074167
  | 7, 2, 12 => 0x2048117dc1d0a00570000c02012045800400570000203012041f6200057001f50301204410074267000f1048640401d0c40570000203012045f40740570000203012044107cc0570000c02012044101b4057000020301219818074057000020481154c220a005700002030380481119c057000021445a04410074047000020303804811040507001c303012045f2074057000020318904811040057000560080c048113c01d7
  | 7, 2, 13 => 0x203012044107f40570000c04811104180c405700002030120441c15c0570000203012045fc0740570000203012188850740570000c048112601d0c4057001fb0301204410074057000b60080c0482f04005700065048110401d0a00570000203012044107e8057000027e41204410074057000020301213c1d2000570000203012045f807405700002030120bc1008805700002030380445717c0570000203038048111ac057
  | 7, 2, 14 => 0x20304d044220740570000208c0c048102000570000c048100d41d2000570000c0481104031014b9700002118110401d0a0057000020301204545074057030121e410074050981680000203012188910740570000204811040e8074057000290306504811040057001ff030120441007405700056009fe030120441070000c048110749c0c4057000021bd361b811040057000020a4be0481104005700002030121101d014167
  | 7, 2, 15 => 0x20301204587040057000f10300804811040057000020481113c1d0a0057000022c40c04811060057000020a40c11811040057000560080c048111101d700002030450441007405700002048110401d80805700002030120441d8046870000203012044d104005700002030110701017c05700027048110401d0c40570000203012044fe07405700002030120744b01416700002032000441d27005700002030111ac1d17c057
  | 7, 3, 0 => 0xc048620601d0c405700002048110bc100a0057000020a40c0481113c057000560080c048110744b7000020a40c0444717c057000022f81204418074057000028100c04811040057000020485a04410074057000020305135410074047000020481025869074057000b2094120442207405700002030120441d80c0570000203012374100741b700002030740481020005700002030123b01007416700002030120444e074057
  | 7, 3, 1 => 0x2903012044100d405700002048118181d0a00570000c04811089600c4057000020a40c0490c04016700002030120441907405700002048118141d0a0057000020301256010074057000000080c0482f15c056000020a40c048113180570000208c12044100a005700012044100d41d0a00570000c1941204418074057000560080c04822074167000020490c0401d0a0167000025549e04811040057000020315c04810074057
  | 7, 3, 2 => 0xc1cc120401d0c405700002030120420b200057000022a09a0401d0a00570000203012044105a4057000020306c0441d15c05700002030381b011040057000020301228069074687000000080c0bc1017c05600002828120441d3980570000c8241204410074057000020304504608074057001940080c0481115c057000021d012044100a0057000020304604418074057000020485a3541007405700002030120441081c057
  | 7, 3, 3 => 0x560080c048104e88070005684002030120401d7000020301283c1807405700002030120442f06005700002030120460e0740570000203012044105c0057000022f81204490074057000020a40c2a09a04005700002030120441d8340570000c048101a41d0c4057001940080c0441017c05700002030080481108805700002030124fc1108805700002030111541d0140470000203012044100160c70008805412044100740f7
  | 7, 3, 4 => 0x25540c0481111c0570000203012041f60148c700002030120457d15c05700002858110401d8540570000c048118501d0c4057000021bc6e0444e0740570000c0481184c1d0c4057000560080c4b8120401d70000203012046120880570000c3d008048110400570000208c0c048110600570000c048110d4180740570000203038048570141670000c1941204490074057000020301243018074167000020321104811040057
  | 7, 3, 5 => 0x20481186c220740570000c048110401d86805700002030121ac1d014167000560080c0e01204457700002030380405f01416700002030120461907405700002030740481106005700002030a82541007405700002030120442c15c05700002860120441007405700000008120440607405600002030120460807405700002030731e4180740570000c048660401d0c4057000020301204617074057000020a412040800a0057
  | 7, 3, 6 => 0xc5dc12044100742670000c0488a04422074057000020301204410884057000020303801c1001416700002030120462007405700002030110601d17c05700002030a826818074057000020303804811154057000025540c0481113805787c02030120881d01416800002030120461e0740570000c048110421d0c40570000203012040805b40570000c048110401d87026700002030120447d074217000020301d15c5f014167
  | 7, 3, 7 => 0x203012074570148c7000560080c0441d15c5f7000020a40c04847014167000560080c048111ac1d70000203038048100148c7000560080c0e0110405f700002030120401d890057000020492a0401d014167000024dc0c0482f04005700086008120449607405700002030110601d01623700002030250482f04005700002030110402c17c05700002048110401d8880570000203012189f2074057000020a40c0482f11c057
  | 7, 3, 8 => 0x2048118942207405700002048760442207405700002048110416d0a0057000020301235410074047000b22c42504811040057000b103012044100c40570000203012044100142a7000860080c0482f0400570000203012045a907468700002030111541d17c0570000203012045cf0880570000209c12044f70740570000204818074800a0057000020496c19010074057000560080c04811070107000022200c04811040b97
  | 7, 3, 9 => 0xbe048110401d0c405700002030110401d8a005700002030100745f0148c700056008290301204447700002030450447d07405700002031d6048110880570000c0481154c220c4057000020a40c048182000570000203012044223e00570000c048110d41d01468700002030380481124c057000020301189c1d17c05700002049ad04418074057000480a40c0481104005700002048640401d898057000020303804811240057
  | 7, 3, 10 => 0x225c380481108805700002030112401d17c057000020e0120441025805700002030120441d8ac05700002030122d010074057000020481106077074057000b2008290481108805700002030a8268900740570022a030790441007405700002030520441007405700002030120441d8a405700012044100d4960740570015415802048110881d7000940080c0481d15c057000940080c0e01204005700002048116a4220740f7
  | 7, 3, 11 => 0x20a412044180a0057002310080c04418074057000b6030120446b07426700002032301341104005700002030120462f088057000940080c0401d17c05700002048110401d8b8057001940080c04810014167000020322d048100740570000c02012044100141670000203136048110880570000c118110401d0c4057000020e012044220140f7000020322c04410074057000020301124c1d17c05700002048112581d15c057
  | 7, 3, 12 => 0xc04811280350746870000203012044185b40570000203237044180740570000225c110881d17c05700002044102581d17c0570000c0481113c1d0c40570000203012074e1200057000022a012190220740570000203012044100163670080c1e4110881d014048000020306c0401d01416700235030120441d8d005700002030120441d8cc0570000015802030120bc10600002032320441007405700002030120bc1015c057
  | 7, 3, 13 => 0xc04a3b04410074267000028e81204410074057000020304d0441d15c05700002030380481128068700027048110401d0142670000246c0c048110400570000203038134110400570000203239048110400570080c1e4110881807405800002030121041020005700002044220745f0140f700002030120447d074057000000080c048780400560000203012044106440570000003012044101fc056000020301204238200057
  | 7, 3, 14 => 0x20301204410098b970080c1e411088550740580000203012074e620005700002030120464107405700002030120464007405700002030128fc10074057000b6030120401d2002670000c048118f81d0c40570023d0080c048110400570002303012044100c4057000020a40c2fc11040057000020323c044100740570000c0490c0401d0c4167000560080c1b0110401d700002048de0401d0a00570000c048110bc100c4057
  | 7, 3, 15 => 0x203012910104f005700002030120442207421700002030112801d17c6870000209c120441007426700002030120402c014167000020301290c1104005700002030125fc1d014167000025546f1b811040057000b2094120441d15c057000ed0080c048100740570000203012040804f0057000029080c04811040057000b209438048110400570000204811074e10a00570000203012044d6074057000020a40c048de040057
  | 7, 4, 0 => 0x20303804878040057000020a40c0481138405700002030120464a0740570000c0e012044101fc057000560080c0481d15c16700015048110401d0140f70015400a49048110401d7000020481007428010167000560080c0e012040167000029200c048110400570000204811104100a005700002030510482f0400570000291c12190100740570000c918110401d0c40570000c1d012044100c4057000029146e04410074057
  | 7, 4, 1 => 0x2048110881d0165070000c93c0804811040057000b2094110401d17c057000b6048110401d0a0267000020304d0464e0740570000203012044100164d700002030120401d2001b7001fb030120442207405700002030112b41d930057000020301204447014b970000c2a09a0401d0c405700002030121541d01416700002030110401d92c0570000203053048110400570000203012044224e8057000020481119153088057
  | 7, 4, 2 => 0x2031c6118110400570003c0080c144110401d70000203012378180740570000205412044100740f700002030120401d27c167000560080c0401d17c167000c0094120441007405700002030381e4110600570000203252044100740570000203012074579440570000204811074e60a0057000029141204422074057000560080c048110402c7000020481104006074057000020a40c048100101670000c04811580570c4057
  | 7, 4, 3 => 0x2220120401d2000f7000020e012044980a0057000020301204410958057002550301204410074057000020a40c0481139805700002030120758b014167000560080c048111541d7000029500c04811040057000020301104253074057000120401d200280c405700002030741e411060057000b203079044180740570000203051044220740470000203011041ac17c057000b60a40c0481104026700025048110401d0980f7
  | 7, 4, 4 => 0x2048110401d0a01b700002030123501d20005700002030124fc1115c057000020301296c10074057000020301224c1d01416700002048620401d0a005700002030122401d0141670025a03008048110400570000296412044100740570000203038044ad17c0570000203045044220740570000c044105805f0c405700002030380482220005700002030100e41d200057000020301204410960057000020301295c10074057
  | 7, 4, 5 => 0x2030120465e074057000020481197422074057000020a40c0486204005700002030120bc100140f7000020485a0442207405700002030120601d010167000b203008048110400570000c02012044105b4057000020325c048110400570000225c0c0482f040057000560080c048100748c70080c04810074260101680000c228110401d0140470005600985030120401d70002903012040800c405700002030080481115c057
  | 7, 4, 6 => 0x20313f0441017c057000b60301204418074267000560080c0481124c1d70000225c120881d01416700002048102581d0141670000c6fc1204410074057000560080c048112401d70000203012188a007405700002030220748017c0570000225c120441d12c05700002030120402c01016700002044980745f0a0057000020a40c048110401b700002030120465f07405700023030121e41104005700002030120441d270057
  | 7, 4, 7 => 0x3c0080c044180740570000203012044184f00570009415802030120401d7000560080c04a600441070000209c120441007405700002030122b41d200057000020e012044220a005700002030120444115405700002048220740503c16700002030120457d39805700002044100e41d0a00570005664802030120441070000203011074e127005700002030120446d5b405700002030080441017c05700002048110744b0140f7
  | 7, 4, 8 => 0x5600812044102581d70000c049800401d994057000029901204410074057000020306c044850740570000298c1204422074057000020a40c044100e40570021f03012044850740570000203262048110400570000c04818074800c4057000020a488048110400f70000203012044220140a70000203012046610740570002904811040280c405700195158020301204410700002030126641d01416700002048113501d0a0057
  | 7, 4, 9 => 0x2030a80482e074057008230301204410014b9800002030125a8110880570005600812044220740f7000029a4120441007405700002030110405f714057000020a40c048113500570000c0488a0441d15c0570000c048110416d0c40570000c0e0122281104005700002030110641d0142670000203012044100166870000299c12044100740570005600897048110881d70000c048e004410074057000029980c04811040b97
  | 7, 4, 10 => 0x2048119ac1d0a005700002030123542207405700002048112b41d0a005700002030121c41104005700002030123c01d200057001c3030790441807405700002048110401d42c05700002030122801d058687000020304d0401d0141670000203012045590400570000c054120401d20005700002030a80e01106005700002044220745f0a00570000203012130220740570000203012044180741b700002030129a810074057
  | 7, 4, 11 => 0xb2094120401d0141670000222012044180740f70013103065048100740570000203012044f815c057000020a40c048112b40570001204418074280c405700002048760441d15c0570000c228110401d17c05700002030120466c040057000020e0121d81104005700002030121885507405787c0203012044550740580000250c12044550740570000c0201237411040057000020301204422580057000020a40c0442217c057
  | 7, 4, 12 => 0xed650560080c04810700002030120441001670700002030120466f0740570000c048112141d0149f7000020307304810074057000020301208a6e0740570021f030120466d07405700015048110401d0a00570000203012075ab0141670002903012044180c4057000ed1580204810074287000020482e074280141670000203012044102e404700002030111ac19074057000560080c134110401d700002030110e418074057
  | 7, 4, 13 => 0x80c048790401d0148380000203012044900741b700002030121101d20005700029030150481104005700002030121889007405700131030126002207405700002030120441d9c8057000ed158020a40c048107000020a40c0482e0141670000c04810580310141670000c118110401d014267000562c825048110401d70000203011040f817c05700002030120441007671700002048113c01d0a0057000021d8110401d17c057
  | 7, 4, 14 => 0x203012045e207405700002030110601d9d405700002048980742801416700002032740441007405700002030120744b200057000021bc6e044220740570000203012046140740570000c0481113c1d0142670000c09c1204410074267000b209412378100740570000203012046130740570000c048110401d9cc0570000c048de0401d0c4057000020a40c048113c005700002030790601d01416700002031360481115c057
  | 7, 4, 15 => 0x560080c1e4110601d70000003008048110880560000222012044930740f700002030080481001416700002031360441017c05700056030080481104005700002048110744b3980570000c04811074e10c405700002030380481132c057000020a4c00481104005700002030ad0745f014167002770080c048110401d7000560301204410580317001310080c0482f0400570000c04811042760c4057000020496c19022074057
  | 7, 5, 0 => 0x2030520442207405700056008120449807428700002030120401d9ec0570027a030120441007405700002030110e41d01468700002030110401d9e405700002030120bc100a00570000c05412044180740570000203012042782000570000c0481007431010167000025540c04811088057000ed15802030120601d700002048111101d0a00570000c04811104100c4057000230301204410014267000020301204410874057
  | 7, 5, 1 => 0x204822074280141670000c04811074e60c405700002030380481104021700002030120601d014347000020a40c048109f005700002044102583907405700002030122d02207405700002048110744b0a0057000560080c02012044107000020a40c04811110057000560080c0493f044107000560080c044ad0745f7000020303804811338057000560080c04822074807000000080c0481016c0560000c05412044100740f7
  | 7, 5, 2 => 0x20301204410028167000020a40c0481112c05700002032800481104005700002030110601d010167000029fc0c0481104005700002048110b80607405700002030123749007405700002030120401d9f8057000020a40c0482f0880570000c048110413c0c40570080c048110881d014a98000029f46e0441007405700002030120bc100c40570000203012044bc07468700002030120440d07405700002030120441d15c217
  | 7, 5, 3 => 0xaf0080c04811040057000022f812044100740570000246c27048110400570000c0488a0401d01416700002030120442f11c05700002a100c04811040057000020a40c0482201416700002168110401d0140470000203079044410600570000c0e008048110880570000230012044100740f70000203283044100740570000ca08120441007405700002030120bc10214057002810080c0482f04005700002030120453a15c057
  | 7, 5, 4 => 0x2030110413a17c05700002a20120441007405700194158020301204422700002030120468707405700002030117d01d17c057000022204d044100740f7000020301204410a180570000c19412044100740570000203123048110400570000c048110401d0c41b70000208c0c0481111c05700002030120468507405700056008120442207428700002030110401d17c21700002030a1048110400570000c048620401d0c4057
  | 7, 5, 5 => 0x2030460441007405700002030380485720005700002048760401d0141670000203038114110400570005603012228110401d70000c1e4110401d014b57001ca1580203012044107000560082903012044227000020a40c04a8a0400570000203012046890740570000c05412044930740570000c364380481104005700002030510441d15c0470000c0487937810074057000020303814411040047000020301128039074687
  | 7, 5, 6 => 0x20307918818074057000ed0080c0482207405700002030120413b200057000020328e044180740570000c0e012044220c405700002048104e8800a00570000c044100e41d0c4057000021b8110401da340570000203038048111380570000c048110401da328b700088048110401d0c40f70000203012044b70400570000203012040f80141670080c0482207405098168000000080c0481005005600002030450441d15c057
  | 7, 5, 7 => 0x20301104293074057000020301204692074057000560080c04811040f87000020323004811040057000020301d15c8017c05700002030121ac1d20005700002030380408017c05700056008121d8110401d70000203291048110401d70000c04811042900c405700002030120444f074057000020485a0441d15c0570000c048113501d0c4057000020e012168110400570000203012044107d805700002030120468f074057
  | 7, 5, 8 => 0x2168110401d17c057000020324f048110400a70000203012046950740570000203012040052e417700002030121e42f04005700002030120453e0740570000c04811040350740570080c1e4110601d0140f8000020e012044570a00570000203136048100141670000c044220745f0c4057000025540c048112ac0570000203012044220164d7000020301283c1007405700002030111381d17c0570000ca50110601d0c4057
  | 7, 5, 9 => 0x560080c4d81204410700002030380484c0400570000247c0c048110400570000c0544d0441007405700002030120441da5c05700002030120460607405700002030120181d014167000020a40c048472000570000203038048dd244057000020a40c048113fc0570000203012044570140a70080c1e410074050101680000203012046050740570000c048112b41d0c4057000020301204696074057000020303804418014047
  | 7, 5, 10 => 0x204a9a0442207405700002048111541d0140f7000020301204699074057000020a40c048110405070000204811070100a0057000023c4121902207405700002032980441807405700002030110401d5e223700002030120613a200057000020441d15c5f0a005700002030121301d15c057000560080c780120441070000c1cc126001007405700002048111ac1d0a005700002030125a81115c057000020e0110405f0a0057
  | 7, 5, 11 => 0xc048113c01d0c405700002030120401d4981670000c048110603a0740570009b030790442207405700002030120456015c057000020a40c0445717c05700002030dd2441d17c057000020329c04410074057000020a40c048111ac05700002030123541d15c0570000203012044100769b70000203038048d5040057000022200c0482f040057000ed1580c0481007431700002030110405f0140a70000c0482e07431014167
  | 7, 5, 12 => 0x2030d50401d17c0570000209c1204422074057000020301204410a80057002310080ca7c110401d700002030120464e0740570000c048dd044350740570000009c120441007426600002030120401d084167000020301204422014b97000b60300804811040057000020329e04410074057000020a412044470a0057000020304c0401d17c0570000c0201204410088057000020316a0441017c0570029d0301204410074057
  | 7, 5, 13 => 0xca8c3804811040057001310303804980040057000020306c0401d20005700002030120441082c0570000203012046a20400570000203012040800156b7000021b8110401d014cc700002049ad04410074057000020301229010074057000020481124c1d0140f7000020e01204464088057002a10301204410074057001940080c0481020005700002030110416017c0570000c020120441020005700002030124302f040057
  | 7, 5, 14 => 0x20481104077074057000560080c048110413a70000c048111101d0c40570000005412044100740f60000c0488a044d40740570000c0481104031016a5700002030121b82f0400570000c0201f0481104005700002030120441c06005700000008120bc100a005600002030a80482f0400570000c0481007431a90057000025040c0481106005700002030380441817c057000020a40c04a4404005700131030126001d15c057
  | 7, 5, 15 => 0x2032a8048110400570000203012a7c100741670019400812044100a005700131031800401d17c05700002030450401d0141670000203012046a707405700002032a604410074057000560080c048117f01d7000020301237810074217000021bc6e0441d15c0570009b030731e410074057000020301251c18074057000021bc381b81104005700002044640881d17c05700002030510401d01016700002030070482e074057
  | 7, 6, 0 => 0x22f879044100740570000203012044a0074a77000020301204410ab40570000c048110401dab00570000c0482207431014167000021b0110401d0a0057000020a40c04aab04005700002030121381d01416700000030080481115c0560000267c0c04811040057002aa03079044100740570000222012044103e00f70000c048110744b0c405700002048760448507405700002030120466c088057000020309a0401daa4057
  | 7, 6, 1 => 0x20301204410ad40570000c04ab404410074057000020301204410acc057000020a40c1b011040057000560080c0e0120408070000203011ac818074057000020300704410074047000020301204410ac405700002032b00481104005700002030120402c2000570000c04811042af0c4057000020485a0401d014167000020301204410ab8057000025540c0481115c057000020307a0e011060057000ed0080c04810074167
  | 7, 6, 2 => 0x20e0120402801416700002030120886907405700056030120442207431700002030121541d200057000560080c048111381d700000030080441017c05600002030120bc10014267000020306c044a007405700002030120401d5e0167008791b8110401d0140f80000c04811ae01dadc05700002030730482207405700002134110401d0140f7000560080c0481d15c8070000cad81204410074057000560080c114110401d7
  | 7, 6, 3 => 0x1310080c048100741b70000209c1219810074057000020301204005028167000020485a046b9074057000020301807405010167000020301204418015657000020a40c0482f15c0570000203012045620600570005600812168110401d7000025540c0441017c057000020304537810074057000020a40c04811438057000000080c0482f060056000020481d15c280141670000c194121901007405700002030120457b074057
  | 7, 6, 4 => 0x2030120401d084e3700002030120456215405700056008120441d15c287000020301219822074057000020401d17c280141670000203012ae82f040057000560083804811040287001940080c04811060057008121e4110881d0140f800002030120455315c05700002048110402c0a00570008603038048112140570000203012074e15a0057000020a40c048570141670000c0e0080481115c057000560080c0401d2005f7
  | 7, 6, 5 => 0x560080c048dd2441d70000c0e0080441017c0570000203012af01007405700025048110401d014217000560080c048110400a7000020303804811040e4700194158020301204457700002048111541d0a0057000560080c04418074047000020301224c1d20005700002030122401d200057000020a40c0bc1017c057000020301204410aec0570000203038048111f4057000020306c044180740570000c048104e8800c4057
  | 7, 6, 6 => 0x204810074280148c700056008110401d17c287000560080c0484c0401d70000203012044474f0057000560080c0496a0441070080c0e01204005098168000020a40c0481115405700002af4120441007405700002970be0481104005700086030112141d17c0570000c020120441c040057000020301154c1017c0570000203012046b9074057000020301204160014167000560082903012044577000020a40c0405f014167
  | 7, 6, 7 => 0x2048111901d12c057000560080c048d50401d700000008120181d01416600002094120441007421700002030120441c1b4057000ed0080c0481d15c0570019415802030110405f70000203012af8100740570000225c120881d20005700002048102581d20005700002030380446d17c057000ed0080c0e0120400570000c0e012044570c405700002030111f41d17c057000020303804818014167000020301204420074057
  | 7, 6, 8 => 0x203012046c107405700002030120441d384057000022c40c04811088057000020481124c1d0a005700002032c0044180740570000c0940804811040057000481bc0c0481104005700002048112401d0a0057000560080c04811041607000020a40c048100148c70005600829030110405f7000000080c048100141760000203012044109d8057000020301204410076bf70000203012046862700570000204822074800140f7
  | 7, 6, 9 => 0x203038048110b80570000c0e0110405f0c405700094008120401d0a00570010100888048110401d700002030460465f074057000560080c0e0120441870000203012044108e00570000203011104180140470000c02012044f3040057001551200c0481104005700002032c4048110400570000203012044180b00570000203012b0c2f0400570000203012044a00749f700002030110401db08057000021200c04811040057
  | 7, 6, 10 => 0x20301204410076c7700002032c00445507405700002030100745fb180570000c17808048110400570000c04811070100c4057000020301203418074057000022f81204422074057000860300804811040057000020a40c0481124c057000020301204410076c57000ed0080c0401d17c0570000c0441d15c5f0c4057000020a40c048112400570000203038048113bc0570000c048111ac1d0c405700002030180745f014167
  | 7, 6, 11 => 0x564c40c049800401d700002030120441d398057000021bc0c0482f04005700002030110401db24057000020323b04410074047000560080c048118781d700002032c80481104005700002030110601d27005700002030122801d200687000940082903012040057000021bc6e0401d014167000020304d0401d2000570000209c46044100740570005600812044640881d70000c19412044220740570000c048111ac85074057
  | 7, 6, 12 => 0x23c4121901d15c0570000209c120444f074057000023c438048640400570000203046044220740570000003008048100141660000225c2904811088057000020a4120441025805700002030110b81d17c057000025540c0482f04005700002030120441db2c0570002903012044470c405700002030120601d0148c7000560080c044180745f70000203051044d4074047000029980c0482f04005700002b286e04410074057
  | 7, 6, 13 => 0x255030110401d17c057000000080c044190740560000203038048112700570000203012188100740570009b030790441d15c05700002030110401db340570009b030381e411040057000020319b0441007404700002030620601d014047000560086f1b8110401d700002030120401db30167000020307a0601d014167000020303804811260057000025540c04810014167000b2094120401d200057000020a412044220140f7
  | 7, 6, 14 => 0x20312d04418074057000023c4640401d17c057000940080c0481807405700002b481204422074057000001580c020120441060000203012046d107405700002030120441db400570009b030741e4110400570000c020120441015c05700002048112801d0a068700002134110401d0a0057000020485a044d40740570000cb3c790441007405700002030120bca00400570000203012044100741b700002032ce04410074057
  | 7, 6, 15 => 0x209c120441d15c05700002030124302207416700002030112601d17c0570000c1cc65048100740570000209c3804811040057000560080c1e8110601d700056009550301204410700002030120442f088057b500203012044550740580000c04810580800c40570000203012b4c1007405700000030120bc100c4056000020301108a93074057000020301204457014b97000020e0f604811040057001c30307904410074057
  | 7, 7, 0 => 0xc04ad70401db5805700002030110749c17c05700002030119781d17c057001f5094120441007405700002031a31b0110400570000c0e0080481001416700002030790601d2000570081204422074050980f80000204811258180740570000208c0c0481108805700002030111041817c0570000c048110d422074057000020301204410b5405700002030120bc10014047000020a40c04811280687000020a40c13411040057
  | 7, 7, 1 => 0xc1b0110401d0c4057000b20a425048110400570000203038048620600570000222012130100740f70000203012044d40740570000204898074800a005700056008120401d0a016700002030120bc1006005700002030110405f014b970019403012044100c40570000c048112141db6c05700002032da04410074057002d90080c04811b601d700086030122141d014167000020301104039074057000020301254c10014167
  | 7, 7, 2 => 0x9b0080c0482f0400570005600829030120401670001204410580280c40570005603038020120441070023115802030110601d700002048110401db7005700002030080481020005700194158020301204016787c0c04879044220740580000209c110401d17c05700002030380486d01416700002030ad0748017c05700002030121f41d0141670005600829030120bc10700002030112f018074047000020307404811088057
  | 7, 7, 3 => 0x80c048110881d016e1800002048110401db800570015108c0c0481104005700002032df114110400570000203012354d4074057000021e4110601d0a00570000c1e4110401db78057000020304d04418074057000020307a044410600570000c0205104811040057000020301204410b74057000020a40c04878040057000562180c048112141d7000560080c0481154c10700002032940441807405700002030a826822074057
  | 7, 7, 4 => 0x204822074800a0057000020a40c1e411060057000023c8380481104005700002030120466b074057000b2048110401d428057000020304619810074057002e403012044850740570000c0481d15c3101416700002048110401db8c0f70000203012044ad074057000560080c0e0120446d7000020301204410b8805700002030123581d0141670000c0e0120403101416700002030620601d17c057000560080c048111f41d7
  | 7, 7, 5 => 0x2030121984f0740570000c048110402c0c405700002030730481d15c05700002030dd0443907405700002030730e01204005700002048110881d634057000560080c04a3f0401d70000202012044100a005700002030123787d074057000b2094120441807405700002030120441db980570000c048100d469074057000020493f044100a005700002044ad0745f0a005700002031090481104005700002030120441db94057
  | 7, 7, 6 => 0xc0488a0401d200057000020a40c044ad17c05700002030121a41d15c05700002030731d01204005700056030120441d15c3170000c0401d17c3101416700002030120bc1017c057000020a40c04822200057000560080c048180741670000203038048101a405700056030380481104031700002030125b2e907405700002048112581d014687000020a412044980a00570000203012046e8074057000020481007428b9c057
  | 7, 7, 7 => 0x2030730401d17c0570000c054121301007405700002030113b0180740570000c04811061600c405700002030120bc10014687000020307a188180740570000203012044f007405700002048110401dbb00570000c048111541d0c40570000c334080481104005700002030110401dbac0570000203012046ea0740570000203012045ee0400570000c054120441007405700002048100181d01416700002048626b418074057
  | 7, 7, 8 => 0xc04810074310148c700002048110401dbc405700056030110401d17c3170000204811260220740570000203012044186d005700002030120441dbc0057000020304d04493074057002ef030120441007405700002032df0481104005700002030120401d01434700002032ee0481c040057000970300804811040057000020301204410076ed7000652f8120441007405700002030119bc1d17c0570000c0941204410074217
  | 7, 7, 9 => 0x20307a0482f040057000020a412044220a0057000020301204410016f570000203012040f82000570000203038048113f405700002032f40441007405700002048760401d200057002f3030110401d6e805700002030120441dbc805700002030120601d6d405700002030121981d15c057000560080c048110b81d70000203038048660400570000c02012044100140f700002030790441d38405700002030101a41d17c057
  | 7, 7, 10 => 0x203012044225b405700002030080481106005700002030120bc10014b970000c04911044100740570000c0481124c1d0c40570080c02012044100140a80009b030790401d01416700002030124fc110600570000203012045b00740570000c048112401d0c40570000203012104180141670000203038048112ac05700012228110401d0a0057000027f80c0481104005700002030790401d01016700002030122601d014167
  | 7, 7, 11 => 0x209c120401d014167000020301204410be8057000560080c048112601d7002f90080c048110401d70000203012044440740570000203012040052e416700094030120401d0c405700056008f1048640401d70002903012228110400570000203012046f807405700002032f704410074057000020301204410016a5700002030660401d17c0570000203012046f607405700002048112809607468700002030120749c014167
  | 7, 7, 12 => 0x1204422074310140f700002030120441d12c05700002bf81204422074057000560080c048110749c7000022c40c0481115c0570000204811040f80a0057000020313604811bf405700002030120b81d0101670000203011040190740570000c048110401dbf005700097048110881d0c40570005626c0c1e4110401d700012044102581d0c4057000560080c0481110418700002031360481020005700002032fb04811040057
  | 7, 7, 13 => 0x5600827048110401d70000204876044a0074057000022f8120441d15c057000020301204410abc05700002030120441dc0f02700002c040c048110400570000203079044100741b7000022f838048110400570000c04811041150740570000203079188100740570000c048e00401d014167000020a4121d811040057000560080c04811040b970080c048110881d01700800002030460444f07405700086030120441dbfc057
  | 7, 7, 14 => 0x204811190550740570000203012190100741b7000860301204435074057000020301204410c1405700002030120401d2d416700002030120468615c057000022c40c0441017c0570000c0488a044180740570000203012044109e00570000c194120441d15c0570000203012044c80740570000ca50110401dc100570000cbb8080481104005700002030fb048110400570000c19438048110400570000203012045dc074057
  | 7, 7, 15 => 0xc194110401d17c05700025048110401dc1c0570000c2a06526810074057000560080c048620601d700002030460441d15c057000022f8110401d17c057000020301204410c18057000020303811811040057001a203012044100c4057000020301154c2217c0570000c048112801d0c4687000022a0be268100740570000c134110401d0c4057000023c40c0482f04005700002030120401d014837000024d812044100a0057
  | 7, 8, 0 => 0x56030120401d0c416700002048117a81d0a005700002030110401dc34057002100080c04810074057000aa030080481104005700002030120470c07405700002030380481113c05700002048110401dc2db670000203012044183e00570000203012c2811040057000020306e0401d01016700002030120401d20021700002048760441807405700002030120441874c05700309c200c048110401d7000020301237822074057
  | 7, 8, 1 => 0xc0e01204410c3805700002030110601d7c0057
  | 8, 0, 0 => 0x80c048111ac1d015c0000002030380441017c0570000203012044103c01d016000008f10301204418074058000022c40c094120441001600026c0c048110401d0c405800002030120b8100740505a00000002030380481115c057000020301204410075e30160000080c048110426d0740580000203012374112141d0160000080c14412044220740580000203012046b80401d0160000080c048110401da300580000c0481104018074310160000080c044100748017c058
  | 8, 0, 1 => 0x203012044101101d0160000301204410074310146880000203012044220740503e000000020a40c0481111c05700002048110401d0a1da0160000089703012044220740580000203012044102581d01600003012044100745f0c40580000203012c3c110401d0160000080c048110401d6e80580000203012228110401d0160000080c048110401dadc0580000203200048110745701600087c020301204422074058000000080c0481107010015c0000002030110745717c057
  | 8, 0, 2 => 0x203012c44110401d016000b640203012044100740580000203012044107c81d01600026c0c0487904410074058000020301204410076e3016000000000080c0482f0400560000c1e81204410074310160002d802030120401d0141680000203012040220740505a000544020a40c04811040058000020301204410b601d0160000080c048110401d12c058000020303804811070100160000080c04811041560740580000203310048110401d016000008880301213010074058
  | 8, 0, 3 => 0x203025044100745f0160001580203012044100748080000203012044100740549a00021802030120441d15c05800002030120441007665016000218020303804811040058000000080c1b0110401d015c0003012045800401d0c4058000562d80203012044100760002c80c0941204410074058000560080c0481104022076000001940080c04811040057000020302504811074570160000080c094380481104005800002c480c048110401d0160000080c048110770315c058
  | 8, 0, 4 => 0x80c048110402c015c000080c048112601d0a005800002031df048110401d0160003c40c048110401d0c4058000020a40c048110400505a00000812638110401d0a0058000020a42303012044100160000080c0496f044100740580000203012044100770b016000000020301207457014167000860080c044100745f016000000020303804810014167000020a40c048110bc10016000008120441007428014168000020301204410074050860000080c0481104313074058
  | 8, 0, 5 => 0x80c0481007405231c003b40203012044100740580000015802030110401d17dc000080c044100745717c0580000203012044180740505a0000080c048111ac100740580000203012a7c110401d0160000080c048110401dc50058001310080c048110881d016000000020301204455074057000020305104410074050120000080c048110401daa40580000015802030120441d15dc0000002030100745f01416700000158020303804811041c000080c0e0120441015c058
  | 8, 0, 6 => 0x5600b080301204410076000000940080c04810074057000020305104811074570160000080c0e051048110400580000203012044220743101600000829030120441011c058000b20080c0481007480016000000020301204493074057000021bc0c048111381d0160000080c048110401d5e0058000000080c048112401d015c0000a0a030120441d15c05800002030120442207428016000030121e411600100740580022a0080c048110401d0160000080c048110401d8d0058
  | 8, 0, 7 => 0x860080c048100740505a0007d4020301204410074058000b200812044100742801600000b170301204410074058000028581204410074280160000080c144110401d17c0580000203012046250401d0160000080c04876044100740580000000812044220740503dc000080c04811088910740580000203025048100740505a0000000225c12044220740570000000812044102581d015c000080c048112142207405800002c580c048110401d0160000080c0481104315074058
  | 8, 0, 8 => 0x20301237410074800160000080c0e012044100140f800002030791b8110401d016000c24020301204410074058000000080c048112801d1a1c00000020304d0441007405700002030a81e4110401d01600000897030120441d15c0580000225c0c0e012044100160002c8020a40c04811040058000560080c09412044100760000080c048110881d015a880000203319048110401d0160000080c048110401d017188001541580203012044100760000080c048110401db6c058
  | 8, 0, 9 => 0x560080c92412044100760002c80203012044180740580000015802030120401d059c000080c048100745701416800002030110401d17c0503e0000080c0486204418074058000020a40c048f9044100160000080c04879044220740580000225c0c044100745f0160000080c0484604410074058000002c825048110401d015c00b9002030120441007405800002030a8048640401d0160000080c0481108a6d074058000562180203012044100760000080c04811074570140f8
  | 8, 0, 10 => 0x560080c048100748001600000002048112601d0a0057000020301204410076260160000080c048dd044a00740580000203012044101541d0160000080c048110401db30058000022200c048110881d016000030120441007431014168000020a40c048dd04410016000000020307904418074057000560080c048110401d15e0001580203012045970401d800002030125b0110401d0160004c402030126001007405800000030120441058031015c0000812374110401d0a0058
  | 8, 0, 11 => 0x203012044100771a0160000080c0490c044220740580000203012044220744b01600000a450301204410074058000025546f03012044100160000080c144120401d014168000020301204410074059420000080c1cc121e410074058000000080c0201204410015c00009b30a40c04811040058000000080c0493f04410015c0000002030112b41d17c0570000c048110401d0c5d10160000080c1cc1204410074058000000080c0482207480015c000080cbb83804811040058
  | 8, 0, 12 => 0x2030120441d15ce60160000082903012044104f0058001941580203012044100160000080c01c120441007405800002030121b8110881d0160000080cc6c1204410074058001c30080c048110601d01600000002048110881d0a005700002030a8048110881d0160001580203051048110401d80000203012044100740588e00015802048110401d0a005800002030120441024c1d0160000080c04811040900740580000203012374110601d0160000080c2a01226810074058
  | 8, 0, 13 => 0x225c0c048100740505a0000080c5dc12044100740580000204811040220740503e000c740203012044100740580000003012228110401d015c000080c0481197410074058000860080c048112141d0160004c402030120441d15c0580000203012168110401d016000000020a40c048110880570000203012044100761c016000008970481104022074058001310080c0e01204410016000158020a40c0481104005800002030380201204410016000c70020301204410074058
  | 8, 0, 14 => 0x20303804811040310160000080c048110401dc1c0580000203012044a00401d1a2000158020301204418074058000560089703012044100760000080c0481007480c7c058000000080c04811040f8015c000080c048110881d0142680000298c0c048110401d0160000080c91c120441007405800000008121d8110401d015c004c402030110401d17c0580000203012c78110401d0160000080c04811074570a0058000020303804811040280160000080c048100740503c168
  | 8, 0, 15 => 0x20307904410074050120000080c044102141d17c05800002048110401d0a18d01600000002031360481104005700002030110401d17c31016002030121e41104022074059000020301204491074570160000080c0e012044102440580000203237048110401d0160000080c048112141d15c058000020303804811040850160002c80c048110401d0c405800002030110401d17c280160008c4020301204410074058000560080c048110401d03e0000080c04811074570c4058
  | 8, 1, 0 => 0x80c048110401d085c000086f0306e04410074058000b60080c04810074800160000080c044ad0401d17c0580000c048dd04410074310160000080c048100881d2000580000203051048113501d01600026c020307904410074058000020481126010074280160000080c04a3b04410074058003220080c048110401d0160000080c1e411040180740580000203011040910745f0160000080c0481119022074058003210080c048110401d0160000080c04b2004410074058
  | 8, 1, 1 => 0x3240080c048100740505a0000080c1e4110401d17c058000b600812044100742801600000812044100881d0a0058000021bc0c048110881d0160004c402030120401d0141680000c2a065048110401d0160000080cc8c1204410074058000020301204410074052d60000080c1d0121e411040058000000080c048110413a015c002c80c0487904410074058000022a0be048110401d0160000080c0499b0441007405800002030121e411074570160000080c0e0121e411040058
  | 8, 1, 2 => 0x80c0481d15c80015c000000203045044100740570000203012044a00881d01600000002030380481020005700002030120449a0881d016000159310080c048110401d8000b600829030120441001600000825048110401d0140f800002048110401d200280160000080c04b2504410074058000020306e0441007405012000008290301204410088058000000080c144110401d011c000080c0481007428014168000022200c0481107457016000008880303804811040058
  | 8, 1, 3 => 0x812168110401d015c000080c0490c0441d15c058000560080c048110401d0a20000080c0e01243011040058000022200c044100745f0160000f0020301204410074058000020301204410075c00160000000c048110881d0c405700002030120401d0c40505a00000002030120444e07405700056030120441007431016000008290301204410200058000020301204410076010160000080c048110401d76805800002030110401d17dba0160000080c048112f018074058
  | 8, 1, 4 => 0x8120441d15c28015c000080c2a0120441d15c0580000203012047290401d016000000020e012044100a0057000b60080c048110601d0160000080c2a03804811040058000560080c048110401d0c600000b28030120401d0141680000203012044220601d016000c9c020301204410074058000430080c048110401d01600000002030100748017c0570000203012c98110401d0160000080c048102141d014168000020327d048110401d0160000080c048110881d014048
  | 8, 1, 5 => 0x203012280101a41d0160001580203012044102441d800002ca80c048110401d0160000080c048110885507405800000008290301204457015c000000203012374910740570009b0080c048110881d0160000080c048110601d200058000000080c0481104005029c0000002030110601d014047000560080c04811040850760000080c0496c04422074058000020310c044100745f0160000080c0486e0441d15c05800002030380486e044100160007a4020301204410074058
  | 8, 1, 6 => 0x2030120401d200052320000080c0e01204410014268000020301204410075320160000000203012044105800570000000829030110405f015c00008123747604410074058000000080c048d50401d015c000080c048110401da340580000c048110401d0c405a2e0000080c1b8110401d17c0580000203012044100e41d01600000002044100745f0a0057000000080c0484c0401d015c000080c2a0110401d17c058000024cc0c048110401d01600000002030125a811040057
  | 8, 1, 7 => 0x20301204410076750160002c8020301204410074218000020301204410075d10160000080c04a9a044100740580000000812044640881d015c000080c048110881d014688000023c40c048640401d0160000080c0498e04410074058000020302504810074800160000080c048790401d01416800002cac0c048110401d0160000000203038048110600570000203012044220745f0160000080c0e012044100140a800002048110401d0a2150160000080c0481107457014268
  | 8, 1, 8 => 0x20303804811190100160000080c09c1204410074058000020941204410074280160000080c04811074578d0058000000086f1b8110401d015c000080c1941204410074058000020307a048110881d01600000888030120401d0141680000203012044185d01d01600015802030121e4110401d8000000080c044180745f015c0021802030120401d200058002aa0080c048110401d01600000131030126001007405700002030110401d17c0509a0000080c5bc110401d17c058
  | 8, 1, 9 => 0x20301204410076ff0160000094303012044180740580000203012044100740405a000000020307a044180740570000203012430100740505a0000080c048116002207405800000009550301204410015c002c8020304504410074058000024dc290301204410016000158022200c048110401d800002030120401d2032c01600021802048110401d0a0058000020a40c09412044100160000080c04811041a9074058000000000c02012044100158000080c048111901d15c058
  | 8, 1, 10 => 0x2030121b8100740505a00000002048100742801416700002030a8048100740505a0002d80c048110401d0c405800002030110401d5e05f0160002180203012044a00740580000c0481104022074310160000080c048110404e0740580000203012044180740564e0000080c048110401d014cc8000860080c1b0110401d0160000080c044640401d17c05800086008290301204410016000000560080c0481007480700002030120401d15c800160000080c048110401d017028
  | 8, 1, 11 => 0x25540c0e01204410016000b64560080c048110401d8000002180c048112141d015c00008f10301204422074058000000080c0481154c10015c000086f030120441d15c058000021bc0c0e012044100160000080c094120441807405800000008290301204005059c000000c0e008048110400570000c048110401d200310160000080c0481104035074058000560080c04811042d80760000080c048110401d4280580000000829030120bc10015c001580203012430110401d8
  | 8, 1, 12 => 0x203051048100748001600000829030120441015c0580000203012374102441d0160000019415802030120441070000c04811280100d41d0160000000203038048111b405700002030110401807405012000218020301204418074058000000080c048111f41d015c000080ca381204410074058000560080c0486e044100760000080c85812044100740580000015802048110401d0a1c000080c0486204410074058000560080c2a012044100760000081204410074570a0058
  | 8, 1, 13 => 0x3b402030120401d015c000000c04811074570c405700002cbc0c048110401d01600000002030120601d0141670080c04879044100740503e4000000c0e012044100c40570000ca501204410074310160000080c04810074050981680000203012044a0074570160000080c048112681d15c058000020303804811280100160000080c04b2e04410074058000021bc0c044100745f0160000080c04811cb41007405800002030380481126810016000000560082903012044107
  | 8, 1, 14 => 0x204811190100881d0160000080c044100745f0140480000203298048110401d01600000002030120442e07405700000030110401d17c31015c00000560080c048110601d7000020301204418074570160000080c0e01204410060058000021441204410074280160001580203012044100742680000203011280100745f0160000080c0449a0401d17c05800002030120441d15c050120000080c0e09e04811040058000020303804811040050120000081204410074285cc058
  | 8, 1, 15 => 0x80c048112601d015c003b4560080c048110401d800002031d90e012044100160000080c2a012044100741b800000008f1048640401d015c001580203012a7c110401d8001c30080c048110401d0160000080c044100601d17c0580000203012044100764c0160000080c04810074800140f800002032cf048110401d01600000b3003012044100740580009b0080c048110745701600000897030120401d2000580009b0080c0e01204410016000008290305104811040058
  | 8, 2, 0 => 0x827048110401d015c000080c1e811040180740580000203012cc8110401d016000000020301204410014b9700002030120441d15c5f0160000081204410074280140f80000203038048110405f01600000b3103012044100740580000203051048110601d01600000897048110401d0a0058000000080c048110749c015c001580203012044640401d80000026c0c1e4110401d015c0000002030120444106005700002030be048110401d01600026c02030110401d17c058
  | 8, 2, 1 => 0x2030110401d17c051a20000080c1e8380481104005800002b480c048110401d0160002180c048110401d0c405800002030110401d17c0588e00000002030121881807405700002b280c048110401d0160002200c0541204410074058003330080c048110401d0160000080c048110401db78058000021bc0c048100740505a00003025048110401d0c4058000020a40c048110400503e0000080c0481107457014688000020303804811040051a2000008970a40c04811040058
  | 8, 2, 2 => 0x20307a044100745f0160000080c048110881d01416800000030120401d0c405059c00bcc0203012044100740580000203038048110406d0160000080c048110601d0140f80000203012044101f41d0160020301204410074050980f90000225c0c048110601d0160000080c048a00401d014168000b20080c048111f41d016000158021bc0c048110401d80008603012044102141d0160000080c2a012374100740580000203012046b20401d0160000080c1e8120441d15c058
  | 8, 2, 3 => 0x1310080c0481007480016000000020301204069074057000001580c048110401d0c5c000080ccd412044100740580000c048110401d15c310160000080c048100601d01416800002030120441007405a2e0002d80c048110401d014268000000080c1cc120401d015c001580203012044a00401d8000560080c0481126810076000c24560080c048110401d800002030120401d0140405a000cd0020301204410074058000020301204580074570160000080c0e01204580040058
  | 8, 2, 4 => 0x80c048660401d015c000080c048110b810074058000560080c04811040180760008d40203012044100740580000c048110401d0c6d60160002d802030120441007426800002030120401d20028016000008f1030120441d15c058000023c40c0e01204410016000008120441007428015b680009b0080c048100740505a0000080c0481104337074058000560080c048110401d0120000080c045800401d17c058003360080c048110401d0160000080c0486c04410074058
  | 8, 2, 5 => 0x2030126bc110401d01600000b38030120441007405800002030120401d17c0505a00000888048110401d0140f8000020301204418074e10160004c4020a40c048110400580000c1441204410074310160000080c048102141d200058000023c40c044100745f0160000080cb00120441007405800002030120401d200310160001589b0080c048110401d8001310081204410074280160000080c048116a4220740580000203012044100771f0160000080c048110401d0141b8
  | 8, 2, 6 => 0x560080c048110401d1a20000082903012044100c405800002048110408507428016000000022f812044100740570000c04ad70441007431016000000020301204553088057000560080c048110401d17e0000081204410074280c40580000203012044102f01d0160000082903012044100a00580000203012044100749c016000000022c40c048110400570000203007048100740505a0000080c0481007405058688000020301204441040180160000080c0481126010074058
  | 8, 2, 7 => 0xc048110401d0c40503e00000002030460441007405700002030124b4110401d0160000080c048620401807405800002bf80c048110401d0160000080c044a00403907405800097030120441007431016000008121b8110401d0140f800002030120441007405ce60000082903012044102140580000204811040910742801600076c02048110401d0a00580000003065048110401d015c002c8020301204422074058001310080c048110601d0160000080c1e8120401d014168
  | 8, 2, 8 => 0x8230301204410015c000000c04811040350740570000203015048110401d016000000020301243010074167000560080c048116001007600000002030120442f0400570000203012044850601d0160000080c048110601d0c4058000000080c0481113c1d015c000080c049e80441007405800002030121e410074800160003b4560080c04810074058000560080c1e81204410076000008290301204410244058000020301204418074280160000080c048110401d694058
  | 8, 2, 9 => 0x80c2a09a0401d015c000080c5381204410074058000020a40c0487904410016000000020307404811040057001d2030120441007431016000008121e4110401d0a00580000203012134110401d016000030510488a0441007405800002ce80c048110401d016000008f1030120401d014168000022200c04810074800160000080c048dd044220740580000203012044182441d0160000080ca5012044100740580000c09412044100740509a0008c4560080c048110401d8
  | 8, 2, 10 => 0x20301204410075790160000080c048110401d854058000020301204485074051a2000008292200c0481104005800002030121b810074800160000080c048113b01007405800000008120401d20028015c000080c2a0120401d20005800002030120441d15c0505a00000933030110401d17c0580000203038048110400505a00000888048110401d0a00580000203200048110401d01600000b3b030120441007405800002030124301007480016000158023c40c048110401d8
  | 8, 2, 11 => 0x20486e04410074280160000080c0481154c10088058000022a01204410074280160000080c048110401d015938000020a40c0490c044100160000080c048112b41d17c0580013103012044100743101600000943030120441007405800002030110401d17c0505a00015802030120442207405800002030120446b0740509a00000812430110401d0a005800000008290301204080015c0000b08030120441007405800002030110401d17d320160000080c0487904418074058
  | 8, 2, 12 => 0x2030120441d15c05c0a000cf0020301204410074058000000080c048110416d015c00030120441007431c10058000000080c0481807480015c0000829030121b81104005800000008290481104028015c0000829030a804811040058000022200c048110401d03e0000080c0481007480014268000020301204410077030160005500203012044100740580000c048110401d0a0310160000080c04811040f80140f8000022200c048110601d0160000080c048110401d0148c8
  | 8, 2, 13 => 0x2030120473e0401d01600096802030380481104005800002030120441007405c0200000002048110601d0a005700002030a8048110601d01600003012044102441d0c40580000203012044187c81d01600000812044100742801426800002030120441013c1d0160000080c0481007480c5005800002cf40c048110401d01600000812044100770b0a00580000c0481104085074310160000080c0490c044180740580009b0080c048111101d0160000080c93c3804811040058
  | 8, 2, 14 => 0xb20080c044100745f01600003012046b80401d0c4058000020301204410075f001600003012044100768c0c405800002032c0048110881d0160000080c0486e04455074058000b20080c04811074570160000080c048110401dcb005800000008290301204418015c002c80203038048110400580000203038048110416d0160000080ccfc1204410074058000022200c0481124c1d0160000082903012044100142680000203249048110401d0160000080c0486e04418074058
  | 8, 2, 15 => 0x28280c048110401d0160000086f030120401d200058000020a40c0481119010016000158020301204410074168001010080c048110401d0160000080c048110401d5cc058000000080c04811074e1015c00030121e4110401d0c40580000203012044100742603e0000080c2a01204490074058000020317e048110401d016000008c003012044100740580000203012044180740509a00000812044640401d0a00580000214412168110401d016000000020301237810074057
  | 8, 3, 0 => 0x20301228010074800160002200c048110401d0c4058000b60080c048110881d016000d04020301204410074058000000080c04811074e6015c00000b6030120441007426700002030123741107457016000030120441007431adc0580000203038048dd04410016000008f103012044f0074058000b600827048110401d0160000080c048110401d014a780000203012d00110401d01600000002030120401d010167000022200c134110401d016000000020301204441040057
  | 8, 3, 1 => 0x80c048110401d06dc0000a660a40c0481104005800002030110401d17e4c0160000086f0a40c04811040058000000080c048620401d015c0087c0203012044100740580000203012b5c110401d0160000080c048100748001404800002030dd044100745f0160000080c0481119018074058000020301204422074800160000000c04810074800c40570000203051048d50401d0160000086f048110401d0a005800002030110401d17d6e0160000000203012044104f0057
  | 8, 3, 2 => 0x560080c0e012044100160000082903012044a00400580000000888048110401d03dc00030121b8110401d0c4058000020a40c048112681001600026c02030120401d200058000020315f048110401d0160000001204410074280c40570000c2a01204410074310160000080c04811d0c1007405800002030120441007405d0a00000812044a00401d0a0058000020481126810074280160000080c048100601d2000580000255429030120441001600003012430110401d0c4058
  | 8, 3, 3 => 0x203012044100740527e00015802030110401d17c0580000203012254110401d01600000812044100601d0a0058000020a40c04811040050120000080c0484504410074058000021bc0c048110601d0160002c802030120401d014168000000a40c0481104031015c000000203012044d40740570000203051048110401d012000000020303804811088057000560080c0481107457016000008120441007428014048000000080c044100e41d015c000080c048110401d015638
  | 8, 3, 4 => 0x2030120401d200051a200026c020a40c04811040058000027480c048110401d01600003012044100743101426800002d140c048110401d0160000080c0481128018074058000000080c048112b41d015c000080c048100748017c05800002030120449a0601d0160000080c048110401d017448000562c80203012044100760002d80203012198100740580009b00812044100742801600000829030120441006005800002030120401d2031a01600000002030110881d17c057
  | 8, 3, 5 => 0x2048110401d17c280160000000203012044f00740570000203012374100740505a0000000c05412044100740570080c04811040180740509a400000ed15802030120401d7000000080c0482e07405059c000080c048110402c0140480000203347048110401d016000bcc02030110401d17c0580000203012044180740501200003012044102141d0142680080c048110401d014260124002c802030123781007405800000030120441807431015c000080c04b4604410074058
  | 8, 3, 6 => 0x20301204410074e60160000080c0941204422074058000020a40c04811040051a2000d200203012044100740580000c0481119010074310160001580203012374110401d80000203183048110401d0160000080c0481106055074058000020301204410074056da000008121b81119010074058000020a40c048110405f01600026c02030120441807405800002048110401d0a0051a20008d402030120441d15c058000020307a04810074800160000080c048110401d384058
  | 8, 3, 7 => 0x80c048110744b015c000080c0481107457270058000020a40c04811040052e60002d802030120444f074058003240080c048110401d0160000080c048110601d17c0580000c04879044100740509a000008290307a0481104005800002030126bc1107457016000d240203012044100740580000204811280102581d016000000020301204444074057000860080c048110881d0160002d8020304604410074058000021e81204410074280160000080c048112801d014688
  | 8, 3, 8 => 0x158020301204422075c002d8020303804811040058000020301204422074570160000080c0e012044100880580000203012d2c110401d0160002c8020941204410074058000020a40c04811600100160001bc0c048110401d0c4058000020301204410077040160000086f0486e04410074058000000080c0482207405059c000080c048110601d014688000023c40c048100748001600000b4a0301204410074058000560080c048100740505a00000812045800401d0a0058
  | 8, 3, 9 => 0x20301204422ba41d0160000080c04811074576b80580000203011040220745f016000d3002030120441007405800002030120441d15c800160000080c04811041600c40580000203038048110408001600003012044a00401d0c4058000023c412044100742801600000b2803012044100740580000c04811268100743101600076c0203012044100740580000203012044103501d0160000080c4d8121b811040058000b60080c04811074570160000080c1e81204418074058
  | 8, 3, 10 => 0x1310080c2a0120401d0160000080c048110401d015a880000203012044ad0401d016000030120441007431014048000000080c048104e880015c000080c0481160018074058000b60080c044100745f016000008f10a40c04811040058
  | 9, 0, 0 => 0x80c048110401d0140480000c048110401d0c40570080c04811280100740580080c04811268100740580086f03012044100740580080c04811190100740580000203012044180740570080c048110401d014268000020a40c048110400570080c0486e0441007405800002048110401d0a00570080c2a012044100740580080c0490c0441007405800002030120401d2000570088803012044100740580080c0487904410074058
  | 9, 0, 1 => 0x203038048110400570080c048110401d2000582d80203012044100740580080c04811040220740580000203012044220740571580203012044100740580080c048dd044100740582c80203012044100740580080c048110401d014168008f103012044100740580080c04811600100740580080c1e812044100740580080c048110401d0146880080c048110401d17c05826c0203012044100740580080c0481104018074058
  | 9, 0, 2 => 0x80c04811040910740580080c04811040850740580080c048110401d0c40580080c048110401d0a00584c40203012044100740580080c048110401d0140f80089703012044100740580080c1441204410074058000560080c048110401d70080c048110401d15c05800002030120401d0141672180203012044100740580080c094120441007405800002030110401d17c05700002030120441d15c057
  | 10, 0, 0 => 0x20301204410074057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 64
  | 6 => 74
  | 7 => 84
  | 8 => 94
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fc0fffffff00fff3ff0f000003c0000000f30003cfcfffffffffffff0000000000000000fc0fffc00000000000000000000cc03600000000000fffff00000000fffffffc000000000000000000000003cf000000fc0ffff600000000000
  | 0, 1 => 0xff000fff000000000000000000000000ccc360000c303cf000fc0000fff3f0000f3c3cf0ff000fff00000ffff0003fff00000000fcf360000f3c3cf0cc036ff2ffff60000000000000000000ccc360000c3030c0cc03600000000ffcafffc000
  | 0, 2 => 0xcc0360000000000000fc0000ff03f00000000000fffff00000000ffff000000000000000cc036c0c8c80f20acc03600000000ffca000000000000fc0fffc0ff00fff3ff000fc0000ff03ff0fcfc0ff0ff0e3803cf0f3800f3f3cbcfc
  | 0, 3 => 0xcc00000000000ffca0000000ff036fff0000000000000000cc036e32cccb6cccacb2f2ca00000000ff036f0c8fc0ff0a00fc0fc0fffff00000000000cc03600000000cccafbec00000000000f0f000000f3c3cf000000000f0f000000f3c3cf0
  | 0, 4 => 0xff000fff00000ffff0000000fffff0000000000000000000ff00000000000ffff00000000000000000000f0fcfc0ff0fff03600000000ffffcb2c000f000003c0000000f30003cfcffffffff000000000000000000000000fff000000f3c3cf0
  | 0, 5 => 0xcc036f0fcc80ff0ff0ff803cfff3f00f3f3cbcfc00000000cc036f0fcc80f20acc036ff2ffff6cccacb2f2caff000fff00000ffca0000000cc0360000000000000000000ff036fffcccb6ffffcb2ffff00fff000fffff0000fffc000
  | 0, 6 => 0x3cf00000000000000fffcfffc000fffff0000000000f3f3c800000fc0000fff3f0000000000000000000cc036fffcfffff0fc0030030fff3600c2f3cbcf800000ffffffff00000003fff00000fc0ffff600000000000
  | 0, 7 => 0xffc8fffc000ff03ffff000c0ffff0c3c30fff03600000000ffff0000000fffff03f0003ffffffffffff0000000000000f0fcc80ff0ffffff000000000000f3c000000000fc0fffc00000f3c3cf0cc036ff2ffff6ffcaffffffa
  | 0, 8 => 0xf003003cc0c3000f3c30bcfc00000fc0fffc0ff00fff000000000fc000000ff00fff3ff0f0e38000f0f0000f3f3cbcf000000fffffffffffffffffff00fc0000ff03f00000003cf0cc036e32fcfb6cccafbefefa00fc0000fff3f00000000000
  | 0, 9 => 0xf0e3803cf0f3800f3f3c8000f000003cf0f0000f3f3c3cfc00000fc0fffc0ff000003ff000fc0000ff03ff0fc0003f0f0fffffc3fffffff0cfffc3030f1c7003f0f07000cf3c7cf300000000c0c000000c303cf0ff03600000000fffffffc000
  | 0, 10 => 0xf1c7fc30f0c7ff0c0c343030000000000000fffffffffff000000000000000000003cf00f1c703cf0f38ff0c0c37cfcff036fffffff6ff00fff3ff00000000000000ff00fff3cf0fffffffffffffff00fff3ff0ff036fffffff600000000000
  | 0, 11 => 0xfffff03f0003f00ff000c00ffce3e03cf0f38fffbffffcfcc00300000000000c2f3c8000ffffffffcccb600000000000ffffffff33fc90f0337f00f0ff000fff00000ff000003ff000fc0000ff03ff0c8fc0ff0a00000ffffffff0000fffffff
  | 0, 12 => 0xc0e30030f0f3800f2f3cbcfc00fc0000ff03ff0fcfc0c00000fc000000000fffcfffc0000000000000000f0fc0003f0f00fc900000009fffffffffff00fc0000fff3ff0fcffcffff00000000cc036ffffffffffffce3e03cf0f3800f3f3cbcfc
  | 0, 13 => 0xff000ffffffc0fffffff3fff00000fc000000ff000003ff0c0030030f0f3000c2f3cbcf800000000f0f00ff00fff3cf0fffff03cf0f3800f3f3cbcfc0fffffc3fffffff0cfffc30300fc0000ff03f00f0f00bc0cf0e3803cf0f3800000000000
  | 0, 14 => 0xff000fff0000000000003cf0f000003c00000f0ff0003fffcc036030f0f3000c2f3cbcf8cc036e32cccb6ffcaffff2ca00fc0000ff03ffffcfffff0f00000fc0fffc0ff00cb23ff0ff036fffcccb6ff00cb23ff00000003f0003fff00fff000f
  | 0, 15 => 0x33fc9ffffffff00350003ffffffff00000000ffffcb2c000f0e3803c0000000f3f3cbcfc00000000cc036fffccb2ff0f00000000cc036f0c8c80ff0af0e38ffcffff8fff3fffbffc0000000000000ff00fff000000000000ff036f0fcfc0ff0f
  | 1, 0 => 0xccc36f0fccb0fffffffff03cf0f38ffffffffcfcf0e380000000000f3f3c800000fc0000ff03ff0c8fc0c00000fc0000ff03f000000000000f006fc30c086ff0c0824303cc03600000000fffefffc000ff03ffff00fc00f0303f00f0
  | 1, 1 => 0xcc03600000000ffcacb2c0000f036fc3cccb6ff0ccb2c303f0e3003cf0c3800f3f30bcfcff03ffff00fc0000000000000fe38fc3f0f38ff0cf3c8303fffff00000000ff00fff0000ff00003c0000000f30003cfcfffffffffffffffff0003fff
  | 1, 2 => 0xffe38ffff0f38fffff3cbfffff000fff0000000f30003cfc00000000fff00f000ffc3ff0ff03ffff00fc0ffffffffffff0e3803cf0f3800f30003cfcf003003cccc36f0ffcb0ffff00e00000f003800f0f00bc0c00e00000f0f3800f0f3cbcfc
  | 1, 3 => 0xfffff03cf0f3800000000000cc000ff200000ffca0003ffafc036e3ecccb6ccfbcb2fefe00000fc00f0c0ff000c30300ffffffc0fffc0ffffffffff000000000ff000f000fc03f00ff000fff000000000fffc000f0fff03cfffff00f3ffffcfc
  | 1, 4 => 0xf0ff803cfff3f000000000000ffcffc33f3cfff0c3cf4303f3fc903d0000900f70003cfd00fc0000ff03fff00fff0000c0036030ffff600c2ffffcf800fc0000fff3f00f0f3cbcfc00000fc0ffff6fffcffffffffffffffffffff00f3f3cbcfc
  | 1, 5 => 0x33fc900d00009fffffffffff00fc0fff00fc0f0fcfc0c0f0fffff03ff0f3f00fff3cfcff00000000000000000f3c0000f003003cf0f3000f3f3cbcfcff036fff00000ffffffffffffffff03c000000000000000000fc0fc0ffffffffcfffffff
  | 1, 6 => 0xcc036ff2ffff6f0c8fc0ff0affffffffffffffffffffc000ffffffc0fffc00000000000000fc0000ff03ff0fcfc0ffff00fc0000fff3ff0fcffcffffffffffff00000fffffffffffff036e32cccb6ffffcb2f2cafffff03f0003fff00fff3ff0
  | 1, 7 => 0xfc0ccc80ff00fff3ff000000fc000000fffc0003fffffffffff33fc900000000000fffffffffffff0000f3c3cf0ff000fff00000ff000000000ff03603fc0c3600ffc30fcffff036fffcccb60000000000000000000cc036c0f8c80fe0e
  | 1, 8 => 0xff03ff0fcc80ff0ff0ff903cf3f7900f3f7dbcfc00000fffffffffffffffc000ff03f03fff000f003fc03f00cc036032f0f3600caf3cfcfa00000000ff03600000000000f003003cccc3600f3c30bcfcffffffff00000ffff0003fff
  | 1, 9 => 0xf0f3000f0f3cbcfcc00000300000000c20003cf8fffffffffffffffcafffc000ff000ffffffc000000000000f0e3803cf0f3800c2f3cbcf80c036fc2ffff6ff08fffc302cc036e32fcfb6cccafbefefafffff03c0000000f30003cfc
  | 1, 10 => 0xcc036ffffcb2ffff00e00000f0f380000f3c3cf000fc0000ff03ff000fc03f00f0e3803cf0f380000f3c3cf0f003603ccccb600f3cb2fcfccc03600000000fffffffc000cc03600000000cccafbec000f003003c0000000f3f3cbcfc
  | 1, 11 => 0xf01c703c0f0c700f30c37cfc00fc000000000f0fcfc0ff0ff0ff803cfff3ff0ffffcffffcc03600000000ff00fff000000ffffff000000000fffffff00fc9ffffffff00000003ffffce3e00000000fffbfffc00000000000fcf36f0fcfbcffff
  | 1, 12 => 0xff036fffcccb6000000000000f000fc300000ff0c0000303ff036fc0ccc80ffffcb2fff0ccff6ff2fffff0000000000000fc0000000000000000000000000000cc036f0fcfc0ff0fffffffff0f0ffffff0c3c30f00fc000000000ff00fff0000
  | 1, 13 => 0xc006fc20f0c6ff080c34302ffffffff0f0ffffff0c3c30f00fc0000ff03ffffffffffff00000fc0fffc0f000fc03f000003f00000fc0f0fc03f3f0fff000000fffffffff000000000000000fff000000f3c3cf0ff000fff0000000f30000000
  | 1, 14 => 0xf000003c0000000f30000000ff000fff00000ffca0003ffaff036fc0fffc0ffffffffff0ccff6000ff03ffffefffff0f0000000000000f0c8fc0c000cc000ff200000fffe0003ffffffc0fffff03ffffffc0fffff0e0003cf003800f3f00bcfc
  | 1, 15 => 0xf0e3803cc0c3000f3f3cbcfcfffff000f0f000000f3c3cf03ffcffcf0f0cfff3d0c343070fe07fc3f00f80ff0f03bc0ccc036030f0f30ffcaffffcf8fc03600000000fffbfffc00000000fc0ccc80ff00cb23ff0ff036fffcccb6cccacb2f2ca
  | 2, 0 => 0xfc0fffc000ff000c00f00fc9000f3f490000f7d3cf000fc0000ff03f0000f003c00ff036fff00000ffff0003fffcc036ff2ffff600000000000cc0360000000000c2f3c800000fff000fffffffffffffffff0e3803cf0f38ff0c0c34303
  | 2, 1 => 0xf0e38fc30f0c700f3f3c8303f0e3803cf0f3800f3c30bcfc0f1c7fc30f0c700f3f3cbcfcffffffffffffff0fcfc0ff0f00fff000fffff0000fffffff00fffffffffff0000fffffffcc036ff2ffff6ffca0003ffa00000000ffffffffffffffff
  | 2, 2 => 0xff03603cc0c3000f3c30bcfcf0e38ffc0f0f8fff30c3830cfffff0000000000f30000000cc036ff20f0f6ffca0c3c30aff00003ffffc000fffff000f33fc900df0f090035f3c3cf5fffff00000000ff000000000f0e38030f0f3000f3f3cbcf8
  | 2, 3 => 0xff036fffcccb6ffffcb2c000f0fc903c3334900f334d3cfcfffff0000000000000003fffff036fff0c0b6ffff082c30fff036fffcccb6ffffcb2f2caff03600000000ffcafffc00000fc0000ff03f0f0303f00f000e00000fc03ef0fcf80ff0f
  | 2, 4 => 0xff03600000000ff00fff0000f0e38ffcffff800000000000ffffffc0fffc000ff000fff000ffffc00003fff00000fff0cc000ff2ff036ffcafc0fffaff036fffffff6ffff0003ffff3ff903df0f3900f7f3cbcfdff03600000000ffffcb2c000
  | 2, 5 => 0xfc9000000090000000000000fc0000ff03ffffcfffffff00000000ff000ff00fff3f00f000003c000000000000000000fff000fffffffff0003fff00000fc000000ff000003ff000000000fc036f0fcf80ff0ff0e3803cf0f3800c2f3c8000
  | 2, 6 => 0xffe3effffcfbefffffbeffffcc036ff2cccb6ffcacb2fffaf0e3803cf0f3800f3f3c3cfc00000000cc036f0fcfc0ff0fffffffff0003fffff000ffffff00003f0000000ff000000ffffff000ff03ffffffffff0ffc036e3efcfb6ccfbfbefefe
  | 2, 7 => 0xcc036e32cccb6fcfecb2ffcfff00003f0000000ff0003cff0f1c7fc30f0c7ffff0c3c30f00fc900033349000034d0000cc036ff2ccff6cfcacbff2faff03ffffccff6cfcbcbff2faf0e3803cf0f3800f30000000ff03603cc0c30ffffcb2fcfc
  | 2, 8 => 0xfc0000fff3ff0fcfc0ff0fcc036fffccff6cccacb2f2faf0e3803cffff800f3fffbcfc00000000fc036c0c8f80fe0aff000ffff0f00fffff3c3ffffffff00000000fffffffc000ff036ffffcfb6fffffbeffffcc036e32ffcb6ffcafffffca
  | 2, 9 => 0xf0e3803cf0f3800f3f3cbfff00fc0fc0fffc0fffcffffff0ff03600000000cccacb2c000f0e3803cf0f3800000003cf0cc036e32cccb6cccafbef2cacc036ff2ffff600c2f3cbcf8cc036ff2ffff6cccacb2fffa0f1c7fc300000ff0c0c34303
  | 2, 10 => 0xfc036e3ecccb6cccacb2f2cafffffffffffff00f3f3c8000ff036fffffff6fffffffffffff000fff00000ffffffffffffc036e3ecccb6ccfbcb2fefe00000fc000000ff000003ff0ffffffffcccb6fffffffffff03fc91c133349330434d0101
  | 2, 11 => 0xf0e3803cf0f38fff3fffbcfcff036fffffff6cccacb2f2caff00003c0000000f30003cfc00fc0000fff3ffffcfffffffff036fffcccb6ffffffffffffffff00000000ffcafffc000cc036ff2ffff6cccafbefefa00fc0000ffffff0fcfffff0f
  | 2, 12 => 0xff03fc0c8c80ff0f0f1c7fc30f0c7ff0c0c37fffcc036e32fcfb600000000000fffffffffffff00000000000000000000000000000000000cc036e32cccb6cccacb2fefacc036e32fccb6cccafb2fecacc036ffffffffcccacb2ffff
  | 2, 13 => 0xfffff03fff03ff0fffc0ff0f00fc00000003f00fc000c00f33fc900d0000900350000005f0fc003cff03ff0fffc0ffffff03ffffccff600000000000cc036e32ffcb6fccaff2ffca00036000ffff60000fffc00000fc00000f03ff0fc0c0c30f
  | 2, 14 => 0xfffffffffffffffff000000000000000f0f0000f0f3c3cfc00000fc000000ff00000030000000000f00000000f003c0000e38000f0f380000f3c8000fffff03f0003f00fffffc00fff03ffff00fc00f0303f0000cc036e32ffff6cccaffff2ca
  | 2, 15 => 0xf0fc003cff03f00f30003cfcff00000000000ffff0003f0fcf036ff3cccb6ffcecb2f3cbffffffffff03f00000000000f0e3803c0003800f3000bcfcfc036e3ecccb6fcffcb2fffffffff03ffffff00fffffc00ffffffffffffff00ff000c00f
  | 3, 0 => 0xff036fffcccb6ccfbcb2fefe00000fc0fffc0ff00f3c3ff000fc0000ff03ffffffc0fffffffff00000000fffffff000000000fc0fffc0fffcfff3fffff036fffcccb6ffcacb2fffa0f1c7fc30f0c7ff0cfffc30300fc000000000f0fcfc0c000
  | 3, 1 => 0xff03fffffffff00030003fff00fff000ffffff0fcfffff0f00fc0000ff03f0000fc0c000ff036e32cccb6000000000000f007fc3000c0ff0c0c34303f00000000000000f30003cf0cc036ffffffffffcafffffffff036fffcccb6fcfecb2ffcf
  | 3, 2 => 0xf0fcfc0ff0ffc036ffecccb6fffbcb2fffecc036ff2ffff6fffffffffffcc036e32cccb6fffffffffff00000000f0f0000000000000cc036e32cccb6ffffffff2caff036fffcccb6cfcbcb2f2fa00000ffffffff00000003cfc
  | 3, 3 => 0xcc03600000000fffffffc000ff03ffff00fc00f0300000f0ff000fff00000fffc0003fff00fc00000003ff0fc000ff0ffffffffffffffff000003ff00f1c0fc30f007ff0c0c04303f0e0003cf003800f30003cfccc036fffffffffffffffffff
  | 3, 4 => 0xff000fff00000ffff0003ffff0e3803cf0f380000f3c0000000000000000000ff000c00ff0e0003cf0f3800f3f3cbcfccc036e32fcfb6ffcaffffefaff036ffffffffffffcb2fffff0e3803cf0f3800f0f3cbcfcfffff03ffffff00ff000c00f
  | 3, 5 => 0xffc7fc3ff0fffffcfc3ff0f001c00000f007f00c0c043030000000000000f0fc0003fffff036e3fcccb6ccffcb2f2cf0ffc7fc3ff0ffff0c0c34303f0e3803cf0f3800f3f3cbc0cfffffffffffff00f30003cfcf000003c0000000000000000
  | 3, 6 => 0xcc036ff2ffcb6ffcaff2fffa00fff000fffff00000000000ff03ffff000c00f03003000033fc91cd0304933350410105ffff6fffffcbfffffff2fffffffff00d00009fffffffc005ffffffc30f0c7ff0c0c34303000000000000000f00003cfc
  | 3, 7 => 0xfff00000000ff00fffc000f0e3803cf0f3800f3ffffcfcf000003cf000000f3f003cfc00000000000000000000000033fc900d00009333534d0d35fffff0000000000ff000c000c0030030fff36f0caffcfffa00fc9fc0fffc9ff00fff3ff0
  | 3, 8 => 0xfc0fffffff00fff3ff0cc036ff2ffff6ffcaffff2caff03603f0003600ff000c00fff03ffff000000f0303f00f0fffff000f0f00ffffffffcf0ff036e3ecccb6ffffcb2fefe00fc900033349333534d0d350f007fc3000c00f000030000
  | 3, 9 => 0xfc036e32cccb6ccfbcb2f2caff036fffffff6ffffcb2fffff0e3803cf003800f3f3cbcfccc036e32cccb6ccffcb2f2cff0e3803cf0f3800f3f3cbcfcff036fffcccb6fffffffffff00000ffffffff00000003fff0f1c7fff0f0ffff0c0c3430f
  | 3, 10 => 0xff000fc000000ffff0003ffffc036ffeffff6fffbffffffef0e3f03cf0ff800f3f3fbcfcff036e32cccb6ffffffff2cacc036e32fcfb6cccacb2f2caff000ffffffffffff0003fff00000fff0000000000003fff00ff8000fff3f0000ffcc000
  | 3, 11 => 0xf0e38fc0fffc0fff3fffbff0ff000fff00000f0ff0003fffff03fffff0fc00f03f3f3cf0fffff03ff0f3f00f3f3cbcfcfffff000ffffffffffffc00000fff000000000000fffc000fce3effeffffefffbffffffef0e3803ff0f3f00f3f3cbcff
  | 3, 12 => 0x33fc900d33349003534d0005ff000fff00000ffff0003f0f00000fc0ff000ff00fff3ff0fffffffffffff00030000000001c70000f0c700000c34000f0fff03cfffff00f3f3cbcfcfffc000000000fffffffc000cc036e32cccb6ffcaffffffa
  | 3, 13 => 0xf000fc30f0c0ff0c0c30303cc036e32cccb6ccfbfbefefe00000000fff00ff00fff3ff0f0e38000f0f000000f3c3cf000fff000fffffff0cfffc303f0fff03cf0f3800f3ffffcfc0f1c7fc30f0c7fffffffffff00fc0fc0ffffff0fcfc0ff0f
  | 3, 14 => 0xf0ff803cfff3f00f3ffcfcfcff03ffffccff6cccacb2f2caffffffff00000fffffffc000fffff03cf0f3800fff3cfcfccc03fe32ccff6cccacbff2ca00000000000000000f3c0000f0000ffc00000ffff0003ffffffffffffffff00ff000ffff
  | 3, 15 => 0xfffff03f00000fffffffc000cc036e32cccb6ffffcb2ffffcc03600000000cccacb2c00000000000f0f0000f3f3cbcfcfffff03c00000fffffffc000cc036ff3cfcf7cccacb2f3cbff000fff00000ffff0003cfcfffff03ffffff00ffffffcff
  | 4, 0 => 0xcc036e32cccb6cccacb2f2ca00e38000f0f380000f3cbcf000fff000fffff0000ffffcf0ff036000cc036ffffcb2ff0f0f1c7fc3fffffff0c0c343030fffffc3fffff0f00fffc0000000000000000ff0c0c343030f1c7fc3fffc7ff0cfff7ff3
  | 4, 1 => 0xfc0000ff03ff0fcffcff0ff0e3803cf0f0000f3f3cbcfc00000fc0fffc0ff00fff0300ff0360000000000000000000ff03fe32cccb6cfcbcbff2caff1c7fff0f0c7ffff0c37ffffffff00000000fff3fff800000000000000000000f3c3cf0
  | 4, 2 => 0xf0e3803cf0f3800fff3cfcff00ffffc0fffffff00ffffff000000000fffc00000fff00000000003cf0f380000f3c3cfcf000003cf0f3800f30003cfc00000000cc036c0f8c80fe0ecc036ff200000ffcaffffffa00fc0000ff03ffffffffff0f
  | 4, 3 => 0xfffff03c00000ffffffffcfcf000003c0000000f3f3cbcfccc036e3efcfbecccacb2fefe000000000000000000003fff00e00000f0038f0fcf00bf0f00000fc0fffff00000003ffff000003c0000000f3f3c3cfcff000fff00000ffff0003ff0
  | 4, 4 => 0xf0ff803cf0f3f00fff3cfcff0003f00000fc0000003f0000ffe38ffff0f3800f3f3cbcfcff03ffff00fc00f0003f00f0fffff03f0003f0000000000000fff000fffff0000fff0000cc036e32cccb6cccaffff2caf0fff03cf0f3f00f3f3cfcfc
  | 4, 5 => 0xcc036e32cccb6ccfacb2fece00fc0000fffff0000fffc00000fc0000ff03ffffcfc0ff0f00000000f0f00ff00fff00000f1c7fc30f0c7ff0c0000303ffffffc000000ffffffffff0ffffffffffffffffffffc30ffffff03f0003f00ff000ffff
  | 4, 6 => 0xe00fc0ffff8fff0fffbffccc036e32cccb600000000000ffffffc30f0c7fffffffc3030f1c700000000ff0c0c340000f1c7fc30f0c7ff000c3030000000fc0fffc0f000ffc3ff000000fc0fffc0fffffffffffcc036ff2ffff6ffcacb2fffa
  | 4, 7 => 0xfc0000ff03ff0ffffcfffff0e3803cfff3f00f3f3cbfff00fc900033349fffffffffff00000fc0fffc0ff0cfff7ff3fffffffffffffff00fff0000ff007fff000c0ffff0033fffff036fffffff6ffcaffffffaff03f00000000cfcbcbfc000
  | 4, 8 => 0xfc0fc0ff03ffffcfc0ffff00000fc0fffffff00fff3fffff000fff00000fffffff3fff00fc9000ff37ff0fcfcdff0fcc036ff2ffff6fccaff2ffcaff036ff2ffff6ffffffffffaf0e3803c0000000f30003cfcf0e3803cf0f3800f3f3cbcf0
  | 4, 9 => 0xfffffffffffffffcaffffffa00000000f0f0000000003cf0fc036e3ecccb600000000000f0e3803c0003800f3000800cfffff03c0003800ff000c00cf0000000f0f0000f3f3c3cf00000000000000ffff0003fffff036e32cccb6ffffcb2ffcf
  | 4, 10 => 0xfc0000ff03ff0fffc0ff0fcc036ff2cccb6cccacb2f2cafffff03f00000fffffffc00ffffc9fff00009ffff0003fff00000fc0fffc00000f3c000000000fc0fffc0ff00000000000fc0000ff03ff00c0c04303ffe38ffff0f3800000000000
  | 4, 11 => 0xf0f000000f3c0000ffe3803ff0f3800fff3cbcffff000fff00000f0fc0003f0fcc036ff2cccb6fffecb2ffff00fc0000ff03ffffcfc3ff0ffffffff2ffff6ffffffffffaff000fff00000ffff000ffffff03fe3fcccb6cccbcb2f2ca
  | 4, 12 => 0xff00003c00000ffff0003ffffffffffffffffffffcb2ffff00000fff00fc0000000000f0ff000fff00000ffff0c37fffffe38ffff0f38ffff0003fff00000fc0cccb6fffccb2fffff000003cf0f0000f30003cfccc036e32cccb6fcfeff2ffcf
  | 4, 13 => 0xfffff03f0003f00ff000fcff00fc0000ff03f00f00003c0cf00000000000000f30000000fc03600000000ccfbcb2c00000000000fffc00000fff3cf000fc0000ffffff0fcfc0ff0fff000fff00000ffff0003fff00fc90003334900000000000
  | 4, 14 => 0xff03f03f00000fffffffffffcc036fffcccb6cccacb2ffff0f1c700300007000c000400300000fc0fffc0ff00fff3cf000000ffffffff00000003ff00f1c7fc00f0c0ff0c0c34300ffffffc0fffff0000000000033fc900d0000900000000000
  | 4, 15 => 0xff000fffff036fffffc0ffffff03ffff00fc0000300000f0ff000ffffffc0ff00fff3ff0ff036fff00c800f0303200f0ff03ffff00fc0000303c00f0fffff00000000fffffc0c000ffffffff0f0ff00ff000c30ffc03ee3eccfb6cccbcbef2fa
  | 5, 0 => 0xf0e3803c0000000f3f3c8000cc036ff2cfcf6ffcacf3f3caf0e38000f0f3800f3f3cbcfcff036ff2cccb6ffffcb2fffa00000fc000000ff00fff0000f0ff800000000fffffffc000fffff000cc036fffffffff0fcc036ff2ffff6fffefffffff
  | 5, 1 => 0xf0e380000000000f3f3cbcf0f0e3800000000fff3fff800000fff0000003f0000000c000fffffffffffff00000003fff00000ffffffff0000000000000fc0000cc036f0fcfc0ff0f0000003cf0f3800f3f3cbcfcff03ffff00000ffff0003fff
  | 5, 2 => 0xff000fff00000ffff000030ff000003cf0f000000f3c3cf000000000f00000000f003cf000000ffffffffff00fff3fff00000fc0fffc000000003cf000e00000f003800f0f00bcfc0000000000000fffcfffffffcc036e32ffcbfcccacb2ffcf
  | 5, 3 => 0xff00fff3ff000000fc0fffc0ff00ffffff0fffff00000000fffffffc00f00000fc0fffc0ff00fc03ff0fffc0ffffffff00000000000f0e3803cf0f38f0fff3cbffff0e0003c0000000f3f00bcfcf0e38ffcffff8ff00fff3ff0
  | 5, 4 => 0xf0e3803cf0f3800f3f00bcfc00000fc0fffc0ff00fff3fffcc036ffffffff0000000000000fc0000ff03f00000003f0fccff600000000fffefffc000ff036fffcccb6f0fcc80ff0ffffff00000000fffff3c800033fc90000000000350000000
  | 5, 5 => 0xcc036ffffffffcccacb2f2caff036fffcccb600f3c30bcfccc036e32cccb6ffcecf3f3cb00000ffffffffff0c0c37fff00fc0000ff03ff0fcc80ff0fffffffc0fffc0fffffffc000ff03f03f0000000030000000cc036ff2fcfb6ffcafbefffa
  | 5, 6 => 0x3cf0f3800000003cfcfffff00000000fffcfffc000cc036e32fffffcccacb2f2cafffff00000000f0ffffcc000ff036e32cccb6cccacb2f2caf0e38ffcffff800f3f3cbcfc00fc91cd33349000034d0d35cc036ff2ffff6ffcafffc000
  | 5, 7 => 0xfffff03cfff3f0000000000000fc0000ff03ff0fcfc0ff0fff000fff00000fff30003ffc00fc0000ff03ff0fcfc0ffff33fc91cd3334900350000d35ffffffffffffff0fcc80ff0ff000003c0000000000003cf0f0e38ffffffff00f3f3cbfff
  | 5, 8 => 0xf0ff8ffcfffff0000000000000fc0000ff03f00fc000c00ffffffffffffc000000000000cc036e32cccb6ffcacb2f2caf0e3803cfcf3ef0fffbcfffffffff03f0003f00ff000000ff0e3803cfffff00f3f3cbcfcf0000ffcfffc0fff3fff3ffc
  | 5, 9 => 0xffffffc0fffc0ff00fff3ff000000fc0fffc0ff00fff3ff0fffff03f0000000ff000c00f00000000000000f0303f00f00f1fffc30ffc7ff0c0ff4303ff000ffffffc0ffff0003ffffffff03f0003f00f3000800ccc03600000000ffcacb2c000
  | 5, 10 => 0xfc0fffffffff0fcfc0ffff00000000ff03f00000003f0fcc036e32cccb6cccacb2fffffffff00000000ffffffffcf000fc0000ff03ff0fcfffff0fffe00ffff0038fffff00bffff0e38000f0f0000f3f3c80000f1c7fc30f0c7ff0c0c34000
  | 5, 11 => 0xcc036ff2cccb6ffcaffffffa0000003f0003f0000000000fcf037ff3cccf6cfcacb3f2ca00fff000fffff00fffffc00f00000fc30f0c70000000030300000fc0f0f00ff00fff3ff0f0e3803cf0f38fffffffffff000000000000000f3f3cbcfc
  | 5, 12 => 0xfc0000ff03f0000fc0c00000000fc30f0c7ff0c0c343030fffffc30f0ffff0c0c3c303fffff03cf0f38fffffffc00000000000000000000fffc000cc036e32cccb6cfcbcbff2faf0fc003cff03f00000000000fffff03ffffff0003fffc000
  | 5, 13 => 0xfffff00000000fffffffc303ccff6ff2ffffffffeffffffffffffffff0f380000000000000fff000fffff0000fffc000fffff03f0003f00ff000c000f0e3803cf0f3800f3f3cbcfc000000000000000f00003c0cfffff03cfff3f00f3f3cbcfc
  | 5, 14 => 0xfc3fffc7ff00fff3ff3ffe3f03ff0f3800f3f3cbcfccc036ff2cccb60000000000000000fc0fffc0ff00fff3f00fffff03f0003ffffffffc00fff1fffff0f0c7ff0f0c3430300fff000fffff0000f3c8000001c0fc00f0c7ff0c0c34303
  | 5, 15 => 0xf1c7ffffffffff0c0c37fffffe38fff00000fffff3cbfffc0030030c0c3000c2c30bcf800000ffffffff00ff000ffffcc036000ff036ffcafffff0a00fc9ffffffff000034d3fff0000000000000fffffffffffffe3803cf0f3800f3f3cbcfc
  | 6, 0 => 0xfffff0000000000000fc900000000000034d0000cc036e3fcccbfcccacb2f2cf00000fc0fffc000000003ff0fffffffffffffff0c0c343030f1c7fc30f0c700000000000ff036fffffcb6ffffff2fffffffff000ff03f00000000000
  | 6, 1 => 0xf0e3803cfff38f0f3ffcbffc00000ff2ffff600000003ffafffff03f0003fffff0c3c30f00e00000f0f0000f0f3cbcf0fffffffffffff0000fffc000cc036e32fffb6fccaffefffafffff00000000fffffffffff0000000000000fffffffc000
  | 6, 2 => 0xffe3803cf0f38fffff3cbcfcff000fffff000fffffc03ffffffffffffffff00f0f00bc0cff03f000000000f0303f0000f0e38000f003800f3f3cbc0cffe38fffffff8fffffffbffff0ff803cfff3ff0fcfc0ff0ff0ff8ffcffffffffffffffff
  | 6, 3 => 0xf003803c00f00000303c00f0fffff000ff03ff0fcfc0ff0ffffffffcffff8ffffffffffcffffffc0ffffffffffffffffff000fc000000ffff0003ff000000fc000fc00f0003f00f0f0e38ffcf0f38fff3f3cbffc00000fc00000000000000000
  | 6, 4 => 0xfffffffff0f38ffffffffffff0ff803cf0f38f0ffffcfcfc00000fc0ff000ff00fc03ff0fffff000ff03ffffffffc000ff00003c00000ffff0003cfcffffffffffffffffffffff0ffffffffffffffffffffffff00000000000000ff000000000
  | 6, 5 => 0xffe3800000000fffff3c8000ffffffffffffff0ffffcffffffffffffffffff0fc0003f0fff000fff000000f0300000f0ffff8ffffff3fffffffcfffffffc0fff00000fffffc0fffffffff00000000f0fcfc0c000fffc0fffff03fffff0003fff
  | 6, 6 => 0xf0e3803cf0f3800f0f00bc0cfffff00000000fffffffff0fffffffffffffffff3fffbffcfffffffffffc0ffffffffffffffff000ff000fffffffff00f0ff800000000f0ffffcc000fffc000000000fffffc0c000ffffffffffffffffff3cbfff
  | 6, 7 => 0xffffffffffffffffcfffffffffffffffffffff0fcfc0c000ff00000000000fffffff0000ffffffffffffffffffffffffffffffffffffffffffc0ffffff000fc0fffc0fffffff3ff0ff0000000000000000000000fffc0fffffffffffffffffff
  | 6, 8 => 0xf0000ffc00000fff30003ffcfffc0fffff03ff0fcfc0ff0ffffc0000ff03ffffffc0ff0ffffc0fffff03f00000000000ffffffffffffff000fc03f00f0e380000000000000000000fffff03cfff3fffffffffffff0ff8000ff03ff0ffffcff0f
  | 6, 9 => 0xfffffffffffffffffffffcfc00000fc0f0f00ff00f3c3ff0ffffffffffffffffffff3fffffffffffff03fffffffffffffffff000f0038ffffffffc0c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffffffffffffff59006ff5551bf5ff5143ffffffffffffffffaaacaebebafaa4adfe8fffc0aa00aeb2ba044252412cc0368088880e20afffff900aaae4fffffffd450f59006ff5551bf5ff5143fffee6ffffaffff6aa88aebebaa
  | 0, 1 => 0xff900fff5551baaac0002baff5b726ffddd3ff5ffdb4fffff5ffa6fffff3ff5ffffcffffff900fff5551bffff5143ffff5f7a6fffdf3ff5fffbcffffee6ffffaffff6aa88aebebaac4272632ccc36c4cacb0f2caee6ff900aaae4ffdbfffd450
  | 0, 2 => 0x55b52497dd03fa0ac880eb0f55fd2497ff03fa0acac0eb0ffffff900aaae4fffffffd45055b52497dd03fe0ecc80fb0fee6ff900aaae4ffdbfffd450aa4adfe8fffc0ff53fff3ff055fd2497ff03ff0fcfc0ff0ff0e3827cf0f3855f3f3cbcfc
  | 0, 3 => 0xee00090000000ffdb5141450fffffffffffffaaacaebebafcc276e32cccb6cccacb2f2ca446d2492ff036f0d8fc0ff0afffffffffffffaaacaebebafee6ff900aaae4ffdbfffd450aa4adb68fafc0ff53fff3cf0a0428268f0f005553f3c3cf0
  | 0, 4 => 0xff900fff5551bffff5143ffffffff900aaae4aaacaebc000ff90090000000ffff514145055fd2497ff03ff0fcfc0ff0fffb76900888a4ffffdb6d450f080027c5051855f35143cfcfffffffffffffaaacaebebafa04a86e8fff00f553ffc3ff0
  | 0, 5 => 0x55b52497dd03ff0fcd80ff0ff5ffa6fffff3ff5ffffcffff55b52497dd03ff0fcd80ff0fee6ffffaffff6eecaefbfbeaff900fff5551bffff5143fffee6ff900aaae4aa88aebc000ffb76fffdddbfffffdb6ffff006ff000aaae40000aebc000
  | 0, 6 => 0xaa4adb68fafc0ff53fff3cf0fffff900aaae4fffffffd450fffff900aaae4fffffffd450f5ffa6fffff3fa0acae8ebaffffffd97ffafffffffffff5fe46fa6fafff36f5dbffcfffa000006ff5551b00000002baffffffffffffffaaacaebebaf
  | 0, 7 => 0xee6ff900aaae4ffdbfffd4500a005900000c00a000030000fffff900aaae4fffffffd45055b520170003f55ff514d45f55b52497dd03ff0fcd80ff0ffffff900aaae4fffffffd450aa4adfe8fffc0ff53fff3ff0ee6ffffaffff6ffdbffffffa
  | 0, 8 => 0xf0a3027cd0d3855f3d34bcfcaa4adfe8fffc0ff53fff3ff0aa4adfe8fffc0ff53fff3ff0f0e38268f0f2055f3f3cbcf0000006ff5551b55535143ffff5fd26ffff53ff5fffd4ffffec67ee7afcfb6dddbfbefefafffffffffffffaaacaebebaf
  | 0, 9 => 0xf0e3827cf0f3855f3f3cbcfcf0c2827cf0f1855f3f3c3cfcaa4adfe8fffc0ff53fff3ff055fd2497ff03ff0fcfc0ff0f0f7ffd83afae7aa0caebc303a556a26bf0f07555ff3c7cf3a0020268d0d005553d343cf0fffff900aaae4fffffffd450
  | 0, 10 => 0xf1c7d830f0c7aa0c0c34303000000000000055535141450a00002685050055535143cf00f1c7b7c5a5dcaa0c0c368acffffffffffffffffffffffffaa4adb68fafc0ff53fff3cf0fffffffffffffffffffffffffffffffffffffaaacaebebaf
  | 0, 11 => 0x55b520170003f00ac000c00ffeeffb7cfaffcfffbffffcfce0638000a0a2055d3f3c9450fffffffffffffaaacaebebafaa4adb6822fc00f0327f00f0ff900fff5551bffff5143fff55fd2497ff03ff0fcfc0ff0f000006ff5551b00000002baf
  | 0, 12 => 0xf0e3827cf0f3855f3f3cbcfc55fd2497ff03ff0fcfc0ff0ffffff900aaae4fffffffd450559004975501bf0fc5003f0f000000000000055535141450f5ffa6fffff3ff5ffffcffff55b52497dd03ff5ffd94ff5ffeeffb7cfaffcfffbffffcfc
  | 0, 13 => 0xffdadffffffdbfffffff3fffaa000fe855500ff535143ff0e0638278f0f3055d3f3cbcf8aa4adb68fafc0ff53fff3cf0fffffb7cfaffcffffffffcfc0a6ff900aaae40a00aebc00055fd2497ff03ff0fcfc0ff0ff0e3827cf0f3800a0a28a8ac
  | 0, 14 => 0xff900fff5551bffff5143ffff59006ff5551bf5ff5143fffee6ffb78faff4ffdbffffcf8ee6fff32eeef6ffdbffff6dafffffd97ffafffffffffff5faa4adfe8fffc0ff53fff3ff0ffb76fffdddbfffffdb6ffffaa4ad917aaadbff53fff145f
  | 0, 15 => 0x119006ff5551b00240002baffffff900aaae4fffffffd450f0e3827cf0f3855f3f3cbcfcffb76d97dd8bfffffdb6ff5f55b52497dd03ff0fcd80ff0ffaebdffcffff8fff3fffbffcaa4ad900aaac0ff53fff145055fd2497ff03ff0fcfc0ff0f
  | 1, 0 => 0xf5b726ffddd3ff5ffdb4fffffffffb7cfaffcffffffffcfcf0e38000a0a2055f3f3c945055fd2497ff03ff0fcfc0ff0ffffffd97ffaffaaacaebeb0f0f146d830d087aa0c0824303fffff900aaae4fffffffd450aa02db6800fc00f0303f00f0
  | 1, 1 => 0xee6ff900aaae4ffdbfffd4500f376d838d8a7aa0c8a2c303f0e3027cf0d3855f3f34bcfcaa02db6800fc00a0002b00a00f738d83a5a23aa0ca288303fffff900aaae4fffffffd450ff900fff5551bffff5143fffffffffffffffffffffffffff
  | 1, 2 => 0xfff38ffff5f3bfffff3cbfffff900fff5551bffff5143fffa04a86e8fff00f553ffc3ff0aa02db6800fc05f5353f14f0f0e3827cf0f3855f3f3cbcfcf5b726ffddd3ff5ffdb4ffff50e10014f003850f0f00bc0cf0e3827cf0f3855f3f3cbcfc
  | 1, 3 => 0xfffffb7cfaffcaaacaebe8acee000ffa55512ffdb5143ffafdb76effdddbffdffdb6ffff0a085d800f0c0aa000c30300ffffffe8fffe4ffffffffff000480480ff000f050fc03f00ff900fff5551baaac0002baff0eff27cfaffc55f3ffffcfc
  | 1, 4 => 0xf5ffa6fffff3fa0acae8ebaf0f5cfd832f2c7aa0c2cb4303f190027d5051955f75143cfdfffffd97ffafffffffffff5fe06ff278faff455d3ffffcf8f5ffa6fffff3ff5ffffcffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1, 5 => 0x11900005000095577514145555fd2268aa524f0fcfc0d4a0f5f7a27ff0f3f55fff3cfcffaa4ad900aaac0ff53fff1450f0e3827cf0f3855f3f3cbcfcfffffffffffffffffffffffffffffb7cfaffcaaacaebe8acffffffffffffffffffffffff
  | 1, 6 => 0xee6ffffaffff6fad8febffaaffffffffffffffffffffffffffffffe8fffe4aaacaebeba0f5fd26ffff53ff5fffd4ffffffffffffffffffffffffffffffffffffffffffffffffffffffb76f32cccb6ffffdb6f6da55b520170003f55ff514d45f
  | 1, 7 => 0xaa4adfe8fffc0ff53fff3ff0ff900fff5551bffff5143fffaa4adb6822fc00a0026b00a0ffffffffffffffffffffffffff900fff5551bffff5143ffff5b7227fd0d3f55ffd34fcffffb76fffdddbfaaac8a2ebaf55b52497dd03ff0fcd80ff0f
  | 1, 8 => 0x55b52497dd03ff0fcd80ff0ff0eb927cf2f7855f3f7dbcfc000006ff5551b55535143fff00480480ff000f050fc03f00e467a27af0f3655dbf3cfcfa55fd2497ff03fa0acac0eb0ff5b726ffddd3ff5ffdb4ffffffffffffffffffffffffffff
  | 1, 9 => 0xf0e3827cf0f3855f3f3cbcfce00002785051055d35143cf8ffffffffffffffffffffffffffdadffffffdbaaacaeb2baff0e3827cf0f3855f3f3cbcfc0e6ffd82afae6aa08aebc302ee6fff7afeff6ffdbffffefafffffb7cfaffcffffffffcfc
  | 1, 10 => 0x55b52497dd03ff5ffd94ff5ff0e3827cf0f3855f3f3cbcfc55fd2497ff03ff0fcfc0ff0ff0e3827cf0f3855f3f3cbcfcf0a7627cd8dbc55f3db6fcfcee6ff900aaae4ffdbfffd450ec67e800a8aa4dddbfbed450f0e3827cf0f3855f3f3cbcfc
  | 1, 11 => 0xf08c727c5a5dc55f35d77cfc55fd2497ff03ff0fcfc0ff0ff5ffa6fffff3ff5ffffcffffee6ff900aaae4ffdbfffd450006ff6fffffff0000aebebaf000006ff5551b00000002baffeeff900aaae4fffbfffd450f5f7a6fffdf3ff5fffbcffff
  | 1, 12 => 0xfffffffffffffaaacaebebaf0f100d8305003aa0c0000303ffb76fe8ddda4ffffdb6fff0fffffffffffffaaacaebebaf55fd2497ff03fa0acac0eb0f55b52497dd03ff0fcd80ff0f5fbd7d970f0ffaaac0c3c30ffffff900aaae4fffffffd450
  | 1, 13 => 0xe0c7d820f0c6aa080c3430255b524970503f00ac000c30f55fd2497ff03ff5fffd4ff5faa4adfe8fffc0fa50feb3fa05592d49755adbf0fc52b3f0fff90090000000ffff5141450aa4adfe8fffc0ff53fff3ff0ff900fff5551bffff5143fff
  | 1, 14 => 0xf080027c5051855f35143cfcff900fff5551bffff5143fffffffffe8fffe4ffffffffff0fffffd97ffafffffffffff5f446d2000aa024f0d8fc0d400ff900fff5551bffff5143ffffffd2fffff53ffffffd4fffff0e1027cf053855f3f14bcfc
  | 1, 15 => 0xf0e3827cf0f3855f3f3cbcfcfffffb68fafe4ffffffffcf01f9c7d870f0cfaa2c0c343075ae15914f00f85af0f03bc0cee6ffb78faff4ffdbffffcf8feeff900aaae4fffbfffd450aa024fe8ddd80ff53db63ff0ffb76fffdddbfeeeecb2fbef
  | 2, 0 => 0xaa4adfe8fffc0aa00aeb2ba0a04a9268f2f405553f7d3cf055fd2497ff03ff0fcfc0ff0ffffffffffffffffffffffffffffffffffffffaaacaebebafee6ff900aaae4ffdbfffd450006ff000aaae45553fffd450f0e3827cf0f3800a0a28a8ac
  | 2, 1 => 0xf0e38483a5a2355f3f3c9753f0e3827cf0f3855f3f3cbcfc0f1c7d830f0c7ff5f5d75753ffffffffffffffafcfebffaf006ff000aaae40000aebc000006ff6fffffff0000aebebafee6ffffaffff6ffdbffffffa000000000000055535141450
  | 2, 2 => 0xffb76b7cd8dbcffffdb6fcfc5aa95d940f0f8aaa00c3830cfffff900aaae4fffffffd4504e2d7d920f0f6aa880c3c30a55dad017aaadb00acaeb000fb1d2826df0f095577f3c3cf5fffff900aaae4fffffffd450f0e38278f0f3055f3f3cbcf8
  | 2, 3 => 0xffb76fffdddbfffffdb6fffff0c8927c7275855f375d3cfcfffff900aaae4aaacaebc0005fb56d970d0bfaaac082c30fffb76fffdddbfffffdb6fffffffff900aaae4fffffffd45055fd2497ff03fa5afad4eb5f55f52497fd03ff0fcf80ff0f
  | 2, 4 => 0xfffff900aaae4fffffffd450faebdffcffff8aaa0aebabac55b526e85552400ac000eba0aa252fe855524ff53514fff0ee6d2ffaff536ffdbfd4fffafffffffffffffffffffffffff1f3827df0f3955f7f3cbcfdfffff900aaae4fffffffd450
  | 2, 5 => 0x55fd2497ff03ff5fffd4ff5faa4add80ffac0ff53fff3f50f59006ff5551ba0ac0002baf006ff000aaae45553fffd450ff900fff5551bffff5143fff55f52497fd03ff0fcf80ff0ff0e3827cf0f3855f3f3cbcfc
  | 2, 6 => 0xfff7effffdfbffffffbeffffee276ffadddb6ffdbdb6fffaf0e3827cf0f3855f3f3cbcfc44252412cc036d0d8d80f60affb52fff5553fffff514ffff559000170001b00ac000000ffffffd97ffafffffffffff5ffce7ee7efcfbeddfbfbefefe
  | 2, 7 => 0xddb76eb7ddcbffcfedb2ffcff590027f5051b55ff5143cff0f1c7d830f0c7aa0c0c34303004890002224000002490000ee27ff7accff6cfcbcbff2faee27ff7accff6cfcbcbff2faf0e3827cf0f3855f3f3cbcfcffb76b7cd8dbcffffdb6fcfc
  | 2, 8 => 0xf5ffa6fffff3ff0fcfe8ffafcc276e7accdb6cccacb2f2eaf0ebd27cfaff855f3fffbcfc44652412fc036d0d8f80fe0affd28ffff5f1bfffff3c3ffffffff900aaae4fffffffd450fff7effffdfbffffffbeffffee6fffb2ffef6ffdbfffffda
  | 2, 9 => 0xf0e3827cf0f3855f3f3cbcfcffffffe8fffe4ffffffffff0ffb76900888a4eeeecb2d040f0e3827cf0f3855f3f3cbcfcec67ee32eceb6dddbfbef6daee6ffffaffff6ffdbffffffacc276efadddb6cccacb2fbea0f1c7d830f0c7aa0c0c34303
  | 2, 10 => 0xfca76e7edcdbecceacb2faeeffffffffffffffffffffffffffffffffffffffffffffffffff900fff5551bffff5143ffffca76e7edcdbeddfbdb6fefeaa4adfe8fffc0ff53fff3ff0ffffffffffffffffffffffff035891812324122042490101
  | 2, 11 => 0xfaebdb7cfaff8fff3fffbcfcfffffffffffffeeeeefbfbefff900b7c50518ffff5143cfcfffffffffffffffffffffffffffffffffffffffffffffffffffff900aaae4fffffffd450ee6ffffaffff6ffdbffffffa55fff497ffafff0fcfebff0f
  | 2, 12 => 0x44252497dd03fc0c8c80fb0f0f1c7d830f0c7aa0c0c34303ec67ee7afcfb68888aaaeaaafffffffffffffaaacaebebafaa4ad900aaac0aa00aeb0000ec276e7adcdb6dddbdb6fefacc676e32fccb6dcdafb2fecacc276effdddbfcccacb2fbef
  | 2, 13 => 0x55fd2497ff03ff0fcfc0ff0f55b520170003f00ac000c00f119000050000900240000005f5fd26ffff53ff5fffd4ffffee27ff7accff68a888abe2aacc6f6eb2ffcb6fcdaff2ffca006ff000aaae40000aebc00055bd24970f03fa0ac0c0c30f
  | 2, 14 => 0xfffffffffffffffffffffffff0c2827cf0f1855f3f3c3cfc0a000d8005000aa00000030000400000f00005050f003c0000638000a0a200000a28800055b520170003f00ac000c00faa02db6800fc00f0303f00f0cc6ffe32eeef6cccaefbf2ca
  | 2, 15 => 0xf5fd26ffff53ff5fffd4ffffff900d975501bffff5143f5fcf376fb3cdcb7eececb2f3cbfffffffffffffaaacaebebaff0a1027c5053855f3514bcfcfdb76effdddbffdffdb6ffff55fff017aaaff00acaebc00ffffffffffffffaaacaebebaf
  | 3, 0 => 0xffb76fffdddbfffffdb6ffffaa4adfe8fffc0ff53fff3ff055fd2497ff03ff5fffd4ff5ffffff900aaae4fffffffd450ffdadffffffdbfffffff3fffffb76fffdddbfffffdb6ffff0f1c7d830f0c7aa0c0c3430355fd2000aa024f0fcfc0d400
  | 3, 1 => 0x6ff5551b00000002baf55fff497ffafff0fcfebff0f006d2000aa0240000ac0c000ffb76f32cccb6aaac8a2e28a0a005900000c00a000030000f08002685050055f35143cf0ee6ffffffffffffdbfffffffffb76fffdddbffefedb2ffef
  | 3, 2 => 0x50505001400fea76ffedddbefffbdb6fffeee6ffffaffff6ffdbffffffacc276e32cccb6dddbdb6f6daa0428268f0f000000a2828a0cc276e32cccb6dddbdb6f6daee276f7accdb6cfcbcb6f2fa000006ff5551b00000002baf
  | 3, 3 => 0xcc276800888a4dddbdb6d450aa02db6800fc00f0303f00f0ff900fff5551bffff5143fff55b524975503ff0fc500ff0fffffffffffffffffffffffff0f1c2d830f007aa0c0c04303f0e1027cf053855f3f14bcfccc276effdddbfdddbdb6ffff
  | 3, 4 => 0xffdadffffffdbfffffff3ffff0e3827cf0f3855f3f3cbcfc000000000000000000000000f0e3827cf0f3855f3f3cbcfcee6fff7afeff6ffdbffffefaffb76fffdddbfffffdb6fffff0e3827cf0f3855f3f3cbcfc55b520170003f00ac000c00f
  | 3, 5 => 0x5ffd7d97ff0fffafcfc3ff0f051c24830f007a00c0c04303f59006ff5551bf5ff5143fffddb76e37cccbfcceecb2f2cf5ffd7d97ff0ffaaacac3eb0ff0e3827cf0f3855f3f3cbcfcfffffffffffffffffffffffff080027c5051800a000028ac
  | 3, 6 => 0xee6f6ffaffdb6ffdbff6fffa006ff000aaae40000aebc0000a005900000c00a000030000139811850304922240410105ffff6fffffdbfffffff6fffffffff905aaaedfffffffd455fffffd83afae7aaacaebc303f080027c5051855f35143cfc
  | 3, 7 => 0xaa6ff900aaae4ff53fffd450f0e3827cf0f3855f3f3cbcfcf0c0027cf051855f3f143cfc559004975501ba0ac0002b0f11900005000091135104041555b520000002400ac000c000e46fa6fafff36f5dbffcfffaaa4adfe8fffc0ff53fff3ff0
  | 3, 8 => 0xaa4adfe8fffc0ff53fff3ff0ee6ffffaffff6ffdbffffffa55b520170003f00ac000c00faa02db6800fc00f0303f00f0fffffb68fafe4ffffffffcf0ffb76f7edcdbeffffdb6fefe0048900022240111134d04100a005900000c00a000030000
  | 3, 9 => 0xfca76e32cccb6ddfbdb6f6dafffffffffffffffffffffffff0e3827cf0f3855f3f3cbcfccc276e32cccb6cccacb2f2cafaebdb7cfaff8fff3fffbcfcffb76fffdddbfffffdb6ffff000006ff5551b00000002baf0f1c7d970f0dfaa0c0c3430f
  | 3, 10 => 0xff900fff5551bffff5143ffffeeffffeffffefffbffffffef0e3d27cf0ff855f3f3fbcfcffffff32eeef6ffffffff6daec67ee7afcfb6cccaebafaeaff900fff5551bffff5143fff000006ff5551b00000002baf006fa000aaa240000ae8c000
  | 3, 11 => 0xfaebdfe8fffe0fff3fffbff0ff900fff5551bffff5143fffaa42db68f0fc05f53f3f3cf0f5f7a27ff0f3f55fff3cfcfffffff900aaae4fffffffd450006ff000aaae40000aebc000feeffffeffffefffbffffffef0e3827ff0f3b55f3f3cbcff
  | 3, 12 => 0x11d890052224900242490005ff900fff5551bffff5143fffaa4adfe8fffc0ff53fff3ff0fffffffffffffaaacaebebaf000c70000a0c400000c34000f0eff27cfaffc55f3ffffcfcfffff900aaae4fffffffd450cc276e32cccb6dddbdb6f6da
  | 3, 13 => 0xf185d830f0c3aa0c0c30303cc276e32cccb6dddbdb6f6daaa4adfe8fffc0ff53fff3ff0f0e38268f0f2055f3f3cbcf0006ff000aaae40000aebc000f0eff27cfaffc55f3ffffcfc0f1c7d830f0c7ff5f5d75753ffffffffffffffafcfebffaf
  | 3, 14 => 0xf0efa27cfaf3c55f3ffcfcfcee27ff7accff6cecacbbf2eafffffffffffffffffffffffff5f7a27cf0f3c55fff3cfcfccc27fe32ccef6cccacbbf2caa0428000a0a005553f3c1450ff900fff5551bffff5143fff55b526ff5553f00ac000ebaf
  | 3, 15 => 0xfffff900aaae4fffffffd450cc276e32cccb6dddbdb6f6daee6ff900aaae4eecaefbd040a0428268f0f005553f3c3cf0fffffb7cfaffcffffffffcfccc276eb3cdcb7cccacb2f3cbff900fff5551bffff5143ffff5fff27ffafff55ffffffcff
  | 4, 0 => 0xee6fff32eeef6eecaefbf2caa0638268f0f205553f3cbcf0a06ff268fafe45553ffffcf0ffb76d97dd8bfffffdb6ff5f0f1c7d830f0c7aa0c0c343030a6ff900aaae40a00aebc000000000000000000000000000af5effebfffc7ff5ffff7ff3
  | 4, 1 => 0xf5ffa497ffa3ff5ffffcff5ff0e3827cf0f3855f3f3cbcfc0a4add80afac0aa00aeb0300ffb76900888a4aaac8a2c000ee27ff32ccef6cfcbcbff2daff9c7fff5f5dfffff5d77ffffffff900aaae4fffffffd450a0428268f0f005553f3c3cf0
  | 4, 2 => 0xf0e3827cf0f3855f3f3cbcfcaa6fffe8fffe4ff53ffffff0004ad000aaac00000aeb0000a042827cf0f185553f3c3cfcf080027c5051855f35143cfc54a52416dc03ed0f8d80fe0eee6ffffaffff6ffdbffffffa55fd2497ff03ff5fffd4ff5f
  | 4, 3 => 0xfffffb7cfaffcffffffffcfcf080027c5051855f35143cfccc276e7edcdbecccacb2faee00000000000000000000000055f10497f503bf0fcf00bf0f000006ff5551b00000002baff0c2827cf0f1855f3f3c3cfcff900fff5551bffff5143fff
  | 4, 4 => 0xf5f7a27ff0f3f55fff3cfcff0002d00000ac0000002b0000fff38ffff5f3bfffff3cbfffaa02db6800fc00f0303f00f055b520170003f00ac000c00f006ff000aaae40000aebc000cc276e32cccb6cccacb2f2caf0e7a27cf0f3c55f3f3cfcfc
  | 4, 5 => 0xdca76e36dccbedcfadb2fece006ff000aaae40000aebc000fffd2d97ff03ffffffd4ff5faa4adb68fafc0ff53fff3cf00f1c7d830f0c7aa0c0c34303ffffffe8fffe4ffffffffff05ffffd97afaffaaacaebc30f55b520170003f00ac000c00f
  | 4, 6 => 0xfaebdffcffff8fff3fffbffcee6fff32eeef6aa88aebe28afffffd83afae7fffffffd7530f1c79000a0c4aa0c0c340000f1c7d830f0c7aa0c0c34303aa4adfe8fffc0ff53fff3ff0aa4adfe8fffc0ff53fff3ff0ee6ffffaffff6ffdbffffffa
  | 4, 7 => 0x55fd2497ff03ff5fffd4ff5ff0e386fff5f3b55f3f3cbfff0048900022240555375d1450aa4adfe8fffc0ff53fff3ff0ffffffffffffffffffffffffff905fff555dbffff5173fffffffffffffffffffffffffffee27f90088ae4cfcbcbfd050
  | 4, 8 => 0xfffd2fffff53ffffffd4ffffaa4adffffffdbff53fff3fffffdadffffffdbfffffff3fff55fdb497ff27ff0fcfc9ff0fee6ffffaffff6fedaffbffeafffffffaffff6ffffffffffaf0e3827cf0f3855f3f3cbcfcf0e3827cf0f3855f3f3cbcfc
  | 4, 9 => 0xffffffffffffffffffffffffa0428268f0f005553f3c3cf0fca76e7edcdbe88a88a2eaae50a100140003800a0000800c55b520140003c00ac000c00cf0c28268f0f0055f3f3c3cf0000000000000055535141450ffb76fb7ddcbfffffdb6ffdf
  | 4, 10 => 0x55fd2497ff03ff0fcfc0ff0fee276ffadddb6eecacb2fbeafffff917aaafffffffffd45fff900fff5551bffff5143fffaa4adfe8fffc0ff53fff3ff0aa4adfe8fffc0ff53fff3ff055fd2497ff03fa0acac0eb0ffff38ffff5f3baaaca28abaf
  | 4, 11 => 0xa0428268f0f005553f3c3cf0f5f3827ff0f3b55fff3cbcffff900fff5551bfafc5003fafffb76fffdddbfffffdb6ffff55fd2497ff03ff0fcfc0ff0ffffffffaffff6ffffffffffaff900fff5551bffff5143fffcc276e32cccb6cccacb2f2ca
  | 4, 12 => 0xff900fff5551bffff5143fffffffffffffffffffffffffff0000026800500000000000a0ff900fff5551bffff5143ffffff38ffff5f3bfffff3cbfffffb76fffdddbfffffdb6fffff0c2827cf0f1855f3f3c3cfccc276e32cccb6dcdadb2f6ca
  | 4, 13 => 0xf5b5227f5053f55ff514fcff55fd2497ff03ff0fcfc0ff0ff08000000000055f35141450fca76800888a4ddfbdb6d450a04ad268fafc05553fff3cf055fd2497ff03ff0fcfc0ff0fff900fff5551bffff5143fff004890002224000002490000
  | 4, 14 => 0x55535141450cc276effdddbfcccacb2fbef0514200300007000c0004003aa4adfe8fffc0ff53fff3ff0000006ff5551b00000002baf0f1c7d800f0c4aa0c0c34300fffffffffffffaaacaebebaf119000050000900240000005
  | 4, 15 => 0xfffd2fffff53ffffffd4ffff0000026800500000000000a0ffdadffffffdbfffffff3fffaa024b6800d800f0303600f0aa02db6800fc00f0303f00f0fffff900aaae4fffffffd45055b524970503f00ac000c30fec27ee7accfb6cdcbcbef2fa
  | 5, 0 => 0xf0e3827cf0f3855f3f3cbcfcce2f7fb2cfcf6eecacf3f3caf0e3827cf0f3855f3f3cbcfcffb76ffadddb6ffffdb6fffaaa4adfe8fffc0ff53fff3ff0fffff900aaae4fffffffd450fffffd97ffafffffffffff5fffffffffffffffffffffffff
  | 5, 1 => 0xf0e38268f0f2055f3f3cbcf0faebd900aaae0fff3fff945000252000000240000000c000fffffffffffffaaacaebebaf000006ff5551b00000002baf55fd2497ff03ff0fcfc0ff0f0000027c5051855535143cfcff900fff5551bffff5143fff
  | 5, 2 => 0x5f900d970501baaac000030ff0c2827cf0f1855f3f3c3cfca0400268f05005553f143cf0aa4adffffffdbff53fff3fffaa4adfe8fffc0ff53fff3ff0f0e1027cf053855f3f14bcfc000000000000055535141450cc276eb7ddcbfcccacb2fbcf
  | 5, 3 => 0x55535141450aa4adfe8fffc0ff53fff3ff0fffff900aaae4fffffffd450aa4adfe8fffc0ff53fff3ff0fffffffffffffaaacaebebaff5f386fff5f3bf5fff3cbffff0e1027cf053855f3f14bcfcfaebdffcffff8fff3fffbffc
  | 5, 4 => 0xf0e3827cf0f3855f3f3cbcfcaa4adfe8fffc0ff53fff3ff0cc276effdddbf88888a2ebaf55fd2497ff03fa0acac0eb0ffffff900aaae4fffffffd450ffb76fffdddbffafcda2ffaffffff900aaae4fffffffd450119000000000000240000000
  | 5, 5 => 0xcc276effdddbfcccacb2fbefffb76fffdddbfffffdb6ffffcc276e32cccb6cccacb2f2ca000006ff5551b00000002baf55fd2497ff03ff0fcfc0ff0fffffffe8fffe4ffffffffff0000000000000000000000000ee67effafdfb6ffdbfbefffa
  | 5, 6 => 0x27c50518000000028acfffff900aaae4fffffffd450cc276e32cccb6cccacb2f2cafffff900aaae4fffffffd450ffb76f32cccb6eeeecb2f2cafaebdffcffff8fff3fffbffc004890cd3334900002490925ee6ffffaffff6ffdbffffffa
  | 5, 7 => 0xfffffffffffffaaacaebebaffffffd97ffafffafcfebff0fff900fff5551bffff5143fff55fd2497ff03ff0fcfc0ff0f119000cd1110900240000925ffffffffffffffafcfebffaff080027c5051855f35143cfcf0e386fff5f3b55f3f3cbfff
  | 5, 8 => 0xfffffffffffffaaacaebebaf55fd2497ff03fa0acac0eb0ffffffffffffffaaacaebebafee276f32cccb6ffdbdb6f6daf5f7a6fffdf3ff5fffbcffff55b520170003f00ac000c00ff0e3827cf0f3855f3f3cbcfcfacadffcfffd8fff3fff3ffc
  | 5, 9 => 0xffffffe8fffe4ffffffffff0aa4adfe8fffc0ff53fff3ff055b520170003f00ac000c00f0000000000000050301400500f1efd830fac7aa0c0eb4303ffdadffffffdbfffffff3fff55b520170003f00ac000c00fee276900888a4ffdbdb6d450
  | 5, 10 => 0x55fd26ffff53ff0fcfc0ffaf000004975501b00000002b0fcc276e32cccb6cccacb2f2cafffffb68fafe4ffffffffcf055fd2497ff03ff0fcfc0ff0ffff10ffff553bfffff14bffff0e38268f0f2055f3f3cbcf00f1c7d830f0c7aa0c0c34303
  | 5, 11 => 0xee6ffffaffff6ffdbffffffa000000170001b0000000000fce277f32cccf6cecacb3f2ca006ff000aaae40000aebc000000004830500300000000303aa4adfe8fffc0ff53fff3ff0f0e3827cf0f3855f3f3cbcfc000000000000055535141450
  | 5, 12 => 0x55fd2497ff03fa0acac0eb0f0000048305003000000003030f3d7d830f0e7aa0c0c3c303fffffb7cfaffcffffffffcfc000000000000000000000000cc276e32cccb6cdcbcb6f2daf5fd26ffff53fa0acac0ebaf006ff000aaae40000aebc000
  | 5, 13 => 0xfffff900aaae4fffffffd450fffffffffffffffffffffffffffffffffffffaaacaebebaf006ff000aaae40000aebc00055b520170003f00ac000c00ff0e3827cf0f3855f3f3cbcfc508000145001850f05003c0cffffffffffffffffffffffff
  | 5, 14 => 0xaa4adfebfffc3ff53fff3ff3f0e3827cf0f3855f3f3cbcfcee276ffadddb6aa888a2ebaaaa4adfe8fffc0ff53fff3ff0fffff917aaafffffffffd45f0f1c7d830f0c7aa0c0c34303006ff000aaae40000aebc0000f1c7d830f0c7aa0c0c34303
  | 5, 15 => 0xf1c7fff5f5dfaa0c0c36baffff38ffff5f3bfffff3cbfffe0230278d0d3055d3d34bcf8000006ff5551b00000002bafee6ffd92ffaf6ffdbfffff5a004896ff7775b00002492baf000000000000055535141450fff38b7cf0f38fffff3cbcfc
  | 6, 0 => 0x4890002224000002490000cc276e37cccbfcccacb2f2cf000006e85550000000002ba0fffffffffffffaaacaebebaf0f1c7d830f0c7aa0c0c34303ffff6fffffdbfffffff6fffffffffd97ffaffaaacaebeb0f
  | 6, 1 => 0xf0eb86fcfff38f5f3ffcbffc000006fa5551200000002baa55b520170003f00ac000c00ff0e38268f0f2055f3f3cbcf0fffffffffffffaaacaebebafec6feefafffb6fddbffefffafffff900aaae4fffffffd450000000000000055535141450
  | 6, 2 => 0xfff38b7cf0f38fffff3cbcfcffd80fffff51bfffffd43fffffffffffffffffafcfebffafaa02d90000ac00f0303f0050f0e38014f0a3855f3f3cbc5cfffbdfffffffbfffffffbffff5ffa6fffff3ff0fcfe8ffafffffffffffffffffffffffff
  | 6, 3 => 0xa002826800f00050303c00f0fffffd97ffafffafcfebff0ffffffffcffffcffffffffffcffffffffffffffffffffffffff900fe855500ffff5143ff0aa02db6800fc00f0303f00f0fae38ffcf5f38fff3f3cbffcaa000fe855500aa000002ba0
  | 6, 4 => 0xfffffffffffffffffffffffff5ffa27cfaf3cf5ffffcfcfcaa480fe8ff500ff53fd43ff0fffffd97ffafffffffffff5fff900b7c50518ffff5143cfcffffffffffffffffffffffffffffffffffffffffffffffffaa00090000000ff535141450
  | 6, 5 => 0xfff38900a0a20fffff3c9450ffffffffffffffffffffffffffffffffffffffafcfebffafaa000b68005000f0301400f0ffffaffffff3fffffffcfffffffd2fffff53ffffffd4fffffffff900aaae4fafcfebd400fffd2fffff53ffffffd4ffff
  | 6, 6 => 0xf0e3827cf0f3850f0f28bcacfffffd97ffafffffffffff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffd80ffae4fffffffff50f5ffa000aaa24f5ffffcd450fffd2900aa024fffffd4d450ffffffffffffffffffffffff
  | 6, 7 => 0xffffffffffffffffffffffffffffffffffffffafcfebffafffdad900aaac0fffffff1450ffffffffffffffffffffffffffffffffffffffffffffffffffdadfe8fffc0fffffff3ff0ff90090000000aaac0000000ffffffffffffffffffffffff
  | 6, 8 => 0xfa800ffc55518fff35143ffcfffd2fffff53ffafcfc0ffaffffd2d97ff03ffffffd4ff5ffffd2fffff53faaacac0ebafffffffffffffffafcfebffaff0e38000a0a2000a0a288000fffffffffffffffffffffffff5ffa497ffa3ff5ffffcff5f
  | 6, 9 => 0xffffffffffffffffffffffffaa428fe8f5f00ff53f3c3ff0fffffffffffffffffffffffffffffffffffffffffffffffffffff914faafcffffffffc5c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 845 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 845 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 845 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 845 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 14
  | 6 => 163
  | 7 => 1020
  | 8 => 499
  | 9 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe9863471d903cbcdd8e5536cd186e4fdcf55c439c65dfed9b8dd0726a696d3b3a465b2ef93cdb3778166604917f9907c02452ab0001409ec
  | 6, 0 => 0x53d1aa1f522fbdd74f97e1c44e386a314d04f6b64cf331264a3d75da49c22c7448d5b00c46d9b8fa46cc4d4c4648437e4558d2a7451147d144dfdc1d43c462a9433a39d64289f1954163b4a84145b07a3e0c10933d2ab8d13ba1e85c38f20c2036fbdd8e364602ee3508f9e23142e7383101187d30ef617f2f99132e2d28688c2c7210212c14dabd2a0d106829c11cd42888bb5226cc1f0325862c1923c13350232f8d6f2100b3352091a5ab200b87071fb82d731f4d64901ce117df1b4594e01a73430219ce11a518e6071c1879b2c41697420c13e79d8d13075f69115d40521063e3d80fe8df910e1ab1a0075a15f8059b8de904a28f48046a92d601e21a6a
  | 6, 1 => 0xc70893f0c66b68c6c3df6008c28c3965c248bde9c14d4ac5be901873be4dc048bd2b406cbc7c59d0b798594bb66921aab65fc1a6b4e7f2aeb40e5d84b2536edaac713025ac67dc45a8a73e98a7e18708a7b02781a76556e8a4b886c7a3bf5acaa257ab6aa1b4b0e5a1ad76c49f9b539398db424696a2412b92d58e3a9040caac8fdfaf128f8ff5a18c9852738c3806d3893f88e088ff037c86eba57381998be9808fc40d7fab7d917dc1bb757c3ffca87bff4cd57afbbb8d79c0691e78069d206feca6b06f930b7c6a01ee9269de05de65b2272d646de612644d78e763face0463afa008634c144f60373c28601b9ea35f48f3fc5c6b55535792a598573442c6
  | 6, 2 => 0xffb3482efd925305fc8ff7dbfc4e11eafacd380ef85052e2f74b0d6af26e8c91f1db246ff185ecf7f00b7391ec2265b6e8dffbfae34217c4e25d49abe0faa10cdd416c6adc3103e0dbcbd794dba7761eda72d458d847f1a2d844ed72d3821434d363ba75d2e66c4fd14fa6c8d0e9fa4fd08205b5cbcf7430ca549a3bc95022a9c9231310c8d5fc1fc7508212
  | 7, 0 => 0x1184775f1167acd011538e0b114521371101aadf1063e3d80fd4a5750fd0eae90f9bb3750f544ec70efaac110ea00bde0e9bbe830dcbec5d0d69f8b30d1898a10cde70a10cd582ae0ca0f5270c51f0e90c1a8ae60be626c50b9916730b20270b0a91bd830a61ec200a57795009e409670975d7d2092ba00008ff05a508eb01b3083b5b8507fc343f07cfc75b07a8ecb8076ca8b5072b8fbc06931115067b72fa062a64c905f4b6be057547160562d82e0538722e051836b904c9cdcd04bc783904b784ae0469870f03e6b51d02df34f902bf725f02af43b6029260bc0286d2bd0218019b0133703400ddacaa00d8554d008c89e70074a1c2006f4674002483ea
  | 7, 1 => 0x1dcbd4a91d9db5ae1d6063d91d5ce7251d1043301caf01861cadccc41c3db6211c1b4f211c0f84c21bbca6341bb5f8361ad7126d1acd78dd1abab8251aa030a61a7d1fc819a37236195e111b1931313f1910df2a190d62d618a9740018780cfb1874ded0184d54f618485866181c0ca317bf34b417b36b47175808f017115e6916db87d516d5435716940d8a16658c1a166030cc165777131615c02c160187df157da31b152e33751525feb91524509814d4142d14a27132148bcc92146759381455064214368de213ef030c13db80c413cdcef513b00445137d159a13525e1412e3be4f1268610c12344f2212210860120d0f3e11ec4a09119b4df5118e29a2
  | 7, 2 => 0x2fab20bf2f4da7b62f266f2c2eecde952e9e47712e8bd2fe2e51cea52e44bd4a2e30869a2e2d98992dc2b55f2d457aa52d4018832cdd6e902c76e7bc2c0bc31d2b46e2812ae9ebb229529a612931c029291bb89a2899f5ac287a1f8428727a44283e1289278b7ca527658a0527240e7a271082a326cf67d32650a4c8260300c025fbf88525e8860825c8bcd825a9658c2592bbe8252993fe24dbb8c02490f636248f15d7247d0fd323f4142323977c0c238c1e282303c0fb2273fc4021e0260021aab8b821811b9d216f511920ec656720e552502095c482208cfc25205b4efb1ff036351fd811c61fb9757b1f111cbb1e8a09ba1e54eed61e4bb9171dd37b56
  | 7, 3 => 0x403878c83fe06fdc3fd7371e3f61959f3f4384b93f0ca2f23e76e4f93e2525023d7fd1de3c74cccf3c01a6cb3bd1a9983b8dcaae3b7ba0d23b708dfe3abf5c353a6dfa2b3a2551873a15bdcf3a13611739fd135939c351b3399a680e398866643927368d39170b0e3823a33e37e6fc04377d3bda3734ec3337235dc3370cfcf836ee023836e9b4de36a54b323652973f3605e44435d2ac5935ab76f53582d56734ee810e34cc2cbc348fe268344473dd343e2e1c3416267d334bd9f5328d461d327d376f327c845f326985013229cf8a32041ec831e4291431cb1f3231a30c973164e7e83151dea330cdbf4d30be633530b1fb2c308333002ffdb8462fce003c
  | 7, 4 => 0x5442c4755422d80d540b8bee53f4d42852f635d452f5349d529eb812525f7f1351fe637951f84f4f51d60f3151a7b9e0517586c7512a4ed850ffbcde50bcc39950163bdf4e0b11554de93e584d5727714d3320ad4cdeec904cd089404cb89b3b4c9f76b04c76b6584c350c634bf6ce9c4bc22b444b4b224f4b1db7e34b0b215c4af6c6034ad4bf8d4abd17144ab3b23d4a4c44124a38b83b4a1cc89e49880388490a59da48d96bda4803ee5846e4585b462bf693461e398f459b72df459003fa4567e38b449786b1446036eb444e344d4434ab20441b8145430b56ff429614b6424ae69e4238d4a84224551741ac32314173eeaf414c2a24412e2e31404261af
  | 7, 5 => 0x6105ed1760da198d60ad96c6608021b66073d7435feac0205fe2f2035fd6473d5fc444005f4ccf1d5ef28c9d5ec9c80b5e91c3d35e087dba5e0501665dfd2e695ddd122b5dd98a345d81b6995d448e255d2738d75cbea7345cb9cc0e5c8581a55c7b3edc5c4423e25c35b7855c19f3645b8ca6ef5b50d13e5b4f15a35b2601d15b255c2c5ae63bb05a5d21cb5a3f1ea55a25d2055a1bef2859fde2ca5991b0c85913636a58ff5b2158abd5f65821f3d65801c42a57b36da457896fd0575a398057105f8757070c4f56c64e4356b3893556740f8d56650c99563cbfc75627727b55d15a3455cf124055be50ef55a56d07555fe04f555b6abc54d37ec05443b3ae
  | 7, 6 => 0x718e101471258e1070f2bb8470eaf74670abd6ca705096566fe18a426fb99b076f703ef46e295eb96de78ef06d1c5fc06d0f56f16d01e5086cd6c8606cc2c48c6c8448876c3342826c15e9156c0ef7276bc734426b0f69a26af397156ac05b686a9dabb86a40c5b76a37693269fc764669840b4f68c920746889e073684275cb6810f87c680d38bc67bc2ba967ba188f67b8fd81679e9220679d2e7c67886c83675ce0b8672a9d2f66afd555669d7bca667c5d7c6604f7c46602c52a65e403f765cee4de65a0717364e7d4c564cfb056649c16a863e0daa3638280e9632f3cb562d1bbfe62ccf2c462c37339627e3655625000bf6248593a614187b861072352
  | 7, 7 => 0x8411c8bc83e2b03383d5cc5e83bdb7d7836a57f883420aeb831cc39282d3d6e182bd595882a18ab28285c691817ed1338141899c8130b352812d36fe7fefb15a7f0d5c5f7e774b3b7e36f1407e1f40d17e1641fe7e09bf007dfe23147deab6337d4e079d7d4424c07cd451587caee35a7ca5710b7c8e66227c6316e47c049b887bfd909a7bf5e21c7b35cfc17b2246947b1567537aa4048c7a9af9cf7964f55f794141fd78cfeaa478af36c178975718787a04a678273e62769aab27768628ac7664c19b764ed88176497d33762e75cc75a999bc7567283f74fe44c974ae44da746f14e6741abbac73a2ad457395e60172d47e9a72b66a12729972dc72226be5
  | 7, 8 => 0x949f996d93f2783893dbdd1893d1fa3b9309bfda92bd1b4392b8edad928f374992581d029254013c92043f4f91c827d0919a97cf915194519126fbd29117501e9114064c9110daea90c31ddf90c20f4b90a7af9c90892e689085ce4d8ff2cada8fea9de18faa386b8f212ce38ed7b53c8e6aeefe8e1bccad8de891008d4c72af8d31ab898d0962348b8c1a448b5a150b8b4205528afb01f28ad60a1f8abe55c88a6c67b38a4cadd08a3d581089aeb17089a81592896d434e8955c375890c398f882df26788100a5d87f7e5ee86f0d143868ac88b864f6fe985eba8d18563dec38561294c847a429d846c584a846045eb842f58ea842ce8478422344c841b5931
  | 7, 9 => 0xa2d4b0bba2d128c4a2b7fc6fa23591f7a20951b7a1ff49c0a17419bfa13bc272a10bcbd8a0b572eaa0285a42a01da061a00816c69fdc60179fa9bde39f9a0f0a9f2cd1209f28fb8b9f15a4db9ef5ef599ef5815a9ef135449ee8402f9e9ddfd89e85bb699e57715f9db3b2ca9d94ea5e9d8085719d693aad9d1eedb49d1992669d09b6859bab27c59b8fb2109b79574c9b6fb6219b69b2ca9abd2e659ab5ef7f9a63a1d99a5746929a53094c9a3a2cdd9a1f044199d39a8b99c2e0bf998be1649971b2cb993fbe53993a6305991a769d98d1cf5498c5d58397be88cd97bb0c7997acbdb1979656a297457b0a96be1b9996908a2095e27266950520b694e31450
  | 7, 10 => 0xb720f2d4b69bac16b5f18713b5baa69bb57b861fb4f05d68b4b13997b3a760c3b398956eb350a29bb34acaf8b2e488ceb2df2d80b2b73e45b257ff9eb2551fadb1aaa775b17be717b16a41a4b14d27d4b0a24d24b050b63ab032b5edb01a02feb00e4f49afff8846afeeef04afc067caafa175e0af5fa4cfaefb7690aef18a41adc0bf04ad78068bad4bf114acc838f7abe01b03ab951a5aab88b128ab4a57d0aafa63baaaa6637ba9cc75e1a9979555a993b538a9873909a964a337a93de178a8338574a7df69cca76b286fa74de5aaa7149313a6d67604a67bea5ba6746854a644f92aa4cde5cda4a9a228a476667ba454e127a3c6529da3120dc9a2ed63c6
  | 7, 11 => 0xc57678aac537b708c506b13dc4e94653c46b04dbc463f80ac44bc600c439c78cc403ad38c3f6374ac345d5f9c33e592bc26c7280c21db6f2c1e6d52bc19d0f9bc18604b2c1816788c177af10c15ab574c132c639c1275bc5c10ff2eac041c7fec03691f8bfc0ef26bed35d5dbebb03bdbe3befbebdde2517bdc78934bda6d551bd7b3ee4bd71a336bd67066dbd482c64bd343ab3bd26e0acbd0f724abcd2cea5bc62989dbc42ac35bbacd4a2bb9ae583bb8b5491bb77a7e4babe8c3abaaa81e8ba286b0cba28122bb98de3f4b966b376b9012b50b8c36772b89f86c5b89c9b0fb89a4bd5b8326cf4b7ae08a2b7abe818b7792821b777c4cfb7599c14b739b4d9
  | 7, 12 => 0xd3804a83d3628d8ed350b9d6d303e4a1d2f06e18d2d081b0d2b03036d24a3b68d1d670efd1b7081dd17678aed168923cd14c61b5d0e8f49cd0aad1dccff30c36cfb91ec9cfa4cb5dcf9586dacf5d67b2cf34f6a0cf1008b0cefc612cced100d5cebd4ff2ce85770ace229952cd97494dcd88a925cd3d5fe9ccbbead0cc700e40cc63f5ddcc493475cb82671bcb7e32e3cb7a328fcb3a170ecace491fca82e4d1ca5cb037c9e5c2adc9dbe0cfc9544dabc952a32ec90df1b9c909674cc8844109c871f6cbc861f688c8024131c7f61b65c7dde41ec77d6521c74dacedc7248ca6c6bb0aa1c639282cc62dc337c627700cc5ff39a1c5fce653c5f95e5cc5c6048c
  | 7, 13 => 0xe0f8803fe0efbecce0cf0ae9e0cbc117e0a2eb0ae099d8cedfe41a30dedfcd84de6f68a2de13fccdde0c226bdde76f7bdd1950dedd191330dc8ee90edc8abbcedc77b289dc3ecb7bdc1e7956dc185a64dbdf2e83dbc2816ddb8b9fa6db89aee9db8828b0db640746db43e105db321b75db126aabdafe5c63dad63e3adac79d07da925f1dd9d3ab74d9541a87d8ab8c6dd818a4a0d7d96f2fd7c9d0fdd7b762f6d7a28d68d786c149d74fbb92d74b9fccd723b091d701831cd6ecf6dfd6dac6d3d6cf9d79d64e0e02d621e117d61e9a62d6076318d56c63b2d56132d8d4f9c91cd4d75b0cd4a41cafd46bfa92d42cda16d40fa247d409145fd3b1d570d3984e2a
  | 7, 14 => 0xf0771b39ef6f60e6eefdf988eec41471eeaa9cb3ee6744aaee5ea42fee5c41c7ee543b65ee2afce0ed8598dfecd6a87fec953893ec48cf8fec3446d8ec319ce4eba62559eb8a2c20eb7388ebeb5b6847eb31f22aead661aceaa59ab9e9f35729e9dfcb52e9c6fc6ce9615dc4e95de944e9056eb7e8d49d57e8bdf12de875cb50e804970ae7e1bd1ee776ca17e73c13c8e6e25abfe6d02b6de692b248e6036a68e5eb0704e5ba54d6e574d706e56d3d5be54b256de54a75b3e53c10bfe4d3fea7e4c54533e4ae3a4ae482eb0ce43165f4e42b15fce3d1af63e3a2571ce353018ae349c04be2d72b5fe293de15e24d3f82e22c6feae2269ec9e218e413e2134819
  | 7, 15 => 0xffdf9f6affa51c9eff6babe3ff68985bff5e4a71ff3d0c90fed01455feb05e48fe9888c1fdde9c9bfd9364acfd3b8b21fd1e2335fcef2995fcd99326fcd4e632fc09642efb762a92fb531aaefb48ea22fb3c0fc5fb28c0b0fb10c087fa77f12afa73d564fa66a168f9bce6f2f946cffaf93ef3d4f906bdb1f905cab7f898d06bf882ce78f7c7322ff7b43823f7aedcd5f77d9447f766e720f75ce064f727ae49f6be1b59f68ac326f6819ca5f64e45d9f473714bf4668ef8f3e928d1f3e0c51df31cbe89f2d5091bf25d2c38f25056e8f23d4da3f20a2c41f1f919cef16413b5f1558e16f0f52b22f0efa983f0a226bd
  | 8, 0 => 0x1aea0a4d1ab270b818f6971718d249fc18668b0217d0b1b8165c071913f182571398ef50133beb4813172ba71306919e127e0843121250461203cd3d11aa665d0fd78a7a0fccaf800f597a970f3ad1d20f0eb80d0e0815b50dd52f760dcb36fc0d82bce40ce9471e0c96cc030c773f860bb540450adca4e30abeb7b10ab35a530a7b81a90a7084620a6e173a0a4627ff0a39349c0a332f510a2c1565088e2d4807db97c8078e7200074f616d074f5184072b442106f85203069910f8068a0226068504fc05dedabf053879fc04c06354048b09aa0449746d030b9f2e02b2e7c002aad2c5029f3d0301dbcf08012c952500e490f200e34df100ddf2a30028e6e6
  | 8, 1 => 0x35a63ddb357b370535758c3a353ad8eb351f28e73517af45340a2dc333fa8a6f3281b02f321af59831cd2cc231a90883313616a930290db42efb36e42ee480802e5e87332d964cd22d616a342c76797b2b7606152b44983c2adb030f2a7f57d22a709c152a4383fa2a03bd0c29c1469029bd37e229ad3a94298a64c92946da27292cd5a028f77bf62770017727335ae826e82b012629e4ba25c7729b254a64ef24ebbc022406283b2386ef3923771c9923511c7e22e9472922cbe4a522a83ace224ab55921bca9592192b39b216a7a5e20fe59dd20413c611f6c42e51f598dcd1dedaf2f1cb620801c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed5
  | 8, 2 => 0x54b439e8547a381d53af9a6d520cb6185169f3c25146eedb4fb656414f3dc68f4f23b3f54ddd2f934c3413564c197ce34beff0934b8bd086498803884982a83a490f85aa48729a8747aa8650465f8381460f732745c4a49d455186bb4518904744bce07c4424224d43ef3faf43007ac4429c681a4273a13c4231548841063c8740fbaa51404f1c0b403c12c6403b100f3ff68f7c3f96d4a93f22939f3ef803273e95daab3e26646d3dd234a33d79f0be3d5b38783d421e443ceb48163c5548163bef7fd43b7a38d33b6203c23ac240543a93fdb63a909cad3a5d6d8d39def1f939b5888338e1339038066d9637839df3375cae6737599ab236b8da2f36749073
  | 8, 3 => 0x72973ea37265fc27724be98d722f1a6071df6540716e180b706ee5426ff842d26fe334a96fdeeb236f18262b6efb5b9c6ecdba586def1a866d9071996caaddd26c3fb0cc6c2af9786c21c35c6bdfc9916bd100ab6ad2bbe86a9ca6ba69dfb634696c7d4d689a8b93687be4eb686b79bd67c383356718f764670c27f9668492776673a3f365b7cff0659bd6d4658d4dec64fe0ced63e0daa3632cf89861cbcfb86123ef47611f4c9560e283725faa0f485f0070025ec4e5225e6fdd7c5d9313835c99a7b05c0969285b642e405a07587a59e10fc7583fe4dd57fe302e57b36da45709eed657071c3856f6dacc563eb45255ce8c7e55b0691a55802c5955432b30
  | 8, 4 => 0x90bff9e990bdf752904481bd8f532f108f07ff298d8d8c8c8d6196138c564a1f8b44b64e8af104c38aebb8cd8abc432d8a1e349e897f98c8896c6154891d8b738916220788f3d1a288e0c85d88d9bf08887d9a7e87eccaff878f7c0085a5fba68533b15685096e7584cb225e848e7339847d64f584515c628338b34d82d244e082af41db81c436db8160916380bf2f298059a252800163fe7fd0a08c7f3218677f19460a7e22d36f7ddf8e827cd1c3137c5139427c29ac4f7b4906297b2665c67b0410d47a73dcc57a72d5957a32246e79eed83c79eac4a478e8b0d57703944875a3384475835276757c98e975001a6b7433b9e774202eff73f2d57472de8bd9
  | 8, 5 => 0xb6074455b5f3d32ab428e0a8b1209a82b07cfb78afe6373aafb0dd90af18598aaec60e88ae13f666ade478c5ada8e087acd12ef0ac905a35ac0707d9ac03c689abd1ae2fab24231ea9873909a8b166afa873edcca85be6eea854886da8249728a7b6a8d1a7a52599a787170ba7325707a6c36e48a641cd3da5e1048ba595d4a4a4c972f6a4219285a381d7eaa34944c9a2bcd0bba250b03aa1798e489fe86e8d9f796eda9f7083209f665d639ed6f20d9e7342159e6b37349d9b0b2d9d1eedb49c0081ff9be8037b99601a5b98a02c33988a940b976cea5a971b0b0c95cf9faa9575775e94964da39422854892e93b1e9223913491b43b41916cbbed9117501e
  | 8, 6 => 0xdc400327da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d702bf77d6069045d5785759d4029aa7d3261dd9d12c9509d0a04b2cd0198869cfe18f39cf2bfc21cf1e1ca8cdd866edcd8669b3cd75390ecd087d4bccf611f9ccc2315bccaea0ebcb4cccc0cb0bf4d2caea6e3dcad798a1caada87dca61dc07c9eba3e0c6961c3bc5d12534c5abd254c57678aac541960cc4724e40c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc1c961a3c1c2c016c1a17268c18d666cbffa6377bee9bc69beaa9bedbe46a967be447e4cbe3cff8dbde04f65bda79e73bc493651bbe65413bb314856ba5dd02cba193071ba0fad65b917cd8fb8d96746b883a0bab873dd03
  | 8, 7 => 0xff59cf87ff1600c5fe02d276fd7c02acfcd07d12fb7f6cb6f921b10ff889789af83aaf27f7e6f7f4f7965a78f6b1a46cf4ea3e47f4d53b27f4c26ffbf4a87c20f3e99500f2d2750bf2cdd8a2f1c13b9ff16dda4df110d2ecf1009c85f0fd7c3cf0fa02bdf0cb414af0c94cbff09d6ea6f02010b5efced22eed235708ec49cb77ec02065ceada512ae9ece1f0e9c11186e955a311e90c618ae7b46f4be7484ecae646e807e642a797e5b9d19ce4f1973be48cb912e2b31bb3e1daa23be10884fde079795be052c65fdfb9ecf3
  | 9, 0 => 0xdac79d07d292fa8ecbc2a3a1c439c78cbe137c31b2f317faa31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3dd5d1c115d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3c22a1004a20000080615083000000000100202e067454201003c22a1004a20078454200944008433a2a100800e067454201003c22a1004a20000000000801014a33a2a1008000000000200405c0ce8a8402002519d15080400
  | 6, 0 => 0x6218a4000035188354c0000c4200809800000042080200001380ca286000000000000004000000040080800002645420000228c622a600000000e420800002a1004a180000003010d200001a88c1aa6000067454200c00008430084980000004200620000228c622a60000000000000040000188601000009c065143000000000000002000000020040400000000000080058300d430000000000000020030012310c00006e0322a1800011463115300000002a1284000020185420c00006e0322a1800010c6510d300
  | 6, 1 => 0x20027019450c0000002128410000000000000010000000000002000000000000400ce8a840180000dc164803000021a841006000043194434c0000840b240180001182008130000000841004000042508200c00000000000000000000000000100388609806000015080250c00006e0b2401800019d15080300000806c08260000000c0310800004e0328a1800010820016300000000000000200470d5350c0000402102a180000dc0645430000228c622a60000000000000040000000000008000000080101
  | 6, 2 => 0x2102c9006000000000000004008632886980000000000000100000000000020015108250c00008403440180000000000000100218ca21a6000000000000004000721040180000801509430000000000000020067454200c00000002c621000008042006300000000010020200314c0310c00008632886980000dc06454300000a8401286000067454200c0000000000000080000028c4200001b80c8a8600000008021080000000000000080000008c420000000000000020036108214c000000000000008000000080101
  | 6, 3 => 0x23284100600000000a4208000084208401800000042002200000000000000200470d5350c00000001c62100000000000000000000000000020045108200c00008e1aa6a180000000000000100000000000020027019450c000000000000008011463115300000000000000200310c0058c00006e0322a1800000061508200001880d1806000042180424c00000000040080800c4164c03000000000000002000000020040400001aa621000000030108200001000d210600003000a310c00006e0b2401800010865085300
  | 6, 4 => 0x33a2a10060000720d5350c00006e0b2401800011463115300000000000000200000000000040064328649800000000000001001b80c8a86000035118354c00008632886980000dc0645430000000000000020000012310800000002c84100000943609530000000000000020030085310c0000002102a1000018042085300001380ca286000040188404c0000c021064180000000000000100000001002020037080310c00006e0322a180001c0314c430000000000000020037019150c0000000000000080000200c4200
  | 6, 5 => 0x250d8254c00002a1004a1800011c354d4300
  | 7, 0 => 0x8200440000000d821480000002100b100000000008410000000c222a4000000059038800000002484900000000281620000000071004000000000038400000000000000800000000000100000c622a4000000019150800000002a401000000000000000000008a014400000000000000000002102a1000000000000000000004c004400000010502880000000a80510000000000000000000084a1040000000190388000000000000000000045002200000002c9004000000080028800000000c401000000003806200
  | 7, 1 => 0x2a8a8400000005425080000001802a1000000015002200000000902c4000000000310400000030a8410000000000000000000000000002000001a200800000001c2a100000000388020000000c022a4000000000000004000000000000800000485420000000c4202400000018443480000000000000080000018022000000082014400000018845480000000000000000000000000000000086a18400000001903880000000248690000000000801010000000000002000011821480000001aa6a1000000016480200
  | 7, 2 => 0x2000001902880000000a88a100000000480a200000000900c4000000180320800000000000000800000190120000000000000020000016008800000023040900000001500a20000000001002020000188454800000020a2a1000000000000000000006c004400000000042040000002128410000000460d52000000000000002000000000000000002288a9000000000016100000000702c400000000000000000000000000000000000000000000007014400000011805480000001b00a9000000000000001
  | 7, 3 => 0xd0a8400000000000000400000322a1000000000000000000004c02a40000000d535080000000048a900000000000000100000070244000000180354800000001c809000000060085200000000700c4000000080058800000002a091000000021406200000008a02c4000000000000004000000000000800000000000100000ca00c40000000160288000000328429000000000000000000008282c400000019421480000000b240100000000000a100000000a828400000010d42080000003008a9000000021484200
  | 7, 4 => 0xa82840000000c031080000003106a90000000314c420000000000000020000180454800000002440100000000381220000000ca80440000000804048000000000000008000001880200000008a22a400000001902880000003108a90000000410162000000000000000000000000000000001800510000000300d42000000000000000000000000000400000148a9000000003885200000006098040000000d8054800000023042900000000640a200000006c10a400000018840480000003004a9000000000000000
  | 7, 5 => 0x1a300800000023205100000000000000000000841004000000000000000000000000000000000000000100000ca21a400000000e254800000000000000000000385420000000000000020000000000004000018a62100000001040e20000000c212a4000000054058800000001c40100000004350c2000000042900400000018031480000002300a9000000025406200000000000000000001183548000000000000000000061416200000000c8a840000000000000000000082031000000000000001
  | 7, 6 => 0x4a900400000000000000000002288a9000000005915200000002a10040000000d5018800000000000000800006210d2000000000024200000004120080000000a84a1000000015002200000000000000000000c530080000001802a1000000000000001000000d180400000001a20080000000a88a900000000000000000000000000020000000000000000030042900000000640a200000000700c40000000c00188000000032071000000004816200000000c81c40000001854208000000308869000000060109200
  | 7, 7 => 0x4c02a400000000e20080000001aa6a1000000045115200000000901c400000001221480000000000000080000360412000000000000000000000000000400000aa601000000065085200000006a81c400000000000000000000b24010000000000000010000009202400000008001880000002304a900000000000000000000002102000000000000004000000000000000000480620000000ca81c400000018435480000000a80510000000654c0200000006c00440000000c0058800000000000000800003000e200
  | 7, 8 => 0x2000000002840000000820910000000460d520000000c282c40000000191508000000000000000000000000000000000d10040000000023108000000024401000000042006200000000c814400000000000000400002104a100000000180a200000000000000200000c00288000000004051000000035480200000000ca2840000001850588000000180621000000000000001000002c81c4000000000000000000000040080800000000000000000c012a40000000000000000000000600800000016480200
  | 7, 9 => 0x30044000000188434800000010005100000000000000000000c02124000000194028800000012a4a1000000065085200000002c900400000000e0188000000310809000000026454200000008c01440000000d902880000000b2091000000000000001000000900c40000000d800880000000a80b10000000600d5200000008a22a400000001225480000003288690000000028c420000000072104000000000000000000000000000800000485420000000c018a400000000e02880000000a84a1000000046095200
  | 7, 10 => 0x6001440000000c502880000001800b1000000035412200000000102c4000000054028800000001c01100000004500620000000000000020000000000000000000000000800000180a20000000c012a4000000000038400000020a03100000004608520000000c41aa40000000c500880000001300a900000003609520000000600a840000000d535080000000a80110000000000061000000007024400000018043480000000246010000000068c0200000008410040000001803248000000000620800000006514200
  | 7, 11 => 0x84a10400000018505880000003004290000000460c9200000000710040000000d810480000000000000080000610952000000000000000000000e45080000000aa0110000000000000010000009100400000019401880000000140b100000004609520000000070144000000184354800000000000000800004140e200000000000000000000000000040000032051000000015454200000006218040000000411008000000000000000000000000000000000000000200001190088000000300641000000020094200
  | 7, 12 => 0x242000000114200800000000000000000004640e200000000d2104000000000000004000000000000800000080a200000000ca284000000000000004000020807100000002000a2000000084980400000010520080000002088290000000300d4200000000000000000000000000040000182601000000036015200000006018840000000000000000000000000008000000094100000002a814400000000000000000000342a10000000058c420000000c018a400000001915080000002306a90000000600d5200
  | 7, 13 => 0x200000000000000000000600800000030016200000006282c400000000000000400000a80b10000000038542000000082100400000010d430800000002c031000000000000001000000000000000000c015080000000000000000000314542000000040102400000001a300800000000000000800006540a20000000000000020000118054800000002a0a10000000620d52000000000000000000010d300800000000040080000000480a20000000c021240000000c932080000000000000000000164c0200
  | 7, 14 => 0x2000010504880000000000000080000039152000000000210200000001530080000001b04a9000000015002200000000000000200001850588000000024011000000015416200000002a10040000000000000040000032051000000025494200000000901c40000000c0028800000018003100000004600e200000000c81c4000000006454800000031080900000001545420000000c021a4000000000324400000001c0b100000004208020000000002102000000100404800000023240100000006500e200
  | 7, 15 => 0x4c004400000008045480000003004290000000610952000000084a10400000011902880000001b0209000000006454200000008c814400000001903880000000320710000000000000010000062988400000019401880000000140b1000000000000001000008c12a4000000180320800000000000000800000640e2000000001014400000004110080000000248a1000000006514200000000102c400000005402880000000b0051000000000016100000000c8a84000000012028800000002c40100000003000e200
  | 7, 16 => 0x86804400000000035040000003108090000000421142000000000000000000000000000000000004008000000000061000000000000000000001903880000000b24010000000000000000000000000000000010900880000000000000000000300d4200000000000000000000c130080000001b00a900000004208020000000c622a400000000003840000000342a1000000000080101000008202440000000c0038800000000000000800000000000000000c01aa40000001004048000000000000000000016015200
  | 7, 17 => 0x2000001a30080000000040b100000001500a200000002a02c4000000104420800000001c2a1000000000000001000002c02a400000001205880000000b240100000006510d200000000002c200000010d430800000030a8410000000000121000000000000000000010d0288000000000000000000061416200000006001c40000000853108000000000000000000015002200000004c024400000000000000000003086a90000000600c520000000090a8400000001505080000003106a900000004240a200
  | 7, 18 => 0x10020000000d825480000002300a9000000015080200000002c01c400000000000000400003006a90000000048c020000000c010a40000001013008000000300649000000000000000000000000000200000124548000000032051000000000000001000006000c4000000002028800000000c01100000006210d200000000c81c4000000000000004000032803100000000281620000000000000000000095250800000000000000800004208020000000c222a4000000000000004000030064100000000640a200
  | 7, 19 => 0x701440000001843548000000000000008000046095200000000000000200000d8018800000002a051000000010440200000008c10a40000000000000000000000400808000020094200000000000000200000d821480000003088690000000300d4200000006001c400000010915080000000000000080000214c02000000007004400000019520080000000000000000000304c0200000006c02a400000000000000400000b205100000000540220000000001882000000000000000000000005080000000180a200
  | 7, 20 => 0x649904000000185058800000021040100000003009520000000600a84000000080028800000032864900000000380a200000008220a400000004130080000002300a90000000150162000000060188400000000000000000000aa2a100000006110d2000000000000002000010d430800000001c0110000000038c42000000000180200000010d05880000003008a9000000000000001000006c0824000000184254800000002a0a10000000620d52000000000000002000018845480000002120b1000000043454200
  | 7, 21 => 0x8c10a400000000000000400001b042900000003000e200000006281c4000000194434800000001c2a100000000000000000000030044000000015150800000000000000000000580a200000000302c400000000e01880000000000000080000000801010000000218200000008020480000000242a1000000000000000000000018820000000190288000000000000008000000000001000004018840000000c001880000000344010000000314062000000000100202000001903880000000a8051000000021484200
  | 7, 22 => 0xc01924000000054200800000001c2a90000000009012000000000000000000000e150800000000000000000003604120000000030044000000188434800000000000000000000000000100000c222a4000000006200800000012a4a1000000000000001000006a9804000000000000000000000000000000006010d200000008220a40000001182548000000000000000000000012100000000702c40000000000000040000200809000000015406200000002c900400000000e0288000000000000000000005416200
  | 7, 23 => 0x2c2000000119150800000010a4210000000320c4200000002c02a400000004110080000000004008080000000000000000000000002000000000000000001004a100000000640a200000008220a400000000e008800000010a0110000000064542000000009014400000000000000000000008408000000200162000000007100400000000a404800000001c0b100000000180a2000000000000000000000000000400001b04a900000000000000100000629004000000012300800000030a0b1000000004802200
  | 7, 24 => 0x2a8a8400000000004840000003188a900000006510d200000000c81440000001083008000000000000008000000000000000000d10040000000c002880000001300a900000001500220000000000000020000000000004000013001100000000000000100000c02124000000109420800000000000000000006109520000000c221a40000000190388000000210641000000000080101000008410a40000000c531080000000000000000000154802000000009188400000000e02880000003086a900000002140a200
  | 7, 25 => 0xc2a10400000001215080000000b2401000000015101200000000100c400000018843480000000a8051000000036454200000000010020200000000000040000082051000000004806200000004a92840000000c9320800000000000000800000640e200000004a80440000000000000040000210401000000036002200000002c90040000000000000040000000620800000015002200000004001440000001144548000000208829000000010402200000000000000200000020588000000180621000000015094200
  | 7, 26 => 0x2000008025080000003004a9000000003802200000004c02a400000000e15080000000000000000000354d420000000428a8400000019443480000000b00a900000000481620000000070244000000000000004000002c809000000000000001000000500c40000000c00388000000000000000000061508200000000302c400000000000000400001b04a900000000000000000000000000000000080204800000002460100000003141220000000000000000000180324800000032842900000002540a200
  | 7, 27 => 0x6a81440000001850588000000024011000000016402200000000ca2840000000542008000000024401000000000000001000000000000200001193008000000032051000000030114200000006a8044000000099038800000030086900000000380a2000000060014400000000000000000000000000000000048552000000082980400000000e058800000010a0b100000000000000000000c222a40000000000000000000000000008000000000001000000000000000000000000040000200809000000000000000
  | 7, 28 => 0xe42480000001926410000000104162000000000000000000000000000000002104a1000000046085200000008680c4000000000000004000012a2a1000000000000000000004001440000001043008000000000000008000036085200000000c8a8400000001202880000001000b1000000000000001000000000c200000000000000000003006290000000104542000000060188400000000000000400002306a900000000000000000000c282c400000010901880000000322a1000000000000001
  | 7, 29 => 0x2c81c4000000054250800000000000000800004601520000000c622a400000000e150800000032a09100000001545420000000600a84000000108008800000003460100000000080a200000000b00c40000001183548000000000000000000026002200000008681c400000010942080000003008a9000000000000000000004010240000001804248000000032071000000061416200000000c8a84000000194214800000018a6210000000254162000000084100400000000000000400003108a9000000015016200
  | 7, 30 => 0x70044000000191058800000000000000800000688020000000000000020000000000004000001c05100000000380620000000c282c400000018c4548000000024011000000015080200000006a82c400000001215080000000000000080000054062000000000000000000010d200800000010a42100000000000000100000c021a40000000d515080000000b2401000000003816200000006002c4000000108028800000000c051000000040101200000000000000200000000000000000000000000000042480200
  | 7, 31 => 0x2c2000000000000000000000000000000000080a20000000000000000000019450800000020a011000000061115200000000000c20000000000000000000000000000000060095200000000701440000000000000000000000000008000000000000000000a81c400000000000000000000322a10000000000000000000009014400000000000000000001000b1000000016015200000000902c40000000c031080000001808a9000000061508200
  | 8, 0 => 0x1c200000000030040000000000b080000000000e100000000000420000000004004000000000428800000000054100000000000000200000003004000000000010800000000000000000000002c2000000000154400000000007080000000000a10000000000a820000000000000040000000000000000000006100000000000c200000000000000400000006408000000000d510000000000042000000000404400000000007080000000010410000000000000000000000000000000000003080000000010c100
  | 8, 1 => 0x31040000000000a880000000000e10000000000a820000000000284000000000000008000000002100000000022a20000000002004000000000030800000000080100000000012a2000000000450400000000000000800000000a100000000020220000000000000040000000400800000000000000000000001c20000000000000040000000000000000000002100000000000c2000000000018400000000084880000000001610000000000a820000000004544000000000640800000000012100
  | 8, 2 => 0x24200000000004840000000000b08000000000151000000000108200000000002840000000008088000000000121000000000000000000000001840000000002a080000000000610000000002182000000000028400000000064880000000000000100000000042000000000000004000000040080000000011510000000001802000000000214400000000009080000000000a1000000000000002000000021040000000000b08000000000d41000000000004200000000000000400000000000080000000c1100
  | 8, 3 => 0x12a20000000000284000000000000000000000000000000000002c200000000004840000000000b08000000000d51000000000100200000000003840000000000000000000000c010000000000a8200000000000000400000008488000000001051000000000014200000000005840000000000108000000000801000000000192200000000000000400000006a88000000000021000000000024200000000005440000000004a080000000000e100000000008020000000001504000000000000000000000000001
  | 8, 4 => 0x2000000003840000000006008000000000541000000000000002000000041040000000006a0800000000000000000000000000200000003044000000000000008000000000000000000000000200000000284000000000828800000000101100000000002c20000000000000040000000408800000000081100000000000c2000000000038400000000000000800000010c1000000000000000000000010040000000002a0800000000012100000000000000000000000504000000000800800000000000000
  | 8, 5 => 0x1822000000000028400000000007080000000010510000000000000020000000038400000000064080000000000e100000000010a200000000000000000000004a880000000004110000000000aa200000000001840000000000000000000000061000000000100200000000004840000000006a880000000001410000000000aa20000000003144000000000000008000000000000000000000000000000000584000000000010800000000000001000000018020000000004204000000000400800000000000000
  | 8, 6 => 0x400000008408000000000021000000000000000000000000000000000000108000000000541000000000000002000000003840000000000000000000000c410000000000242000000000434400000000060080000000000000000000002182000000000100400000000003080000000008010000000002002000000000048400000000040080000000000e10000000002282000000000008400000000000000800000000000100000002102000000000350400000000086880000000000e100
  | 8, 7 => 0x80200000000003840000000004288000000000000000000000180200000000020040000000008008000000000121000000000000002000000000000000000002a8800000000094100000000002420000000000484000000000000000000000006100000000001c20000000000544000000000840800000000084100000000001c20000000003544000000000600800000000080100000000001420000000004144000000000000000000000000001000000019220000000004504000000000050800000000006100
  | 8, 8 => 0x100200000000020040000000006a880000000000e1000000000102200000000000000000000000908000000000161000000000000000000000010440000000000000000000000161000000000028200000000042040000000002a0800000000080100000000000c20000000000000040000000050800000000114100000000001c200000000042440000000002a0800000000105100000000012a20000000000000000000000000008000000080100000000000c200000000043440000000008488000000000c8100
  | 8, 9 => 0x228200000000000840000000000b08000000000151000000000108200000000000840000000000000000000000000000000000100200000000004840000000006488000000000c51000000000000002000000020040000000006408000000000c5100000000018020000000000384000000000600800000000085100000000002c200000000000000400000008a88000000000551000000000180200000000000000400000002a08000000001041000000000000000000000000000000000000308000000000c4100
  | 8, 10 => 0xc20000000000000040000000408800000000054100000000022a2000000000300400000000064880000000004110000000000282000000000048400000000000000800000000000100000002102000000000000004000000005080000000000a100000000020820000000001504000000000620800000000012100000000000000200000003004000000000848800000000000000000000001420000000002004000000000000008000000000000000000012820000000002004000000000050800000000012100
  | 8, 11 => 0x282000000000018400000000005080000000000000000000001882000000000028400000000005080000000000000000000000000000000000000004000000062880000000010910000000000000020000000018400000000001080000000000a1000000000004200000000020040000000000000000000000941000000000000002000000030040000000000b080000000000210000000002082000000000048400000000000000800000001610000000000a8200000000015040000000000a8800000000084100
  | 8, 12 => 0x2000000005840000000000b0800000000002100000000018a200000000003840000000000000080000000c11000000000082200000000000000400000000b0800000000054100000000001c200000000015040000000000000080000000c010000000000000000000000018400000000082080000000000a10000000000a8200000000040440000000000000080000000061000000000218200000000000840000000002a8800000000081100000000021a20000000000000040000000000000000000000001
  | 8, 13 => 0x21a200000000001840000000000000000000000000000000000000002000000000000400000006a08000000000c11000000000000002000000005840000000004a080000000000000100000000000020000000150400000000060080000000000a1000000000202200000000030040000000004a8800000000016100000000000420000000000000000000000400800000000000001000000000420000000004504000000000000008000000000000000000002c200000000020040000000002a0800000000000000
  | 8, 14 => 0x200200000000025440000000000000000000000c0100000000018820000000003144000000000000008000000002100000000002c2000000000048400000000000000800000000e100000000002420000000000384000000000600800000000105100000000000c2000000000214400000000005080000000011510000000001802000000000018400000000020880000000000a100000000002c2000000000150400000000009080000000000210000000000a8200000000015040000000000908000000000c0100
  | 8, 15 => 0x30040000000000000080000000d41000000000210200000000010440000000000b08000000000c410000000001802000000000000004000000009080000000005410000000000142000000000038400000000000000000000008010000000000142000000000100400000000001080000000010d100
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 63 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 63 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 608 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_608 : ∀ i, 608 ≤ i → i < 624 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_624 : ∀ i, 624 ≤ i → i < 640 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_640 : ∀ i, 640 ≤ i → i < 648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 640 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 648 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_848 : ∀ i, 848 ≤ i → i < 864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_864 : ∀ i, 864 ≤ i → i < 880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_880 : ∀ i, 880 ≤ i → i < 896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_896 : ∀ i, 896 ≤ i → i < 912 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_912 : ∀ i, 912 ≤ i → i < 928 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_928 : ∀ i, 928 ≤ i → i < 944 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_944 : ∀ i, 944 ≤ i → i < 960 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_960 : ∀ i, 960 ≤ i → i < 976 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_976 : ∀ i, 976 ≤ i → i < 992 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_992 : ∀ i, 992 ≤ i → i < 1008 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2066 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 2064 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2066 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 (range_split z7_1008 z7_1024))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1040 z7_1056) (range_split z7_1072 z7_1088)) (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152))) (range_split (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216)) (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)))) (range_split (range_split (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 z7_1344)) (range_split (range_split z7_1360 z7_1376) (range_split z7_1392 z7_1408))) (range_split (range_split (range_split z7_1424 z7_1440) (range_split z7_1456 z7_1472)) (range_split (range_split z7_1488 z7_1504) (range_split z7_1520 z7_1536))))) (range_split (range_split (range_split (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 z7_1600)) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 z7_1664))) (range_split (range_split (range_split z7_1680 z7_1696) (range_split z7_1712 z7_1728)) (range_split (range_split z7_1744 z7_1760) (range_split z7_1776 z7_1792)))) (range_split (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 z7_1856)) (range_split (range_split z7_1872 z7_1888) (range_split z7_1904 z7_1920))) (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 464 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_464 : ∀ i, 464 ≤ i → i < 480 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_480 : ∀ i, 480 ≤ i → i < 496 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_496 : ∀ i, 496 ≤ i → i < 512 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_512 : ∀ i, 512 ≤ i → i < 528 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_528 : ∀ i, 528 ≤ i → i < 544 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 936 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 928 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 936 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448))))) (range_split (range_split (range_split (range_split z8_464 (range_split z8_480 z8_496)) (range_split (range_split z8_512 z8_528) (range_split z8_544 z8_560))) (range_split (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)) (range_split (range_split z8_640 z8_656) (range_split z8_672 z8_688)))) (range_split (range_split (range_split z8_704 (range_split z8_720 z8_736)) (range_split (range_split z8_752 z8_768) (range_split z8_784 z8_800))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864)) (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 47 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 47 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340204474940437204365956458510922285056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [4, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_100079__k11_aux

theorem PEqualNP.Outside.V_meta_100079__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204474940437204365956458510922285056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340204474940437204365956458510922285056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100079__k11_aux.upper, PEqualNP.Outside.V_meta_100079__k11_aux.lower⟩
