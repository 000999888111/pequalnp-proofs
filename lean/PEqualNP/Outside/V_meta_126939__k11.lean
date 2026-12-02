import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126939__k11_aux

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

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500ffaa5500
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0x55555555aaaa000055555555aaaa000055555555aaaa000055555555aaaa0000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0xffcc3300ffcc3300ffcc3300ffcc3300ffcc3300ffcc3300ffcc3300ffcc3300
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0xffff3333cccc0000ffff3333cccc0000ffff3333cccc0000ffff3333cccc0000
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x5100510051005100510051005100510051005100510051005100510051005100
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0xffee1100ffee1100ffee1100ffee1100ffee1100ffee1100ffee1100ffee1100
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xff0cf300ff0cf300ff0cf300ff0cf300ff0cf300ff0cf300ff0cf300ff0cf300
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x55551111eeee000055551111eeee000055551111eeee000055551111eeee0000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0x55555555ffaa550055555555ffaa550055555555ffaa550055555555ffaa5500
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffff3333ffcc3300ffff3333ffcc3300ffff3333ffcc3300ffff3333ffcc3300
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x5151515100000000515151510000000051515151000000005151515100000000
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfffff3f30c0c0000fffff3f30c0c0000fffff3f30c0c0000fffff3f30c0c0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xffae5100ffae5100ffae5100ffae5100ffae5100ffae5100ffae5100ffae5100
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x5151515151005100515151515100510051515151510051005151515151005100
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x55555151aeae000055555151aeae000055555151aeae000055555151aeae0000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x55551111ffee110055551111ffee110055551111ffee110055551111ffee1100
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfffff3f3ff0cf300fffff3f3ff0cf300fffff3f3ff0cf300fffff3f3ff0cf300
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x55555151ffae510055555151ffae510055555151ffae510055555151ffae5100
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(0, 8), (1, 17), (9, 8), (9, 25), (16, 17), (16, 24)]
def r1sG : List Nat := [0, 1, 9, 9, 16, 16]
def r2sG : List Nat := [8, 17, 8, 25, 17, 24]
def mpG : Nat := 0x3f
def pool6G : List Nat := [9934410876936]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030000c000c02020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3030e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ab5a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 4 := S_25.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(0, 32), (1, 17), (16, 17), (16, 48), (49, 17), (33, 32), (49, 48)]
def r1sG : List Nat := [0, 1, 16, 16, 49, 33, 49]
def r2sG : List Nat := [32, 17, 17, 48, 17, 32, 48]
def mpG : Nat := 0x7f
def pool6G : List Nat := [54087347347488]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x9f13ba71
  | 3, 0 => 0xffa06c4cf2e5e9beec0aa458cbf01bcc8e468a032e2d95e1
  | 4, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8000000080000000000030003c000c000c0002000200020002c0000000c0001000100010001c000c00000002000200020000
  | 0, 1 => 0x300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148314731343346351431323
  | 4, 0, 0 => 0x1343
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa03fe72b837870
  | 0, 1 => 0x23
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2c5bf96bda7496
  | 0, 1 => 0x21
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 5 := S_49.noCircuit

def isoMv_26 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_26 : Lower dom_26 roots_26 goal_26 4 :=
  lower_iso isoMv_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

def isoMv_50 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_50 : Lower dom_50 roots_50 goal_50 4 :=
  lower_iso isoMv_50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 8), (4, 12), (6, 14), (9, 8), (10, 8), (10, 14), (13, 12), (15, 14)]
def r1sG : List Nat := [0, 4, 6, 9, 10, 10, 13, 15]
def r2sG : List Nat := [8, 12, 14, 8, 8, 14, 12, 14]
def mpG : Nat := 0xff
def pool6G : List Nat := [16557351110664]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00f0f0ccccaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8c6b4c8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe6a400
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 5 := S_15.noCircuit

theorem low_27 : Lower dom_27 roots_27 goal_27 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a, 8, 9)] (by decide +kernel) (by decide +kernel) low_26

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 8), (2, 18), (4, 12), (6, 14), (10, 8), (10, 14), (10, 26), (16, 18), (16, 24), (22, 18), (20, 28), (22, 30)]
def r1sG : List Nat := [0, 2, 4, 6, 10, 10, 10, 16, 16, 22, 20, 22]
def r2sG : List Nat := [8, 18, 12, 14, 8, 14, 26, 18, 24, 18, 28, 30]
def mpG : Nat := 0xfff
def pool6G : List Nat := [11038436233736]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf7a2802e
  | 4, 0 => 0xecbe9476de11ff24c84f0f7158637236
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88880000444444468282828444444440000aaab55540002a802a8051515151
  | 0, 1 => 0x550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x25484154742156415434
  | 5, 0, 0 => 0x21544
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa00585e0ca7a07ff80070f8d
  | 0, 1 => 0xf8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xac2515c2caea03dfc2d7dd3d
  | 0, 1 => 0x282
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91ad69f779722128d169d5859a34c5e7fb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 32), (1, 17), (2, 18), (3, 19), (16, 17), (16, 18), (16, 48), (49, 17), (51, 19), (33, 32), (34, 32), (34, 50), (49, 48), (51, 50)]
def r1sG : List Nat := [0, 1, 2, 3, 16, 16, 16, 49, 51, 33, 34, 34, 49, 51]
def r2sG : List Nat := [32, 17, 18, 19, 17, 18, 48, 17, 19, 32, 32, 50, 48, 50]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294994092064]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 9
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf0528d4aeefc953ce48ad369dc1abbf3c5df47736643dcd4587818bd3bb626922631a7ec
  | 5, 0 => 0xdc4a32a1cc3cd03ac3ccb8c47edf20c877ee62684ae3d7b6459eb59a4213af592368236309463f30
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000000000000c000c000c000c50005000500050000f0000000ff000f00000000f000c000c000cf0000000f0000a000a000a000a
  | 0, 1 => 0xf000a000f000af000f000a000ae0000000e00001000100010001e000e000e000e00000000f000ff000f000f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3ac04310b4604943a044165941a094876043654432104
  | 5, 0, 0 => 0x3e1605016094031a04d31605317605831605316045036044031654316095
  | 6, 0, 0 => 0x31604
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc602d0c31d4e0ffe03d8cc7c338a
  | 0, 1 => 0x33fafe2b18001c7f8e01ffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe10292cf994601f90796ce7f819a
  | 0, 1 => 0x39feff6e9be59069be06fbfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 12
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xcc90d529bd6f2ffdb79e618db6e75c00b2508c7eaeabef4f983bd00a649ff7784508472e41107ce13447937029c5ac2a
  | 5, 0 => 0xe49a92e5a20b34f19e9958d19e4f78d69c3a668157b2db944b5405dd2e5ade2929c5ac2a26366b0818e3986409277e36
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61002100a10000010000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x24c2d8288
  | 5, 0 => 0x40200008
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 1 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 8), (0, 32), (1, 17), (9, 8), (9, 25), (16, 17), (16, 24), (16, 48), (49, 17), (57, 25), (33, 32), (41, 40), (49, 48), (57, 56)]
def r1sG : List Nat := [0, 0, 1, 9, 9, 16, 16, 16, 49, 57, 33, 41, 49, 57]
def r2sG : List Nat := [8, 32, 17, 8, 25, 17, 24, 48, 17, 25, 32, 40, 48, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [62917932746760]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 2
  | 4 => 30
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa24d2dd87ed3c405
  | 4, 0 => 0xffcd8371faae93c5f7902425ed15e3d2e2126ddae0288d13cab25ca0c89ce3d2ba134ac2b36419feb26e0bb1b104f8e5ad6b859cabf3c296ab33364dab29c83ca7fd4cffa39072b573fac0c66ee98a776bf4ce34677f87c8626e517960006d6f5b0498f6566b4f7d515a192e32d89f8a310c27292b97def7
  | 5, 0 => 0xfda35008f128170ae4690f30e2441e89e013debfc7c704b3c192651bbc812ecc7e4193966d2d5b4b5ffe5a233c254b2d3aad8827
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400040007030303000000000000c0c00000c0f03030303000300c0c0c0c00000c0f03030300000202c000c000c000c0202020202020202
  | 0, 1 => 0xc0c04040c0c04070203000302030080800000808000303000002020000c0c0c0c0c0c00030203020302030240404040404040703000003030000
  | 0, 2 => 0xc0c00020200000202c0c0c0c08080003020000030200004040c0c04040c0f030303030203020000000000c000c00000003030303
  | 0, 3 => 0x30303030202020280808080808000303020203030202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x304134919004320114081b0442810440530433c2943280d4305a943380d4330204599404598294321494320074218054
  | 4, 0, 1 => 0x19820433c204304194080b042180d43602d4304174304164321c04a9820432a804328054219094305254
  | 5, 0, 0 => 0x404104018206a68c80814c80812a0598204320202a80c85010064052864040d559901029b08081404320080304054
  | 6, 0, 0 => 0x320204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38ff00307ff18fc7ff1ca863f1c
  | 0, 1 => 0xcf8fb18cc03300ff83f1c038f3e0
  | 0, 2 => 0x7cc1cfc0330033fff1c039c0ff
  | 0, 3 => 0x3f1cfc03ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x520bc82302fedbf22fc82a964334
  | 0, 1 => 0xfffeb7d0cd33b4ffdab7df32f3f4
  | 0, 2 => 0x24000feda374f32ffff049037d
  | 0, 3 => 0x3fb60cd33f4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 17
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee8da6d8d1ec6288d0fe358fd01b7e88bc904ec993114669927c3a6a9009c98a86960d6b7ccd592b792618c775daf61a7581d52051ef252d4b3af45d128a9dd00b871ebc
  | 5, 0 => 0xed8a1f23e0a8eabeb301d67ba81ab3c3861926d85fbb00714c0dfc714b3af45d3511aa232f6cb8212a9cc6690b8640c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6101401010a10185101021010000000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x127184d50b408
  | 5, 0 => 0x200008040
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

theorem low_58 : Lower dom_58 roots_58 goal_58 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x500050005000500, 0, 8)] (by decide +kernel) (by decide +kernel) low_50

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 8, 9)] (by decide +kernel) (by decide +kernel) low_30

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 0, 8)] (by decide +kernel) (by decide +kernel) low_39

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 32), (1, 17), (2, 18), (3, 19), (4, 36), (5, 21), (6, 38), (7, 23), (16, 17), (16, 18), (16, 48), (49, 17), (22, 18), (51, 19), (20, 21), (20, 52), (53, 21), (22, 23), (22, 54), (55, 23), (33, 32), (34, 32), (34, 38), (34, 50), (37, 36), (39, 38), (49, 48), (51, 50), (53, 52), (55, 54)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 16, 16, 16, 49, 22, 51, 20, 20, 53, 22, 22, 55, 33, 34, 34, 34, 37, 39, 49, 51, 53, 55]
def r2sG : List Nat := [32, 17, 18, 19, 36, 21, 38, 23, 17, 18, 48, 17, 18, 19, 21, 52, 21, 23, 54, 23, 32, 32, 38, 50, 36, 38, 48, 50, 52, 54]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [60710287581216]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 15
  | 5 => 86
  | 6 => 98
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x94f311ee92f4cb658f372fe88e8fc14d8ad225d06e01a0cd699c96b5697dd460677753515f1ef41c4eec4c284a973ae64647b5f14146d0b838ff772b
  | 5, 0 => 0xcad0e089c6123ee7c30aeea4c22c4a52c136c48cbf0963b6bc3edf61bb49fb73b6d396feb59fecddaaa30485a9f90369a9be2e05a0be9e9d9f87de599d2df7a29cd255d29b22d4418ff3803a8cf3d8088b9d3e528a4af6147c030c4877bea63b6f6fa28d694f7efd68b1ed4a644ce332641ab4a762a250a8627837c15d5970025b9cbdc1579bcdd75727a8cc51977f29518c533e49db5d4e49a574a348b8300247406f374596788c4586d1094211e93a3b66476e2d08c75d28a3bd45274a1f2e250279672286c96721c92a141b0ce9d9192493dd1783010316e33fd0131df6eb10d7a64f10c64bf20fbb1d040d6214e50c6141da0b77a4e008bf6c3e0214c5fd
  | 5, 1 => 0xfba6b2a3f8b95f8cf79fc622f0070f38ec2c85caea5fdeefe9e6352ee9ac7055e7220a7ce60288d8e5fad4d7e5812b16e293d7ffde14f19bdd2369cfdc8003a1d851d1dfd68de46bd3ecc7c7cd62e453cbff77fdcb9cd634
  | 6, 0 => 0x941ee1eb93679564928aab738fa87d768f028b4c8ef130ef8d251d1987ac813384d010b882112b267e36a1b87df95a5e7dac210e79d197a0792c266a76e444897625fa8874c71c526beba39968c866b268111a2b63cc237f63069edd602887c15f214d135c4907235acf0d6c5a3bd4ed566a03545658a8f75246f923511544f24e45fa3b416dcc4a3d08c2323cf767d53c30fd6d3c111c863c031f573974e070378cbae2355327d82f7892332c7c9cd62afc17e62a78abc325dd97ca25cd91e921ce839f216887d11db2c3561bc85351186a9eb3166b17e31617511114a6b2341171435f10aca41e0ffabc5e0e2d2d6709c8234f0843af1802faf5b500d1709f
  | 6, 1 => 0xfe7d36c9fc39995ff8bef261e9a5e9c5e6dcd247e540dfade52f8550de1e2226dd9e58cadb0f5843d9c7a2bed7dd32b9d3806238d33328e8d32be2dfd31a8882c16b656ac03cce37bf6f1de2be4f6e8cbde63789b9c2216cafbb20acaf339d49ac3a71beab33ac5aa60ddcc0a52812d9a516b87ca0b1ae64a0a32fcd96304c2595ade6009519b073
  | 7, 0 => 0xfc6186b5f7570b67d8f9f269bf98b147ba2e0454a3f876e68c58126467d0cec255bbd1f427b801ee2352f7d623419d791249c6e811927a61003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf300f300f300f3aa00aa00aa0000f100f100f100f1ee000000ee0000ff00ff00000000ff000000ff0000f300f300f300f0aa00aa00aa00aa
  | 0, 1 => 0xf000f300f300f3f300f300f30000ff001100ff0011ff00ff00ff0000ff000000000000ff0000000000fff000f000f000f0cc00cc00cc00cc
  | 0, 2 => 0xfa00fa00fa00fa33003300330033ee00ee00ee00eeff00aa000000000400040004000400000000ff00ff550055005500550000ff000000ff
  | 0, 3 => 0xff00001100ff001100ffff00ee00ff00ee01000100010001f000f000f300f3f000f000f000ffcc00cc00cc000005000500050005
  | 0, 4 => 0xcc00cc00cc00ffff00ee00ee00ee0000ee000000eeff000000ee000011001100110011000000000000ffff00f000f000f0ff000000ff00ff
  | 0, 5 => 0xff00ff00cc00ccee00ee00000000ff00cc00cc00ccee00ee00ee0000aa00aa00aa00ffff00fc00fc00fcff00fa00fa00fafe00fe00fe00fe
  | 0, 6 => 0xcc000000ff000055005500550000ff00fa00f000f000003300330033ff00ee00cc00cc33003300330000f000f300f000f3fe000000fe0000
  | 0, 7 => 0xff00000000cc00cc00ff00ff00000000550055ff00aa00ff00aaff00cc00000000ff00ff00aa00aaff00ff00ee00ee00000f000f000f
  | 0, 8 => 0x330033ff00fa00ff00faff00ff00ff00aaaa00aa00ff00ffff00aa00aa00aaff00ff00fa00faff00cc00ff00ccff00ff00ff00cc
  | 0, 9 => 0x550000005500003300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe00812404009924041401240600990406140104041c8924061c8904060878040608700406342804182c380414244004060838640614200406080804
  | 5, 0, 0 => 0x60828800a5c4002049460b126402830468400506084990ca00107004901820058c280061c01041200b1024a08b802c49460b1220328006082804065c01620a0c1052a01461412200283041c0105
  | 5, 0, 1 => 0x121040024a301820e0141a41254028312100235162440044a301a1100150091000fa83125401e5067448400a305892a0141820e0092892a1001250608b8038a084003049418800608283046c4005
  | 5, 0, 2 => 0x60828046a0c480464141ad04248a8304256005125401024a0c10910ad418910012a8354841005063448046a0d482100141282e009283505c010506084a700a0d302120141892a012a834208a805
  | 5, 0, 3 => 0x182c4802ca0c10910d941b50420028304243165060848068a0c109324541b3042402ad0424012506b411700a305891045418212019283042c3805060988800a0d4302e014109008c92af04257005
  | 5, 0, 4 => 0x42489624abdd8212015d03041c02b9042570050624c8020a0c4912c4141a10400b2831a24a80506c0b8800a30597100141091018928304200385062440620a0d082104541895c10028910dc0125
  | 5, 0, 5 => 0x488224092a104200125063448800a0de020e014003041c8a0212640125
  | 6, 0, 0 => 0x720c109100181892a200106000c109008d418212540236180c1091019a103045c400607041091045a0030424400606741092a01818216244116062440020fd800212540125000c49500415c830424a80606084be10018182122003d6
  | 6, 0, 1 => 0x180c1092a01a082122001260704488004181c1045c40060608495004981a004244006042c488004980035a084805060859710018182122002365e0c109104581c3042440060674109100186030424c8060608589005981092a200126
  | 6, 0, 2 => 0x71811710019d031220010606f01090059818212208906000c1092259419404244006740c1090059a28304244006003058910014182122220065e0848800498182122002265e0c48800419783045c40060424400247d81ad04244006
  | 6, 0, 3 => 0x424400204980021200b125060848800fd81822e200106000c4802c414003045c0165180c58910018182122004760425f0800499e02122001260008488224941821200b10606f0488004180031220890574084880049800342084005
  | 6, 0, 4 => 0x5e0c1092a018603042441164008488004981821220049606084ae10018182125420060608488224980030420018507041092a018009100081250008b88004940032e20010506085892a0181821255700600001820e01018212200486
  | 6, 0, 5 => 0x6084950041860212200126000c1282e01460312200106180c117100181091110012674085891001978382084806000c484100141892a104006180c10900598603782440060624400204981822e20012606084802c49800312542005
  | 6, 0, 6 => 0x609417100181bb04244006
  | 7, 0, 0 => 0x304244115740c1091001978304244006070410910018182162440060608495100180030424a805180c109100181821220012600084880049400312200105000c1171001418212200106000c109005941bc04244006
  | 8, 0, 0 => 0x304244005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdc7f7fcff192800cc3f5fc7c0f3800ffe4a003c0fff00dc7f7fc3f1928aa
  | 0, 1 => 0xcc7f5fcf71fdf00f03ffc47fffff00f024a003c0928ffcc3f43c2aee30cc
  | 0, 2 => 0xfc7fe3e9511cf33fffce3bbf19280003800010006d7ff039b5d543f000ff
  | 0, 3 => 0x1b5c003f0c7ffffffffb80000701cc3f5fcf30fd0ffabb8c0000e00705
  | 0, 4 => 0xabb8c3fffff38ee0fc003bbc0f380000031c4400000fffc3fe3c3c0fffff
  | 0, 5 => 0xfffce333ff92800fbbce333fff3800fc64a3fffeff8fcfc7fe3ebffff8fe
  | 0, 6 => 0xa03bdc000e6d700fc7fe3c0110c733fffce331511cf00cc7f43cfc0ff800
  | 0, 7 => 0xfc00002aeef7ff001b5d57f1fffaafba4a003ff928aafffce3b80f0070f
  | 0, 8 => 0x31ccff1ffffafffffeabf1ffffffc64a2abffff8fafbbfff33fffffcc
  | 0, 9 => 0x38001541100033
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xddff37cc00b69aaddff13c688f7baeffd21147c8fffaeddff37cc00b69aa
  | 0, 1 => 0xcdff27cf77fcdf3f6fffeffffffffff2121003c848400cd3f03c2ace32cc
  | 0, 2 => 0xcd3fa7e9531cd33ab3defbbc8484002200481000b7baeffd259543700051
  | 0, 3 => 0x2deeb97708451fb3fffb84300401cd3f27cb34fc0f0ab38cb30cb01605
  | 0, 4 => 0xab38cb33ecfffee09000103c8fffae54c210440000000ff3f13c3c8fffae
  | 0, 5 => 0xfffadb76ac40040fb3adb32acf7bee002da6abfcff6fcff3fb7ebbcffbfe
  | 0, 6 => 0xa23deebbff49655ff3f13c01314933fb3adb31531cd33cdff03c788ffbae
  | 0, 7 => 0xdc00146acf7bee00004813c8fffaefb121103fffedfbfffffffc0303b0f
  | 0, 8 => 0x5248bfcffffefffffffc00b7baef23fb6abfffedfbfb3fffbbfffffff
  | 0, 9 => 0xdc001441300011
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 74 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 74 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 74 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 74 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 15
  | 5 => 183
  | 6 => 240
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdc5a84409f167f779ef6bc059a91b1ed95ade6006baf20b16acc73bd63e0b4af58c3007253bd5b222f9ba9f61fe2f1101d21a10207b0ff79034bf561
  | 5, 0 => 0x5f2149225ef74e1c5aedabc05751e74e5726594c5629b3f44d851dbd49c7bb314778c68a4752c62746f711554577363442edbc0f3e4624383dc712c73d9b84c53d5b72113cf1e2553974e070381868fe356a32e5304642883022aab12ea026a52dfe65a12dc0d5a32c38ccf52b34f43b28c014e427b801ee2352f7d623419d7922b257691ec068cf1d3134511d21a1021baf5e4c1a5b5eb718cc2a391866c153174a543416bb6e01154efe8911b8fd3311927a61117b3179115bb974111fb062111779b710f1d9f410e9f471109eab7a10315fc70e1cb8e90d751ae80d4ebb5f0c8ccfdc09b7aed1093d0377089ae14204d7f95f04177a5101b24c24003c0b65
  | 5, 1 => 0xb0de8765afd380a4af4377c3af321d66ad18ecbdab6e768cab5d1c2faa8483f1a8b3e2a5a6bd489da6a18532a5e2e6eba07198fa9d62d78c9b3d07e69b1179e49ad2f8fb9781c7f1976950a6975e9755966deee392808d3c92067aca91a8d7d3906757868e1b83248c5812648bb8d29d8bb771f78b8be3f58a77c45b8a2849c88965392988ed1526885206a28753c885875267df8726d9dd864426f98612ba4385dbe476845fbc2583607945821b26c581cdc28481c271848056d83d74316320736b389770b27d536f7c7dc26ecee1286ddd13ed6d6cc1456ca37df86a62794767ba10b064abcd316243048961039b1160a4e7336046c319601e2a465f932acd
  | 5, 2 => 0xff2976fcfe9fe684fdb93c9ffc6186b5fbc0e648fb955846f75bdc30f7304e2ef491e462f4545574f369ed96f3261c64f2b34698f0cdc2a0f02cda4aee118e42eb5336bcea7fa5c3e79e3ee7e793b512e749d3a3e6ee2ca4e6cba475e5e97a7ae59b5ebbe56fd0b9e2537c0ce1626cf8e085f5a2df866f60de693fc4dde6883edcab91a3dbdd0898d9f00b22d818a8f8d3db6d6ad3b39ee0d320752fcfa1ef83cee348a0cdbeff1ccd33dc4ecc7ec2d7c1df1102c03cce37c02c59b9bf1b8695bc713771bad3905db971fe5db6ff2500b6e4f15bb2aa43beb0e96bdc
  | 6, 0 => 0x49a9e3904973cb5a47cf14f844f99c1644a985df40c6c3393d22f5d73c61b9213c01ed7237b848e4379e153f379ce35a36a95e29353a32d33262073831d366d83135faf830d528bb2e91394b2dfe65a12b4844bd2b43d1ba2ad5bb5b2aa13bac2932dee3284bd6bb2693b26c254a53092182bb7621572d741fcbf7cd1c0f70781b3fc82618fdddf8183709d6180b7bd4157048001485fba713d1ffbe13a671bc12c3ee3b12bc9db9128b312f1249c6e810ab72391085cab80fe011240fa80a5c0e8112ae0dbe41080ccf06a10ba0f6eb0b0410e409e3b79a09e256f409b6c8f208a2a958066ea6de04d93c4c046f0bf603de45710211824901e5f44700804d26
  | 6, 1 => 0x7fb17ead7dc654b37d9ac6b17cd87af27cd71a4c7cab8c4a7c89c1b17c1aba467be4219c7a847ae57a37419579ebcb4579c03d437824b79978135d3c75a9ceb27552ffa774e14ff774b5c1f5744373fa7325903172c2b7ec72bcc95f6fbbb0286ed249926ec086196eaf2bbc6e98fec86e01e2966de3f2776ddf7d246d263ee76b56a6106adaf0ae6a05bd78697e1bb9688ac3ec687e55e76793abb466643a2464ee17b563f25c0d63a47331633e02d962457c065fd736de5f12804e5ed935a359a155e65996289b57227ddb56baafed568436f9567cb6dc56438df555bbd1f4551d18f754cfd6d55496adee53a251f44f3d47dc4e181c254dd5ab314dbffdd9
  | 6, 2 => 0xc635aae5c5933e73c57dab24c53e9485c4478df3c1d0a0cdc1bf4670c0aa4293be98f3a0bc45387bbc33de1ebb2ae187ba7ef3f2ba154586b842626ab4d44326b437223bb17aa7cbb14e5d99ab07f9e6aa84bb06a912d827a82ef62ba6a2efcea6919571a5e2e6eba566d3afa542467ea3c9ec13a0dd3c669e3895129ceb4dcc9b8726409b5c194e9adf2fac99da4349997e9dea996aad23990c61559553dd50954c8cce9379e38691f62c1391e8c0fb90aa02728ffb421a8fd40b788f1cbef18c479de68c44f85a8c339dfd8bf2a1508baf93348b2f61f28a68fb878a5d2de18767e874863cd9078603f16f84f7d11f81ac4a31811e803b8092c707802b286e
  | 6, 3 => 0xff793b59ff3c613eff1c5b1cfea998f5fb295814fab4a6aefa7716b0fa5cabccfa111822f8c743faf54a12e8f365db08f0ed9ce9eff69d78ef090bfdedb8bde4ed43ddedece08e9dec090fb3eb919360eb803903e9d907e1e997e195e6b13b9ce67c234ee5b18cb7e55b1352e2d6b22ee25e28a0e129d227e114841ce0ba0062ddcc36e0dd1e0fa6dbfaeb30d891550bd887ca38d7c5a0a7d45bc09ed3e29ccbd3461684d071de20cf4fe8d5ce77efd8cd1ae22cca21c25cc8be71d0c7b03539
  | 7, 0 => 0xfab4a6aef150752eede69525d1cd36f1bef1a836ba2cd26fb36517d0a5e2e6eb9661eed3963660d182092a6e6e21827544608fe23ed527902932dee32659db28236d2b7b0ed4e76f0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x829904040010040120209010004110100000002000284040000002000021010501c404c90388099205101000801010101c4048510480800000018080a202000000044103880882051013140e2026480c404c50288080001081000061020100c4040002840000030801440220109082404000000000c071010180a202
  | 1 => 0x42880000c91020010a204003204080005081000c5102001022040010440800608810000e10264804404c50088090a071012140a20248882404510388080003080904c920242804404c510480a0864901000021006499040500324809a2209010000e101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x71061411021021020c2040
  | 5, 0 => 0x5d61823951423544d20512424414023ce08200d30b283248
  | 5, 1 => 0x1c291d5238998607de69975471b6426946446021030975cf
  | 5, 2 => 0x45191035a1803dfa110a70d88d99119a08db6e064f79a665
  | 5, 3 => 0x186142b4561bb1f74f09d0d81823eb153aa90903933a0054
  | 5, 4 => 0x876026866d4ba364581b6826117593db75d9203d77d95cf
  | 5, 5 => 0x71204d381068e66f6d93cd74e11861d35b
  | 6, 0 => 0x182c30273d75d5a6752743c2473cb16c9c9b209c42c0820f
  | 6, 1 => 0xdc29370b0df5c36675c306c20b564208f088209d5bc9bd42
  | 6, 2 => 0xd5bc320b2c9809b6706c22782483dbd1b6f061b6f0d596d9
  | 6, 3 => 0x9336c9cb28386d86c96da6c2e316c81b0cb020509909b248
  | 6, 4 => 0x4429326c2c756c96f8819d483da6c8099c323c2d703f2d42
  | 6, 5 => 0x19b6dbe450a0e1a6d9d19c8f832086602c0508fcb0d753cf
  | 6, 6 => 0xd0965a6f6c9bd32e1b15b65b6db08f242cb7c196f6ddb676
  | 6, 7 => 0xd4fd5b0896cf4736c2c20c88
  | 7, 0 => 0x6c23cf3cf3cf3cf3db09b08f3db3cf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 2 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 3 => checkCutEntry dom_50 roots_50 4 s ws hint
  | 4 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 98 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 98 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 8), (0, 32), (1, 17), (2, 18), (3, 19), (9, 8), (10, 8), (9, 25), (10, 26), (11, 27), (16, 17), (16, 18), (16, 24), (16, 48), (49, 17), (51, 19), (57, 25), (59, 27), (33, 32), (34, 32), (34, 50), (41, 40), (42, 40), (42, 58), (49, 48), (51, 50), (57, 56), (59, 58)]
def r1sG : List Nat := [0, 0, 1, 2, 3, 9, 10, 9, 10, 11, 16, 16, 16, 16, 49, 51, 57, 59, 33, 34, 34, 41, 42, 42, 49, 51, 57, 59]
def r2sG : List Nat := [8, 32, 17, 18, 19, 8, 8, 25, 26, 27, 17, 18, 24, 48, 17, 19, 25, 27, 32, 32, 50, 40, 40, 58, 48, 50, 56, 58]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [65125579491336]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 12
  | 5 => 84
  | 6 => 84
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1316921c
  | 4, 0 => 0xf7ead2ffe9002b1fe3319b96da8e7984b5001674896c107d7c4206e25334d42d33bb6f47265bbee12373db4a16dfd003
  | 5, 0 => 0xc2891a34c23c8e25bdfc5319bbe9a0f7bb1e305db6fad720b374314db305a89eaf2d6904ac08ee12a5b46156a38beb87a2766ab79e02a3fa9cdb57179a5d767092abb9148f8733a78cf3388183f503d98364b722835032517d9a1e5d7d2f3d0778a3b3ab7626968c7165842a700241cb6eecf4856189f65a560dd1c255502552522b9fe550635d804c5d105c4bf80fd04a79e289480fc5ce475de58b4609236044349e33419155e9409155b53fd098793c32f30032a6ae092834717e271ab5c0254cdfc1242e6298234fdda7228162be1fc687291c7ca53c1a74fa571a6da95f1a6b777a13ce8bb213b8406912972c010caeed63073fdd2d053ff4f803f3e906
  | 5, 1 => 0xfd6dc80cfbde5f74f676c85bf5bc0ab0f2978543eed2c783ed1fd288e97dba26e6fad97de67508bee5be16b5e30ff518d3129367d30188c2d0cc87dfcaf6b91bc7790d20c6681df5c49a47f6c2d5ac77
  | 6, 0 => 0xb32afe92b0895a51ad6c55c1ad57d0f0a828d88ca576a76fa3f04d9fa2c94220a01711039d6962a09ab47a219a3388ce9a09e06a961dd6119257979f91eb94d18b9194f98aab8d5f8a06ed49883e11d287ecc3c48715e09a84125e4a8069ad3d801570617e891f7a7b0a16d17010d409696d0a13669ed06c663a919f64d0fa6d641c84cb613f3a005fa23d215f7164015ebcee5f5d0e41fb5cc48cba53660379533c5b15519c681a5122545f4ee98b7b4ddcc4a94db527d749ce25c8495a244b44c40fa43f6479383de9876c3dbfdf0836b68c0231477bcc2f4793972d0d6d36207e66fa1c311d6418da662214ecd21f0fc5b5540e310d2b0d1793b701c0a8d1
  | 6, 1 => 0xff11b069fc611265f637d331f06fbc94ec442cc4ebaf3b12e63fe7e1e5f13f96dd36efa1dd0d473dda90f8f0d0c36bd4cd938a26cc7e0956c465150fc2d1719cbfcd1976bcb357b3b98ed246b5238496
  | 7, 0 => 0xe4fac21bdf9b2bafdd329d31cf7e460ebc5f363e9374a8b290a66f0b89a9dbc07d6da2187d43f9b478f12a1a6ecbae434638bc032bc8477010478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0ca0a05050a0a0505f0f0f0f00000000f0f00000f0f0000a0a0a0a0a0f0a0ff0f0f0f0f000f00e0e0e0e0e0e0e0ea0a0f0f00000f0f
  | 0, 1 => 0xf0e0f0e0f0e0f0ee0e00000e0e00000000000000f000ff0f000000000f0fa0a0a0a0a0a0a0aa0a0a0a000000000000f0f00000f0ff000f000f000f00
  | 0, 2 => 0x50505050505050500000000f0f0f0fa0a0f0f0a0a0f0f0000a0a00000a0af0f0f0f0f0e0f0e1010101010101010000e0e00000e0ef0f01010f0f0101
  | 0, 3 => 0xf0f0f0f0a0a0a0af000f0a0f000f0a101030301010303f0f0e0e0f0f0e0e000000000050005f0f000000000000f0a0f0a0f000f00e0e0e0e0c0c0c0c
  | 0, 4 => 0x5050000050500000000f0f0000f0f0f0f00000f0f000000f000f000f1010f0f01010f0fe0e0c0c0e0e0c0cf000f0f0f000f00f0a0f0a0f0a0f0a
  | 0, 5 => 0xf0f0c0c0c0c0c0cf0a0f000f0a0f00f0e00000f0e0000f0f0f0f0f0a0f0a505000005050000005000500050005f0f0f0f0e0e0e0ea0a00000a0a0000
  | 0, 6 => 0x50500000f0f0000f0f00000000f0e0f000f0e0f00f0f00000e0e0000f0f0f000f000f00c0c0e0e0c0c0e0ef0f0f0f00000a0af0f0c0c0f0c0c0c
  | 0, 7 => 0xf0f0a0a0f0f0000f0f0a0a0f0f0a0af0f0f0f0f0f0000001000100010001000000000000f0ff0e0f0c0f0e0f0cf0f0f0f0f0f0f00f0f00000f000000
  | 0, 8 => 0xf0f0f0a0f0f0f0af0f0f0f0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x80803
  | 4, 0, 0 => 0x261008a404105124041c00b40a3c59140a4078b4040470a40a200804080450d4182038b4040450940a2038640a100834
  | 5, 0, 0 => 0xa2008e2ea1040b2459420716286a85202008b53e2038a12a107811659429e0e2c4a85082059d50a7020f16a14207166d41050e5c4a84341c58d50a6438b12a14418162544072e24b285101ca945
  | 5, 0, 1 => 0xa1040a24a00104022902880e005a82081c5a650a1078114a14401164541250e2c4a85088059250a1038b48a4c284022d42840e5c6a8510045a350a2110b12a08284164942a10e2c4a85401cb895
  | 5, 0, 2 => 0xa3c08b12a144011425428802544a851eb408b50a8008b12ab02871625428410055a85083c0975081c5aa2caa420802294125081c5a820a0458950a203a84ea2008b1259428716246a85083c5925
  | 5, 0, 3 => 0xa7040e16a144012e2542b410045a85661c58950a4040b24a1420802554288642c4a820e2c4965622038b12a082b0082d428410a092855e2058950ab838b12a1420f02a14284022c6a85102c9095
  | 5, 0, 4 => 0xa2008e14a1438b54254284022de29a101c5bb50a1038316a150011c2d411a0e2c4a8510054095041408e16a1423a442d5c85701c5a85101c5b754a2038b6ca8038b125944011c2cb28508d408b5
  | 5, 0, 5 => 0xa2070b24a15a811c2d410716284a851e0470b5
  | 6, 0, 0 => 0x2038b125942080e2c49660af82080e5d80020a10397500142190e2d40050820c0b500104072e595e85082008b60008207162942880e2c4966001420716a942080e2cb266000821a0e2d4284101cbab6001420802a1400510045895
  | 6, 0, 1 => 0x15f080ea14284401c58960a2038b14258284100470b60af82080ea182880e5458960414207163582be101c5896000828716254284101c5bb600142200e5d429a101c5896041420716258284101c5ab6007c2080e2942880e2c4946
  | 6, 0, 2 => 0x104011659410508e038b658082840e2d8284101c5a760a70208022d8284101ca8b67a15f080e2d80057e2038b5001420716355e820a1038b60afc2080e2d9e84101c59663e1440716258005401c58950014208442d4005100470b5
  | 6, 0, 3 => 0xa2038b50259285101c58960014220022d402c0a1038b500f4d080e2d4005101cb8950a2038b12d99e84342038b60a104072e259605088038b672082840e2d82be082008b60008284022d6005082038b60a2038b2e259e85088038b6
  | 6, 0, 4 => 0x14208025d41057c1038b67a1440716258005661038b57c1040716598002081c59654a142080e2d9e85082039760015784102d400508b838b5001420816494284100459265214208022d8005083c08b5001420802294284101c5a66
  | 6, 0, 5 => 0xaf82200e2d8284100458960b042200e2d8004401c5965
  | 7, 0, 0 => 0x5101c58950a1040716258284101c5a8600142080e5d4284101c59763e142080e2d8005088038b50a10407162982be082038b600082840e2d4284342038b6001040716594284101c59660014208022d5e85082038b6
  | 8, 0, 0 => 0x5082038b5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xada8358fdbc14bfffc000f03fc00f27febffffc3e0fffc3fcfffc3ff
  | 0, 1 => 0xfffc3fcf03c0000003c1ff03c3fff27c2b4f27c0000fc03ffce303e0
  | 0, 2 => 0xd83d4b0003ffffffc3ff02402b4fffc3fc0003c030fc03fcf03fc03
  | 0, 3 => 0xfffc2b4ce703f40243ca7ffffffc0003c0bf03c000fe7c3e0fffc358
  | 0, 4 => 0xd8014b0003c00fffc3ff01c3c1f0fc3ffffdbc358cff03e0fe7c3f4
  | 0, 5 => 0xfdbc358fe3c3e0f03c000fffc3f40003c000183c0bfffc3fcf03c000
  | 0, 6 => 0xd803ff0fc0000fe3c3e0f03c000fe3c3e0afe83fcfffc2b4fdbc358
  | 0, 7 => 0xf27fc00f27feb4ffffc000003c0300003ffffbc3f8fffffe0f03c000
  | 0, 8 => 0xfe7fff4ffffeb4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa928b1806fc6f7ffc2002f93ff9c003ce9cfff33e3a93cf9c06c0063
  | 0, 1 => 0xef3dffda93cf9c000cc1cf902061003c694000000006c0063ce313e1
  | 0, 2 => 0xffc396b003dffd06fc6f70000000fffffff56c30630000000fffffff
  | 0, 3 => 0xfffe696ce313e156c3063f93ff9c0000808f902000ce313e1a928b18
  | 0, 4 => 0x6c0063003df9cffc206300ccc1e56c3063a93cf9ccef13e3ce3d7f5
  | 0, 5 => 0xf92ab18ce3d7f5e93df9cffff7f7f90390831c280afffef9e003c694
  | 0, 6 => 0x6c006306c0002ef3dffdf93ef9cff333e1a928b18ffc2002f93bb98
  | 0, 7 => 0xf93ff9cf93ff9cfffff9e10c20020000061ef3dffdffffffff933380
  | 0, 8 => 0xff3fffdfffff9e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 66 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 66 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 66 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 66 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | 5 => 218
  | 6 => 255
  | 7 => 20
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf718553ac1caaa03a00b0f2c53b115820e54ed26
  | 5, 0 => 0x5573caa253e8650a537c72b851b8a3c5518309ae50923e364fa50eaf4f80a0404f3798774d2ff9e64c0d7a4d46769998462046b445ba8d1f42c3820c4225da1c4201a07840e592913fd98c903e2094573d444db03d1d08663bd523203ba056cf3b32e09735a04cd835417114329e8b683209d3572fa848e62f6c64e32d5cd7af2c8b9c0a2c4756df2bc847702af61ec92a3a5d1529cce6dd29ba930f27d06b4027882bf826b676f324cb6f3321f6dcda21982d6720ee82661f25662d19e3579419581fcf192b5528166a718612a67e2d12798e760fc5b5540f0260ba0da319820d35a34a0d211e790d1793b7093683f207a9100902b7264c027b31c6020dbb8e
  | 5, 1 => 0x967fd98b967b719a95f408df92949db791e5b37d917cb7c191715b769110c95590a66f0b8f2918408ef468288ebba2088e0f6f7a8cf9eeaa8b6131198a6d2ada88d5920588a6a67784e0fa63844252d883d22d5a8363d7d4824f001180e26b818069ad3d7f17b7687d44e9ed7d43f9b47bf4df697bc957dd7b592cb178b983f078b290d175e5d25e74c9c71073fdbed771825110702618a66ecbae436e55b14d6de83b156dd3b6446d2bb2cc6ce0e1406c1340da6b889296699167cb68a4bde067f9df2b67c86de066ba01f8667e7f546587b1f464ecc989606956516043ca00603797ba5cdbcc015c7301265af6caf45a85c5be5960afd658bf399257a93737
  | 5, 2 => 0xe504ed88e4fac21be266222de142fd8ee0fa4c4ee0a9b2d5e032fac6dfdebdeaddf781b8d9564b76d857fc68d47c2a99d3226381d25e1dc5d1a92454d070b1cdd0419aa8cfdefb5dcfbe7504cf7e460ece56dec0cd16f90fccc2bc33cbdfaa51ca933c53ca2ef6d2ca1db7a6c79aca1bc7335eb4c6d5942dc603df28c4eebf42c478a8c9c3e75581c3e5d254c34714c3c0226bf3bed0e0dfbcb357b3bb54b5b0bb35724bb8ea8786b81f3f3db3590055b34c1c3eb2eb8a1db1591820b0eba1e8b0c9d09dae96ff96ae861b9eabba4edeab7084eca66d24eaa5d75cbea470e4359fe9a6e79f8914c69f43449c9dcfa0319d892c919d2f93f39c9d5f149975d774
  | 5, 3 => 0xffb6be86ffaed8e7ff4efec5fd7d31b8fd4cf349fa051cc2f9d32df3f7327156f6657d28f4d6245ef223f341f1e317ebf1c36120eebdb5b1eeab4637eaf36ee6e943f00ce89edf8ee84c1628e82395fee7e3c378e7de9ff0e6e27ef6e62e0954e5c0931ce55b776a
  | 6, 0 => 0x31a80ded30d9886e3060454f305ed37a2fd609292da41d8f2d2ec19c2cc19fda2c72e1272c4877812c18e5692b20db122b11d46e2b0bc35a2aa5a5c72aa0cf3829dfe9032975b70c293946c125f6645224076732214ab403213b33881f67255c1ef85bda1d7b9c641c474f581c2d5a561c2b91e01c2883c71bd9d9201bc5544f1afd6b9b19c45e5419572e5e181c05f817a94e03170178b315ba0beb15b3777a15862d3b155028801518b703134e83c412edf1a312a67e2d125ffa721240e3960f6316090f0260ba0e6d31dd0bbb60490b95e6830b4dea1109310292090c821008ebf7d2087763c907ff205706b4a1570657c9850447e24702ba013b01b641ac
  | 6, 1 => 0x766ca3b675b96b537493c4e07361c2ea734caeea6d380ad06b26dd0e69e39a5d68420393670c46a462fea2b961acb0386091e3a95f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ed6ab825e63dae35dd032dd5cf4d2525b7c3a9358550ce0545ec2f5541ee3ac53f08e0653de0391518fca9750fd74fb501b71054fe008f64d0b67864b7aca9c4b74362b4a25c1144a002b7b494e4b3548d48d6a48c860c947e107764638bc034370c8e142ab3da941a37f504183712e408ebacf3efdfeb33e70bac73e081b1e3e03448f3cfbeaba3ce606333cd82c633aeb8cb53a9ef4f83983e33f396d0f6e378eeb793782538636af15f83483af6e346ace1631ca18e8
  | 6, 2 => 0xbcbfeb8dbc5f363ebb78fa15b8ac1506b5ee7c61b47a54fdb3e83135b2dd30a4b2273fe4b1857134b1720463b15e0708b03a8f68af39fffdaea3e454add9cbf9ac2d6267abeef6d2ab97bb5da74c888ca66fc276a5240f61a3954a7ca30732c09fed70fd9f150c9a9dae82859d1f6fec9b35481d9aae45cd95eb042e95b710d093d8ecdb93cbbcd993621e3d92e607d592cc13e3925c6e2e92590b09912c7f7390cdb0d08fff02ad8feb42498f97c61e8f12cb988ef468288eebea598ec3f0f58be91fc38a001e738978c2fe895ee1208902944a8114018c7f95e64c7f60166a7eb9f2877eb9964c7e3338b37cdff2217bd558587bb056417bb003667753fbaf
  | 6, 3 => 0xff7f26a1fdd207b7fd61eb87fd1d9b12fb112843fb02aea3fab971d8fa95386bf9f883e7f7eb74baf4e01087f33df63bf1098be0f0dd32ccf0dc2aa3ef6113a7eebe098eea138bede9732949e732c314e52f902fe3a77b58e3671ea8e021f484df9b2bafdd53badddcc9ce55dc502ae6dc3b20a1d9ec5d2dd9518d6cd9251cf4d8ba77a3d6dc53aed6572792d579ca03d578238bd50c53cbd3d117a3d2dbdfc6d2502e8fd1cd1ad8d0b1d339cfdefb5dce7882d4ce10085dcdf7ec3ecdeaa29bcc7c29d1cbf582fbcb4886e5ca1aedeac9f14586c84a408cc7dcca54c59e75ecc354cf67c22ab609c1d8da44c1a9de74bffd4df6bf8fd7bebefa30b4
  | 7, 0 => 0xff8168a2ff13f26aebb17d13bc640ccdbb341e12b5f0be62a967b5099d544d899113e5437a230fa4771306257407ca1a6cb2dc48638b81de5bafac8c47833b0343cbfcf33d5622630f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6098040a00008414a2601029040220582990408121048118a011029040e20520980409053208158a601028080e20564990408c50388140405102414c12050000000800104408a240102800000020001c208000000180064082000000052081c408002004140000003800000034898040800000004006288080000000
  | 1 => 0x19220a003044100005082800c0105001802080031441400070828004110400014208512008112020902204802046499040ac13008121262902800411054898040a5130081004071020080a2056281440a812008148240102000021040501c408410288108205102848c52050501c40a410088102420902b14c8205
  | 2 => 0x60882800811040010220a002004100064082800c9104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10204000
  | 5, 0 => 0x810402261090e220880b042078f1c3460b142440708103020a10182
  | 5, 1 => 0x85811d3804d8c082821a0c300840808219026061704149162a5038c
  | 5, 2 => 0x2a9520a04051a20410a840428104405060f4244e02343100e087cf05
  | 5, 3 => 0x187cc84028518c30a540208081194e10f054c74f8204311a42834202
  | 5, 4 => 0x18c4204105d80204bc7ae4a0968454202a25611611563031c0809502
  | 5, 5 => 0x88c10202cc60b58a02045a10784087811418bd232041021a029c204
  | 5, 6 => 0xc040a1061008080b358a012d18141276c106026ad012c
  | 6, 0 => 0x72ddc3d743dc867c2023d782c1041021cbb7409c9e0ae0f0410a1b84
  | 6, 1 => 0x7a3d402823140f80f423818c1d040ce86043c3c63f60f5c393c11c3e
  | 6, 2 => 0x6e2c2026e3c13f0ce45b71011e0550c01041ec211e7a1140c04a0104
  | 6, 3 => 0x3c222027ae619e1edc2377009b8b842c10f3cfc10812082045009e8c
  | 6, 4 => 0x70c06393cf603d70c043960a1d867a11c37182c63d10e449e50e8f04
  | 6, 5 => 0x3c79c8c863020f747a08209044385009d3904ec5c560081397809d04
  | 6, 6 => 0x4305bc6ee9b8b0479d3d3c3c78c3c2e28c86e858482e5e3f6ea1430
  | 6, 7 => 0x110f2872084bd080861e08205a8721858c18c05bd8af58057a11c82
  | 7, 0 => 0x1e3c78810204081e2078f1e204081e20408
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 5 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 6 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 7 => checkCutEntry dom_50 roots_50 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 84 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 84 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 84 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 84 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_59 goal_59 := by
    have h0 : isConstB dom_59 goal_59 = false := by decide +kernel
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

end S_59

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 0, 8)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 8), (0, 32), (1, 17), (2, 18), (3, 19), (4, 12), (4, 36), (5, 21), (6, 14), (6, 38), (7, 23), (9, 8), (10, 8), (9, 25), (10, 14), (10, 26), (11, 27), (13, 12), (13, 29), (15, 14), (15, 31), (16, 17), (16, 18), (16, 24), (16, 48), (49, 17), (22, 18), (51, 19), (20, 21), (20, 28), (20, 52), (53, 21), (22, 23), (22, 30), (22, 54), (55, 23), (57, 25), (59, 27), (61, 29), (63, 31), (33, 32), (34, 32), (34, 38), (34, 50), (37, 36), (39, 38), (41, 40), (42, 40), (42, 46), (42, 58), (45, 44), (47, 46), (49, 48), (51, 50), (53, 52), (55, 54), (57, 56), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 0, 1, 2, 3, 4, 4, 5, 6, 6, 7, 9, 10, 9, 10, 10, 11, 13, 13, 15, 15, 16, 16, 16, 16, 49, 22, 51, 20, 20, 20, 53, 22, 22, 22, 55, 57, 59, 61, 63, 33, 34, 34, 34, 37, 39, 41, 42, 42, 42, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63]
def r2sG : List Nat := [8, 32, 17, 18, 19, 12, 36, 21, 14, 38, 23, 8, 8, 25, 14, 26, 27, 12, 29, 14, 31, 17, 18, 24, 48, 17, 18, 19, 21, 28, 52, 21, 23, 30, 54, 23, 25, 27, 29, 31, 32, 32, 38, 50, 36, 38, 40, 40, 46, 58, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [69540872980488]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 101
  | 6 => 476
  | 7 => 661
  | 8 => 191
  | 9 => 20
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6739c042560d86ae30cd63aa0a43a983
  | 5, 0 => 0x9d70617994e757b99215e67f91311fcc8efd039f8e1ba42f8df75c2c8cf6cf968c6d73908abe39d28a61f62f8770ad6283569c6b81d408e97f309b657bf30dc071aaeea96f0e96896dcb62c16b9db4326a7fdc5f692c38a464f9ce5062b90b9e629a7d325dd5b0c65d79e4dd5d3bea725b68f5ec5b096b1855cf8d725257fa2651ccbbed4e6e31da4a741fd148105b0f45dabde94437c9af42ec35b0428d716f402e2e403e39c1533cc5895f3be316713b7785073afb1a842c0170952703751d22816b0e1d2bf3231cd20a8118f979211854493e15a5a4271279d2b0125b444412108586109688ec0fbcc9f60dc457460d4a4d4702982cd401ebd48e003cb0ac
  | 5, 1 => 0xf9b4960ef78ef3bdf3c95caae9d280b6e6b74620e430f917df26f158dcfe6750dcfafcf7dafd72c0d7e95047d3d5a4b0d36c60a6d1b43a5bd154ce4cd04b524dd0088547ca2fb17bc8ba4033c4afc5c0c4041ccfc156d7efbf7d9108bb78f592ba395494ba0da385b7bad9f3b5800ab8b563cac0b540c97db0cd09cdaebb359da8d98a6fa4c8fd95a424b273a38d92209dcb1f8e
  | 6, 0 => 0x1d83ca841d7365801d3d1da41cc9d5751caf08fd1c8657891c7835d01c4ca5381c0e3e081befaf9c1b8e928c1a849d6819035cc81900f8aa18f8323617a96ecc178b6ae216911cdc15c45071150eeaa1146e8f8b13e445df13dcd0bf135ae9d912aa85af128b9d711288d1391267fea5121dbb1f1200b56a11bc82c911abb01b114f6c781141baa410d26b110fdbca5c0ebbdfe60cd58d340bdb199f0bd411640bad2c900b9bcd040b6c7c7d0ad4f86c09bc6f18097cfaec0972cc72088cedd7076b9aac069f1b31067485ed063bc34e05715e3b04472e320408dd3b03fa33b7036642ab02e0840902245ed001e6b4ad01d6aa6201c8264101658d7901072089
  | 6, 1 => 0x446fdace4437c9af44136c3c440a22dd4377998b430661fd42ee037342c9bb7042c0122d42ba935f4283b1dc42489fa84224ddfd41f1f929415a92954126cadd40adfd163fa469c13e469ff83c1016f03c065c673afb1a843abdbf1e3956271938e02c0f37ba8016367a4b5e34d4440f345d317b3402faa931c74efa31a1526e30ca7ea630abc76b3052a985304fe6752f8b7e9d2f5590e42e3241ee2c63e2322b728bd42b1228bc2a02f34b2939a00e287b697b273877fc2720952b270be00a26e0044d26cde59f2656562b258d814f2586cc5224f2e69c249b79c923a8da7f239c538222a5b2cd215d1aad1f2130461f0b83781e08e4c21e0096351d8db891
  | 6, 2 => 0x660f12ec65e3734e6487bbb563f1937c63ba15d861fef4d761eae90961cd42996018d6b95f84b7635ea1ac355e4c72aa5e1e2fff5d9e84835c0439a35bebd32c5ba7e1ac5ac31af95a54710259fba806599b5cd9594637ec5912cc3b58a1b0a457ad9f5c57aad39a5738c89656f5fb9056c593e35677ba6355b7ebe4545034ff5426324d53db258252f160c7526f3f6851d5629251d2ffe45192f7f9517b6de550be3ba750b7421950974e524fe742e54fa2bed94e3c8a234c9b6b3b4bf190504bc8dbc94b6b18e94af193184acaefcf4a95549f4a8da8184a568a344a2a2bbc482d37294763c2dd474c8e96474285434726717546cce31a46943904460220ce
  | 6, 3 => 0x8401eb2083fec292836a848c82d5566482ceb43582b129fd822533ad81dff07a80a20c57805b5aca7f93aeee7f0210bf7e7c6a067e15b6507df424197dd453c97dbd69837d8c9f777d594f397d4d2b4b7ab6d2f37a2b1bcf799353ac794ca21f79222eb978e88482772dd00776fd771b7681300676360b0a761dafd77615257c75b8abc2744ff04c743d46ea742b347674279f8b73a5ab8e7362d5ef732233567262b6637130ce3c70adc0e170800c2c704a1b476f78fb5c6f69e0c16f194c076e79b8b76e2fec0e6db6ada06cc590776c7f630c6c1b7f226be933226b6f84576af9eb1a6a8b5b726a8acdf06a1328c16a0153b2690dad82667b89e2661467a1
  | 6, 4 => 0xa2b5e5e0a1cde9f3a19c959ca13eba429fa69e899ecdf1f09e2c253c9e142b9a9dfe68179df076dd9d260f109ca5c2e59c931a709c0b99fd9b08a85b9af5e89b9a85f3189a64879f9a63130a9a22b31d99d953fd99c9bd4499bac5919948ba8d98ac184e97b606339783ff3596ea7529953bb17894ef1c1e94e27bc594b1cd8f9452a52a93e72ff093d50124933e566a91599aeb90aec243909d84099096fc15905687e88fe3a2af8f85af878f4176b68edc18bc8df75c2c8dd8cdc08bb26cf38ba5e7ad8b26eecc8b22b13a8b0d7b3d89f7ae2189a084b78973b4d48923dcfe89018edf88a42afb887aa1f588749379883ebfea87a509a0872a26f58539f894
  | 6, 5 => 0xcc3d8f26cbe93083cbe4c62acbcf051acbb076aecb8a041acb7dcfbbcb4f599ec9ebbb56c9c0c485c9b77f35c993f1bec9016201c8416a76c7cef2d8c7c87273c74c31f4c6ff68ffc69f7fb1c6505dabc5d647fec527379cc48f293ac44e2d4dc3616c44c3553aa2c3412ffdc3221e93c2694e9dc264fb50c1803fd9bfb8344abe5dd877bd279bb1bbed5f3eb991e316b845fd01b6377990b5db8d8fb5cb4dddb58e00f9b542af52b21a51edb216d057b20c7b87b1dd99a1b174b9edb05f6462af4a33eeaed5826eae8def7dad1e8f14acfaca65abcd0d6fab71abd9ab29d5a5aa7b696da96ee157a8edc349a8c47775a65bd2f7a59b93efa4285eb2a410cd35
  | 6, 6 => 0xf4b8d90af43afbeaf41c6d7ef3faa1c2f28b2a7bf2050ed1f1b2c03bf11b59a7f0b575b5f0a6cad2f019aeedefcd79c8ef96949cebe74499eb0a9095eb045b3eeafe0066eaf4b274eae6fb16e9ba5d4be987f37be8fa658ee769c97fe729ae17e659e571e53363bbe4675b26e459560ee42960bbe3cc4493e37d8f58e095c0d6df3bdb43df379f54dedb4a1ddeaeae9bde5a24fbdcbd03bbdc91d1c2dbfc4b80dbd5d461d9e94b4cd95bab01d87bcc47d7c4a83bd7598fd9d73faa81d681258dd6273cebd6017a11d5d747bfd55ba823d1fe5267d1f394a6d1b29df3d0f47166d0bc9dfad044f370cea1b901ce4cef78cdcbd865cdc9abd4cd0a2ee1cc3dfa47
  | 6, 7 => 0xfff70c0dff7b3ceffc64e0aefc0fc5c9fbd1cb5efbcd7a1afb9dd212fb89a2dbfb2fd198fa03d20af9344831f912418bf90a28f3f89864f2f7da960ff72dea14f72489eff7121fedf6d03a18f683b4c0f6550016f61abbc9f5f62b29f5b020d9f5a0b63ef58f33caf4f7ec1df4ccb771
  | 7, 0 => 0x1639c5c215dbd96f1530eee714fd141614f105b114d22dbd14c64409143162c812f1bb3612f08f4312dd98a112d4145e12c0f47e12a5b21f12935df61267fea51229efcd1207655a1157f08910a1b9c3108dfb00108866b01082e40b107c41a7102dc9f810185dbd0fd2311f0fac8e100edf210f0ebbdfe60e7e84800e22363c0da567690d16ec7b0d0994b80c7ffea00bd411640bd16bcb0b87a54f0b84a54b0b1543f80ab1600e0a668a080a200d4a0a0390e6097f4255093c754f08c6990308a3c86a0754e3fc074a9e1906675ff605985794051e0e3304fa6d9d0446c58203abbc9e03a7026c037f5e26036321e002120cf801c7bd4b0118921800ac236c
  | 7, 1 => 0x2fa0d4092f4cd03b2f3364f52f114bbe2eb3210d2e19b6e22cfd4cb22c002f4b2b045b022af61e482aa8dd792a861a0b2a5553532a02da8f29d53e9629b7a5ed28f1f704283bdc1f282ec36b2802931327f3380326c045b626b85e4826b3ea2a2608529425d07e9b2527874b24868b0923e95a4622f43aa0228eabcb220e8aa621d3fb2b2197efbb216592fb20e47f5820d19b3520a83bda1f6445561f49e7111f29ad171eb906901e6d8bf11d6d20af1d31547f1b7bcb871b5427411b401b731ac542801a76b50e1a6c2b541a23412a1999832f196903a2195f461518c0fcbb185ae160183516f717f7ae1017e0543f17d900ce17c41037178afa52172af90d
  | 7, 2 => 0x4c43252a4b8f344c4b0bda964aee95694aa7f6ac49ca78f449c17b62498b1467494735504938d5194904d4694819470e474c8e96472e002a46f8474e46cce31a46a5aa93465ec409461b7ae345b5059c45b2bcb644327f684362abf242cae76342c9bb704292c41e423d3c4e422a1c6e408655d94084cc37407f595f4059ba233f96f1e83e4848ff3da547b63d9cb1693d53f4fc3d2ac41d3cbfb6f63b27d3a13970a0b438f9f1d0380d240237f2c06537ccf07c3749568336be0bec36b24fbe35b6ff9a35a4da9635017f843490cfe23477f3fa340c055d3389510b33102a5c32e8861632e0e3de32a1d4893278a3aa327079fb32008a2930f1c3a63098c381
  | 7, 3 => 0x63a7e1b262e9c1c962e0a3b1627cbfc76219a9df619b706161403f7f60d99d8460d6c195608177715f7332555f4dc8b15ebc28465e2d20ca5bfd49d85bebd32c5bc6de3d5b0dcb595af5a7185ad7cc6a5aaa28805a5f46385a01835859d2e09258fabdf658ae9f1958a0143c582e833e569f4fe15611198655cf56fe55ac70c555ab974255a0b5dc5589eea55539a68b552427a054f8641d54e35c905438ec1953b9ba0953b36f745377e5875350cf7352c9be7452a9d6ab529decf751ccfdab5198072c50d9319f508168074ed9942f4ecd7c284eabb3414e53ea954e1e8e314df6584b4db45cd24d3c625a4cefaf374cc3be474c9cd07f4c8db5434c6e9e1d
  | 7, 4 => 0x80583af67faca3607fa590157f9239447e9e811e7debd82b7da35fb77d5f803b7cdd11327c6ce8657bba2dba7bac4d1a7b09e3c77a7502867a111e9c7a0eec3279f15f8f79c23d667904943c787adaf4786dfc5977b2125f776db15b772fe0de7711717b77072c577603aaa77600f8b775d26a9f75201c5374ff7fa474ab750f74107c2073d7229473cdc65f737fe7a972a2136b7217b12271d28992711b87ca6fc2e2136f987e2f6f309df76f29fb936d5eb7c06d3049b76c98e3236c97a56b6c65454a6bc4a6676b237dc36ad542766a9e878f696e48b968cdc73668b9841c667b89e26625159d65cb2166658fbd4d6588ecc06570668364ab09646417ee45
  | 7, 5 => 0x9441b18094412ab393810ddf93479e1591cbf9309174dd869121c3dc9098f311902705c58f037d7a8e7ef1ed8e5910f58e3ecefd8d2939978c0c4c008c000bf48befb9a88b54b0c48b5384d18b48c7108b34a47b8b07d05d8af653848a8e0fa58991e5598937da5e88b5cdd988b59c8a87f6eb6b87a221e287428a318719d8bd8705671286fec4ae85a908c185932cb18592c1908574e5528539f89484f31695844f1631844d2e45843a0e6583ee054e83e79ad983b377ea83996f82838cae8a8381d86c82e9242882b7dc98829647d0828b485b82771924823c15fd8232e66481a9161581a6e3df8167be34811da4dd80afcb1280a2905180a1645e808420a2
  | 7, 6 => 0xad6167e4ad4fd42cad1dd3c2ad1082d8ac5f1aa1abe05ce5abd61055aadedeb1aa7106eeaa708c11a90d5b2ea8e6f272a8a72a10a86dbc2ca84a90f6a8206948a7352dc1a716169ba6ff52c9a6b4d594a60e8feca4d1a43aa468f3e0a462bf88a4011212a3b74bbea3318839a2e90f99a2dd25e5a29ebe27a26028aca1908e8da178a14fa1745b98a13bd84ba11703f9a0bf0ec6a0a97e279ff9507e9fb440729f505c889e99c5e79e9323839e2dbe589dd6d0349d7e93259d2176fd9c6f382f9bce6d3a9b8e2a269b2dce579b2c44b59afff91c9a56ee5699fe87bf990b3168984429e79836ef269803e1059771c12e9749988296add4e5966fda7a95d908dc
  | 7, 7 => 0xc67e5ad2c62abf9ec5a16398c5269e35c4f0ff6ec4c7ce8fc442d85bc3f229dac3d2616fc3c143e6c395e637c317b5fbc2df77a7c22f72eac1e22041bff53263bfc4b2d6bf90f5b8be4f5a30be1fbf6bbdc6c992bdbc3f11bd318850bcf73fb9bc3788a3bbb4f983bb21f33dbad36796ba7dee50ba1aaad3b94c3e77b90d0024b8fc839eb8b4c543b88ec8b7b7401fceb73d5cbeb732dc51b6b913f1b58df277b526fdc8b522ac84b4ded545b496566bb29c2d66b26f73fdb1d2d40ab1a60c98b1514e89b0e7594fb0b39c0bb0701990b02ea413b00e18b2af8ad50eaf85cf8daf4b5d93aefb6134aede2913ae1bfba2ae0e0b74adf95653adcd7a96adbb5be8
  | 7, 8 => 0xe0231809df6f1cf8de9849e3de5a6baaddb15119dd58a27bdd4acc15dd3dc04edc0ad740dbf4b8b4dbe7b969db5079e6db3dab48daec7f16da8e8008da541bdeda46e11dda161a65d9d510f8d96a27e9d8e5b329d88225c5d8162950d7f9dca0d7899138d78489b0d75911abd5f14b03d5b41e40d5340983d466f399d3eac63ed3cbe778d388e184d3787394d2f50777d2dc82e1d2b65212d2a8e508d2588f32d1816841d17225bbd158b6cdd0e1c93fd0e09d4cd0a87135ce7e9b12cdc18071cdaffc61ccbf29a0cb49d687cb11b533cb00e285caf5ba38ca4770c4c9f3d846c93615f1c8284d85c75e4d5ec722c4afc703eb0ec703088cc6aa6d36c682d76b
  | 7, 9 => 0xf991739bf90a28f3f8ffd0fff8f99c2bf80f98eef7c43d1bf690dbe6f66671a5f657570af635a2a4f60892c1f4ca2b9bf4a423e9f3dbc5eff36d449cf36cd955f318ff3cf308f56bf2ab5983f280ddebf22bae07f20fcb3bf1fe0360f1eae380f1784439f12222e6f10b532bf0471cebefcd79c8ef901e62ef57b8faef489e5feef3d63deedc5c93ee9fbcd2ee297679ee28865dee064d01ede6024cedd67fabed5fa32aed5d787becd22522ec7371aeebf3a490ebeca87feb535dafeaf684d8eaa78c21ea7dae23ea00f9d5e8bab8e2e81e81e3e71abdcee67ed2fee4c83ad8e4c7be3ee3518b52e320b0f0e29557f5e1c1513be0a9b7dee0883ba4e03536b7
  | 7, 10 => 0xff9df7edff60075cff0a3806fed6b074fdeaed64fd380cd7fcb023d3fca6220bfc9d03f3fc5b9467fc1eeddafbd8e446fb50f6a5fb508ff4fb3af9c0fb2abd33fb1cf21bfaf93d5efaafc4fffa9321d7fa09d96d
  | 8, 0 => 0x6001d5a75e4e7aea5e26d6a45d3edab75a910ab555fdc57d55da718055c46a995593a3e155239fa454552b8653fb90b34fc50ce44cd640494b51ab27497c382f467e6c0142de0743409f8ab43f6fb3563efe3b2b3eca17bc3d8f40cf3d7b1e3a3d4337b83d3ccd433bcc4b8e3afc164934bd92e333641e9c31c32ec3305c5ec12f21b87a2e00a7792d505d8625ee158d25ba77b42595651923937e851ede1f2a1dbf2e791c3bd1d81a2ecfee186b8f5c179ba5681723715415303b881439cce413b478a2131d3b5411f546a610739a890cd4669f0af1fed60ae68dfb09efeca509d69a7105e2e7ad04e466b6031fab5e02c7e1c602976239025a06d300f26ece
  | 8, 1 => 0xab4015eaa8aceb64a89dd0c9a77db8c7a6ea9da8a5b35314a54f6f2aa3bebdf8a3ac4ce7a06ff0389e1d6d429cee05e09ca6bdbc9bea8a5f9bce994c9b0132a1999e3acc94dbd1b49492ddb2936b4ccf917f8e9790dec3a28f0950aa8d8425078c0b847c87052ecb85cf5b43859d96c684fccbd1849f08f183490ab0810644fc8077f7197d475c447c3a52057b7c8fb0794a64cd7774f1d576b73a4774e1c74f747725a774289a0073e927a173d320ba71e3fb216d7b8cdc6d686cfc6bc4a6676afb3f026ad542766986998d6983d67d68db01f767712e0c67360e8c6722ad0067108e526438425e61fc5c7a61759bb2608a602b60548533603fd0126013f455
  | 8, 2 => 0xffb3f673ff0a3806fdf4a2a0fc2019cdfc1eeddafb7f4ed8f98cef47f8ec2452f8350b36f2c5d31ef147f2cfeecba126eeb98278ec361648ebe13684eb406b8fe8a202a5e6527f1ce44b50b2e3aa85bde27df1c3e1c02f6ee183f5d5e157c57dda39b1c2d71460e3d41a74ead3ac0cbad304bc80d2eeb599d14ce07ad11942a1d118e234ce276027ce1b7673cd869532cc1626e8c9d81675c9d17411c982fc62c77768a6c70cbdc8c66c1ee5c6579413c4d9d7b5c3827a75c3753fb4c2d474bfbd880469bbd7439fb9a45e1db68d3f41b5f2365db35f0bd7b141b29ab0316723af8e44b8aeec9bcaae1f5e05adf62d26ad7136f2ad70b361acd99b96
  | 9, 0 => 0xf8c4e5c0ee12c54dc43bc065bc1d1430ba47a138b749d50ab03b1c5f8061f0325d017f514e31041e46d957713ef2c9303e51fe3b358f846f26bd9f66242a74e0196926bf19570811167ebc1d0ee8d64b
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000ffffffffffff00000000ff00ff00ff00ff00aaaa5555aaaa5555ffffffffff00ff00f3f3f3f3f3f3f3f3aaaaffff0000ffffaaaaaaaaaaaaaaaa
  | 0, 1 => 0x40404040404040400000000ffffffffffffffff11111111ffff1111ffff1111f0f0f0f0f0f0f0f0ffffffffffaaffaaaaaaaeaeaeaeaeae0000ffff0000ffff
  | 0, 2 => 0xffaaffaaffaaffaaf0f0f1f1f0f0f1f10055005500550055f1f1f1f1f1f1f1f1eeee0000eeee00005555555555555555ffffffff0000ffff0000ffff00000000
  | 0, 3 => 0xff00ff0000eeee0000eeeeffffffff0000aaaa5151515151515151fffff1f1fffff1f1f1f10000f1f10000ffff0000ffff000000000000ffff0000
  | 0, 4 => 0xffaeffaeffaeffae0c0c04040c0c04045555000055550000f3f3f3f3f3f3f3f0ff00ffaaff00ffaaaeaeaeaeaeaeaeae0505050505050505ffaaff00ffaaff00
  | 0, 5 => 0xffffff00ff00ff00000000000000fffff3f3f1f1f3f3f1f1ffff000000000000040404040c0c0c0c000055550000fffff1f1f1f1f3f3f3f3f1f1f3f3f1f1f3f3
  | 0, 6 => 0xffff0000ff000000000000ff00ff00ff0505000005050000aaaaa0a0aaaaa0a0fffff1f1000000001111ffff1111ffffff00ffffff00ff00aeae0000aeae0000
  | 0, 7 => 0xcccccccccccccccc04040c0c04040c0c1111eeee1111eeeeaaaaaaaa000000003333333333333333ffff3333cccc3333aaaaaaaaaaffaaffffffffffffffff00
  | 0, 8 => 0xffff5151ffff5151aaaaffffaaaaffff0000aaaa0000aaaaf0f0f3f3f3f3f3f3f0f0f3f3f0f0f3f3fafafafafafafafaffff0000eeee0000eeee1111eeee1111
  | 0, 9 => 0xf1f1f0f0f1f1f0f0f3f3f3f3f3f3f300aaaaaaaaaaaaaa00ffff0000ff0000ff0000000000550055f1f1f1f1f100f100ffaaffaaff00ff0000000c0c0c0c0c0c
  | 0, 10 => 0xffffaaaaffffaaaafefefefefefefefefefe0000fefe0000ffffffffaaaaaaaaf0f0f3f3f0f3f3f3fafa0505fafa0505aaaa0000aaaa00000000555500005555
  | 0, 11 => 0xffffccccffffccccffee0000ffee0000fafaf0f0fafaf0f0ffffffffffff00001111111111111111eeeeeeeeeeeeeeeeffff0000ffff00ff0000000000ff0000
  | 0, 12 => 0x50505050f0f0f0fffff0000ffff1111bbbbaaaabbbbaaaaffffeeeeffffeeeefafa0000fafa00000000050500000505ccccffffccccffffffffffff00003333
  | 0, 13 => 0xeeeeeeeeee00ee00f0f0f0f0f0f0f0ffafafaaaaafafaaaafcfcfefefcfcfefef0f0fafaf0f0fafaeeeeeeeeeeeeeeaaffff0101ffff01010101010101010101
  | 0, 14 => 0xfffff0f0fffaf0f01111333311113333aaaaaaaa00ff00fffafafffffafaffff0000fafa0000fafaffffccccffeeccccfffffafafffafafaeeeeeeeeeeeeee00
  | 0, 15 => 0xfffff0f0f0f0f0f0ffffccccffccccccffffffffffffaaaaffffffaaffffffaaffffffff00005555fafafbfbfafafbfbf0f0f0f0f3f3f3f33333111133331111
  | 1, 0 => 0xfcfcfffffcfcffffffffffffffccffcccccccccccccccc00f0f1f0f1f0f1f0f1ffffffffeeeeeeeeffffffffccccccccffff0000cccc0000fffff0f0fff0f0f0
  | 1, 1 => 0xffff0000ffee0000ccccfefeccccfefe0000333300003333fafaf8f8fafaf8f80f0f05050f0f0505ffff000000ff00ff11110000111100008888aaaa8888aaaa
  | 1, 2 => 0xf0f0f0f0f0f00000000ffffcccc0000333300333333cccceeeecccceeee55555050555550505555555555555500eeeeffffeeeeffff00000f0f000f0f0f
  | 1, 3 => 0xaaaaaaaaaaaaaafff0f0f0f0f1f1f1f1ffffaaaaffff0000f8f8fafaf8f8fafafffffafafff0faf00000ffff0000eeeeffffffffffffffaaffff0000ffaa0000
  | 1, 4 => 0x11ffff0011ffffaaaa8888aaaa888800ff000000ff00ffffffffffffeeffee01013333010133330000fefe0000fefe0000333333333333f0f0f0f0f0f3f0f3
  | 1, 5 => 0xfafafafaf0f0f0f00000ffff1111ffffcccccccccccccc88aaaabbbbaaaabbbb0101ffff0101ffffccccccccccccccff05050f0f05050f0ffffffafafffffafa
  | 1, 6 => 0x101030301010303ffff0011ffff0011fffffefefffffefeffffeeeeffcceecc0000ffee0000ffeeffffffff00ff000000000000000000fffefefefefcfcfcfc
  | 1, 7 => 0x111100001111aaaaafafaaaaafafffff0000fefe0000fefeccccfefeccccfafafafac8c8c8c8fffffcfcfffcfcfc5555444455554444ffffccccff00cc00
  | 1, 8 => 0xfffffffff1f1f1f111111111333333330000ffff0000ff00ffffeeeeffeeeeeeeeeecccceeeeccccff88ffaaff88ffaafffffcfcfcfcfcfcfafac8c8fafac8c8
  | 1, 9 => 0xffffffffffffcccc0505040405050404fefefcfcfefefcfcf0f0f0f0f0f0f3f3ffffcccc00000000c8c8fafac8c8fafaffaaff88ffaaff883333333333333300
  | 1, 10 => 0xffffffffeeee00004444444444444444000000001111111100000000333333330011001100110011fffffffffafafafaddddccccddddccccffffffeeffffffee
  | 1, 11 => 0x3333ffffeeeeffffcccceeeeeeeeccccccccffaaffffffaaffffffffffffffffffccffffaaaaffaaaaaaffffccccccccccccccccffffcccccccc
  | 1, 12 => 0xfffffffffffafffaccccddddccccddddffffffccff00ff00fffffffffffffafaffffffccffccffcc0000000000005555eeeeaaaaeeeeaaaaccccccccffffcccc
  | 1, 13 => 0xfffffafafffff0f0fffffffffefefefeffffffffffffeeeeeeeeeeeeeeee0000ccccccccccffccff0000005500000055ffeeffeeffeeffeeffffaaaaff00aa00
  | 1, 14 => 0xffffaaaaeeeeaaaa00000000003300330000ffff0000cccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60509084070502004060502044030201004
  | 5, 0, 0 => 0x1d190502005030614000850605121c085060c0514125061b051a00503190200185051400080e5170200080e5060516130050602001508506051413125110502001050306000f08505000f080e5030d0c0b0050a060200085
  | 5, 0, 1 => 0x6171413005190200150e5060528130050605001c08506192722215060c051400506050026085061905251c5030619240050623020008506052221085061914001f506200200085060514130050619000f1f5060514001e5
  | 5, 0, 2 => 0x631020008506052230215062f0200085060200081f5060522000851d0502000852c0502002e5060514120850617021208506052d0008503111902005032c02000850605002b085060c1714005060502002a506052900085
  | 5, 0, 3 => 0x60528000850617000f0850302003c085030b01003b5063a050b005030d1914005060514000850619023900538063702005030200080e50619020036506190522355061905143453319051400506051400325192c02001f5
  | 5, 0, 4 => 0x6050008485051413000e5064705121c5060502464550605440008506050b043b50605431300506054222085064105140051902003c1f506050b400050b3f01001f506171400085031102000850605003e08506050b003d5
  | 5, 0, 5 => 0x605523f00506050251505060c054f00507050b003b5030602120850306194e0050605020100503060c14005030619024d5064c0b3f005050212080e5061902004b5030614130050c0514000e50619144a00506490200085
  | 5, 0, 6 => 0x61902121f5061923020055405023c08503061953005064705001c5
  | 6, 0, 0 => 0x5c190502000e606170b13005b60605423f001e6000306020008506170b5a001e600065705025150a030619020060605425a0032606590b3f00586192c0b003b1f6061905283f0060657190514006030655423f006065719170200600061905001c50306565542006
  | 6, 0, 1 => 0x6190b003b3660666050b5a0060619050b655b6060c170b005b60664050b13006060b3f39000860605633f00626060c050b5a006000619052900506173f002108606050b61001e60360190b3f006190514005b0e6061917143f006065f5e170b00606055d003b086
  | 6, 0, 2 => 0x6050b125b0860003192c02005061905423f6d6060c050b1300603061914005b606190b39003b606056c6b000863806370b003b6061917003b2160306190b6a006061905435a00606190542006865c03061902006066905420068606053f0067086030b003b080e6
  | 6, 0, 3 => 0x6050b130076603190b3f007560605743f007360605020008106065f1905140061905145a000e6067219170b006030671193f0060006190514125000619170212506050b5a1232606195642001f6030b003c3b0860306190b7000603060b6f130060306196e3f006
  | 6, 0, 4 => 0x605020012086062c050200086066905423f0060664170b13006066905564200600061902001f50657050b3f046060c05423f0060619050b5a656060c170b5a0060619050212256061b19051400606050b007808606050b3f121e60619054f005b60a0677193f006
  | 6, 0, 5 => 0x619054f5a0060b3f003c081f60619050246006067c1917020060a06190b3f3960619054361006037b190b3f0060619057a3f006060500210f08603110b003b0860619056b003b60619174200686061905793f126030619145a00600062f19020051106190502006
  | 6, 0, 6 => 0x61905005b2160542003b080e6830619051400606050b00321e60311190b5a006000605141300582061905140060605143f00086065f81170b006190b003c3b1f6030680195a006067f05003b08603067e194200606050b00325b67d061905020060657050200086
  | 6, 0, 7 => 0x65f05421300600060c051400500031902000e58606190b6f00600030b3f010055406050200086030d190b005b606050b005b0860306194285006110b3f00081f60605003b210860605020008456061917843f006061905433f126060556421208606050b463b456
  | 6, 0, 8 => 0x605021208500031902003c506490b003b08606053f008b086198a0b3f001f60619051400896030642003b086060b5a00081f606050b5a88086060555423f1260006190514005061905874300606055a130021606050b5a00326060556554212606190b3f394b6
  | 6, 0, 9 => 0x6050b91001e6031119423f0060664050b003263806370b85006060b133f001f60a065e0b3f00603060b3f4d0860306193f00906068f170b3f0060605428e000860681050b008d6060b3f00084b606058c3f0008600061917000f5061905020025603067e190b126
  | 6, 0, 10 => 0x60502003c08606050b01003b60306190b8512606190514125b606170b005b086061905423f93606054200680860306190b4d3b60d061905140065c06190502126050b123b080e606190b003b4b600061905280050306190b3f926030d190b5a00606050200080e6
  | 6, 0, 11 => 0x6053f0008976030680193f12603190b3f009665e170b3f000e6190502000e18606423f00081f603060b123b08619050200080e606170b3f001e60306190b009560605423f003260605554200686000619171400506170b5a00326065f050b1312606050b9400086
  | 6, 0, 12 => 0x3068f0b5a0069906980b3f0061106050200086061905145a126030619020008603061937020060666050b3f0060311190b3f1263806370b5a006061917793f00606571905025160641050b005b60006050b3f045061942003b1f6060c050b3f00606050b513b506
  | 6, 0, 13 => 0x69d0502005050b13005b0e606190502002e606059c3f0008603069b193f006005c2c05020050006190544005050b5a001e0e606050b5a009a60a067e190b00606056b003b08606050b007608606190b3f4d1f657190502000e603061902001f6061905165a006
  | 6, 0, 14 => 0x65f1905790060c050b005b0e60006194902005060c170b3f00654050b3c3b0860306571902006060b3f12081f6053f0021080e6030619a03f00606051413005b61905143f000e606050246000860306190b3f9f606050b3f1232606190500350f60619059e5a006
  | 6, 0, 15 => 0x61917433f00603063f00210860617564200086190b3f00751f6380637423f00603110b5a00086060c0514005b6030619143f00606190b123b1f61905003b210e60a06190b8500603060b13005b60619230b003b6000605000f08506050b0008a1603060b5a001e6
  | 6, 1, 0 => 0xa06191702006060b3f00a50860a0680193f006030619003b2165c061905000f600190502120e5061755423f006a406190b6f006066441050b00606175655420060619054200a360605423f00a2603060c0b005b60605564200a260a060b003b08606190514005b6
  | 6, 1, 1 => 0x306190212506053f00a908606a80563003b664050b13000e68206050b001e60a11190b3f006380306190200606170b3f00a760c050b5a000e6060542123b0860619050ba65b60007050b3f0050a0672190b006000605140008500061702000850605145a13006
  | 6, 1, 2 => 0x311423f000860605793f000863806370b3f12606055a00210865c0619051400606190500216865c06191702006170b003b080e6061905141a0060306190b854d6060b003b1508619054200680e60306190baa006060c05145a0068306050b001e611050b003b106
  | 6, 1, 3 => 0x6193f00211f60605133f0021603061942006860619051413006067c980b3f0060605423f00ab60619050b5aac6065f170b130060605564200ab60306640b130060619053f6d216065f05554200603190b003b18606191714005b603060c0b5a006061905003ba96
  | 6, 1, 4 => 0x6170b3f00b36061917145a00682060c050b00600541905023c506054213005b60605425a001e6b2190b3f001f6067719173f006060c1905140061d19050b003b606370b3f00b160605b0af0008606050b5a00ae60a06190bad0060664190514006060542000f086
  | 6, 1, 5 => 0x60c050b008960619170b3f396001905000f0e5000a06190200506170b3f00326060c0542005b60619055d00b7606050b13008d606b6170b3f006820619054300603110b3f1208683060c050b006061905021208606b50555420060306b4190b006030d190b3f006
  | 6, 1, 6 => 0x50b005b080e606bd05564200600030619000f50605bc4200086061905020050606230b003b08606050b13125b60605bb3f0008606050b5a121e60306ba80190060619050b5ab960a068f0b3f006061905280076606200b003b0868606b8190b0060657190502126
  | 6, 1, 7 => 0x3060b85000860664054213006060514005b08600190514000e500191702000e50605bc55420060d060c050b006050b5a00320e60006190200155061905163f00606050b1300bf65c06050200086060c05425a006061905423fbe606bd05423f0060605af003b086
  | 6, 1, 8 => 0x61905121c503060b5a0032606190528c3006190b003b150e603060b005b086061742003b086060502005108606c20b3f000860619059e3f0060619050b3f04606c17f05000860b3f0015080e6060c050b125b6050b3f001e0e606050b3f009a60605c03f00086
  | 6, 1, 9 => 0x65f810542006061905020018603068019003b60605145a0008603110b3f00c5606050b003b2a6067e190b001f6069d19050200606050b005b1e65c192c05020060306c4190b00603060b3f001e63806370b3f4d60a110b3f000865c065705020060003061914005
  | 6, 1, 10 => 0xc050b3f000e606190b85001f606a81905000f60306190b00c8606170b123b08606050b5aa6086c7061905140060619054212686060514133f00603198a0b3f0060311190b003b6061905000f086032c0b003b08606050b00c60860664050b13126060c050b5a126
  | 6, 1, 11 => 0x62f0b003b086061905140008606191702000860605560021086060b003b081f606571905000f61905433f000e605564200080e606190b005b1f606053fca000861d050b003b08606050b13005b6060c05143f0062c050b003b2e606c90b3f000860311570b3f006
  | 6, 1, 12 => 0x60c050b005b606310b003b08606050b13001e6060b5a13001f60555423f000e60619053f00ce6065f81050b1260680193f001f605565542000e600061905222150605cd5d0008603060c0b3f006061905cc3f006cb190b3f001f606050b94001e60006192002005
  | 6, 1, 13 => 0x60542005b08606050b3f04506030619433f00611190b3f001f62c0b3f00081f60306564200086061905020045600050200080e50605cd555d0060605553f002160605565500216061905795a006
  | 7, 0, 0 => 0x1d19050b3f00087860306190b5a00706050b943f0008706d019170b3f007110619050b5a007000006190502125cf19050b3f000e7000619490b003b60003061942003b6061981050b5a0070006190b5a001f6065f19200b3f0070619170b3f120870657050b3f002e7030657190b003b75c0619053f00217
  | 7, 0, 1 => 0x6190502000e60664050b3f000870006050b3f010060d0619050b005b700060c050b5a00606050b915a00087825f19050b000e70a06170b3f0008706190b3f00081f70619370b3f001f70619050bd13f1275f050b3f00080e7061905425a005b700050b3f12080e60006190b3f004b6065f1905af3f007
  | 7, 0, 2 => 0x619050b5a0089783066419050b00706b51905423f0070306190b3f390070019050b123b0e606b51905564200706050b3f0008d473803060b3f000870657050b5a00087380306370b3f0070619170b3f00d37cf0306190b3f0070619050b5a46007000664050b1300682066419050b007d20605423f00087
  | 7, 0, 3 => 0x382065f190b0070619170b3f00507d206190542003b70006190502003c60619050b5a00d5703065f0b3f000870006170b003b0860003060b3f12086065f1917423f007000619170b005b6065f57050b3f5170619050b5a008d7000605425a00086065f19050bc30070a0619170b003b7000619054200686
  | 7, 0, 4 => 0x605423f002108706050b3f120850700060542133f0065411050b3f000875c06170b3f000870006170b5a130068206190556420070657190b3f001f70006050b3f51506d706050b5a13007060556423f00087cfcb19050b3f0070657050b133f00706170b5a3f00087380306190b003b70619050b00d6087
  | 7, 0, 5 => 0x6190542003b2170619050b5a125b706190542003b08706a805423f000873803192c0b3f0075c0619170b003b7000619053f009760d0619050b5a00786030619423f00706050b3f00a6087825fcb19050b00711061905423f00706055655423f00706198105423f007000619423f001f6000306190b123b6
  | 7, 0, 6 => 0x6641905425a0070641050b5a3f00782050b3f00080e7065705423f0008706a8190542003b70619050b5a00bf706050bd83f00087061905423f46007061905425a13007cf0619050b5a007035f192c0b3f007d70619050b5a0070619050b3f465070006056b3f0008603067e190b3f00700065f81050b006
  | 7, 0, 7 => 0x619050b61008d706050bc33f000873806190b3f001f70657190542003b7a40619170b3f0070619050b3f009670054050b3f3c08619050b3f005b0e7061905bc423f007065f050b5a00087061905423f008d7065f19170b3f1270006050b5a120860306da190b3f007000619050b00766065fd919050b007
  | 7, 0, 8 => 0x62f5f190b3f0070619050bd13f007110619050b3f12706170b613f0008703190b3f003c1f7005419050b3c3b6065f190b3f001f7061981050b3f1270006190b3f121f60382060b3f000870019053f00210e6050b5a133f000e7db0306190b3f0070006050b133f1260006050bc313006061905143f005b7
  | 7, 0, 9 => 0x657050b3f120870619050b3f46127cf061905423f0070619050b5a13127000306193f0021603060b5a133f00700061917564200606de19050b3f007000a060b3f000860619050b123b087990619170b3f0070006050bdd0008606dc170b3f00087000619050b00a16860306190b3f1270306190b3f005b7
  | 7, 0, 10 => 0x65719050b123b706d9050b3f000870006a805633f00606050b3f000850706195e170b3f00782065f190542007061905145a3f007065f05423f000870006050b005b086065f1905433f0070619050b3f128d7000605423f12086066419050b5a12706050b5a13005b7000a06190b003b619050b5a00080e7
  | 7, 0, 11 => 0x1106050b5a0008700170b3f00080e60306190b5a000876419050b3f000e7030619370b5a00700060b3f0015086060c050b5a005b7065f19055d3f0070006050b3f001e60006190542123b68206050b5a000870619050b3f00df70000061905140050000061917020050011050b3f001060006050b5a00326
  | 7, 0, 12 => 0x8206190b3f001f70006190b003b1565c06050b003b0870003190b3f0018606050b5ae1130075c0619050b005b73803190b3f000e70306b8190b3f0070306190b5a001f70a06190b3f004b7000619053f00a960619050be03f0070619050b003b50706190574423f0078306050b5a00087a40306190b5a007
  | 7, 0, 13 => 0x3803190b3f003c7030664190b3f00706050b5a4600087cf0619050b3f1275c06050b5a13007d206a819053f0070619050b5a001e78306050b133f00700061905793f0060306190b3f004b7000619055a0021606e32f190b3f0070619050b5a002e7035f190b3f000e70019170b003b0e60619050b3f00e27
  | 7, 0, 14 => 0x82065f19050b1270619053f0021087065f1905c03f007e4061905423f007061905cd5d3f007065f050b3f12087035f190b3f003c7066419050b3fa67066419050b005b7061905563f0021706050b00513b0871905423f00080e7380306190b850070619050b13005b7190556423f000e75c06190b3f00157
  | 7, 0, 15 => 0x619170b5a005b7069d19050b003b7030619423f0008703061937423f00700061905b0af00606a819053f002170a0619980b3f007820605423f000875c192c050b003b703061956423f0070664050b5a13007060c19050b005b7a81905423f000e75c0657050b003b7860a06190b3f0070006050b9400086
  | 7, 1, 0 => 0x6170b5a00086066419050b5a0070605425a133f0070657050b3f00087061905423f002e70306a819423f0075f19050b5a000e7065719053f0021700060c050b3f0060619050b003b187030619423f001f7035fcb190b3f007060542633f00087061905423f00357061905423f005b7110605423f00087
  | 7, 1, 1 => 0x6170b133f006830641050b5a00706e55f190b3f00703065f190b5a00700060555423f006060c19050b5a007000605565542006061905433f008d719050b3f12080e70619050b3f00d570619050b5a00d47380306190b5a0070605423f460008700061905433f0060006055642000860619054263003b7
  | 7, 1, 2 => 0xd0619050b3f007065f19c90b3f007061905425a000875c06190556420078206050b3f12087065f19050b5aa670006230b3f000860003067e190b006110619170b3f00700000605020008506190b3f39001f70306190b5a6f007067f5f19053f007061981170b3f007066419050b130070006200b3f00086
  | 7, 1, 3 => 0x619170b3f460070619170b5a1300700061905bc4200606a81905425a0070619050b3f5150706050b3f008808700061905bb3f0060306190b3f121f7000641050b5a0060619050b5a61007000619200b003b61106050b3f120870619170b003b0870306190b3f12087030619370b3f127000605af3f00086
  | 7, 1, 4 => 0x65f19053f00217005c0619050200606050b5a133f127066419170b5a0070619050b003b45700050b003b080e65c5f2c050b3f0070619050b3f122e706050b5ac3130070657170b3f000870619050b3f00bf700061905af003b606190542133f0075f1905423f000e70019050b005b0e606de9d050b3f007
  | 7, 1, 5 => 0x61905423f00d4738030619423f0070006050b12d608600061905c03f006000306190b85006050b5a3f00080e70006190514005b606050b3f4612087065f9d050b3f0070619170b3f008d7000617423f000860006050bc3000860a03060b3f000870619050be63f00706641905423f00719050b3f00500e7
  | 7, 1, 6 => 0x65f19490b3f00703065f19423f007000306190b005b60006191742003b6000657050b513b60006190502005160a0306190b003b783065f19050b007030659190b3f0070619056b3f0008706190b3f001f587065719170b003b70006c17f190500600190b3f00150e600065f050b1300600050b5a13000e6
  | 7, 1, 7 => 0x6190542613f0070619170b3f00ea706050b5a005b087060574423f000870003060b5a13006065f19e9170b00700030680193f0060619050b5a1208703060b5a3f000870006050b3f002a60306e8190b3f0075c19050b003b0e70306190b3f005070003060b003b086e7030619423f0078603065f190b007
  | 7, 1, 8 => 0x6170b3f1208606050b5a00081e7066419050b3f12706050b133f005b70006d9050b00086066457050b3f51706050b5a3f001e75c0306190b003b70619050b133f1275f19050b3f120e700061905145a0060619050b5aec007cf0619170b3f007000311190b3f00600032c0b3f000860306190beb3f007
  | 7, 1, 9 => 0x65f1905425a0070006050b3f0032606050b3f1225087a40a06190b3f00706050b5a1300327ed0619050b5a007061905423f006270a06190b3f000870a0619370b3f0070619050b3f12d47380306190b3f127002c050b3f002e682065f19170b0070003192c0b003b6000619050b00c66065f170b3f00087
  | 7, 1, 10 => 0x8306050b3f00087a40306190b3f00700062f0b3f000860306190b3f00c5706190556423f12700060b3f00081f6060c050b3f005b70619050b5a00507ee061905423f00706050b003b08107ee061905564200703065f190b3f127000619170b123b60a06190b3f001f7001d050b3f00086820619053f00217
  | 7, 1, 11 => 0x6ef1905af3f0070006190556002160306190b3f00b170619050b5a0032706a81905633f0070006190b003b1f60619050b613f1270006310b3f00086990a06190b3f0070019055642000e60619050b005b0870619050bc3007678603060b3f00087061905423f120870619050b12253b75c06050b5a00087
  | 7, 1, 12 => 0x6050b3f0008f070006050b00d60865c06190b3f001f7990306190b3f007067c170b3f0008706190b3f00150870619050b3f001e706050b5a130008700061905cd5d00606a81905423f12706190b5a3f001f706e9170b3f0008700062f190b003b6110619050b003b706050b00123b087062c050b003b087
  | 7, 1, 13 => 0x8603192c0b3f0077d0619050b003b70657050b003b0870619050b46003b7067c19170b003b7060c050b5a3f007065719050b005b7820619050b008d700192c0b3f001f60003061956420060000190502000e5110657050b3f00719050b3f000e9670664050b5a0008719170b3f00080e77d06050b3f00087
  | 7, 1, 14 => 0x605425a130060000030619020050619170b3f005b70605425a3f00087061905423f006871106170b3f000870657050b5a13007061905564200687061905423f00507545f19050b3f3c700060542003b0860006055d3f000868206170b3f000870664050b133f0070006190542005b6065f19050b5a127
  | 7, 1, 15 => 0x6e95e170b3f0070006190b3f39006003806370b3f0060619050b915a007000619173f0021606170b5a133f0070619170b3f002e700030b3f00080e6380a06190b3f007cf5c2c050b3f0070006190b3f0036606050b5a610008706de19050bdd0070619050b9400087000619055d003b65c0605423f00087
  | 7, 2, 0 => 0x82065f050b00087060c19050b3f00700030b3f003c086000619053f006760003190b003b0e6820641050b3f0070605423f00087375406050b003b08706050b003b084570a065f190b3f0078606190b3f001f7cf06050b3f000875c06190542003b706170b3f4600087065f19050bdd0075c06a805423f007
  | 7, 2, 1 => 0x619050b3f125070619050b00253b7541119050b3f0070657050b3f515070619055642000870006050b123b0860619170b5a000870003190b003c3b6065f19050b005b719050be03f000e719050b5a005b0e7065f1905423f127000619050b125b60306190b6f3f007830641050b3f0070619050b3f12b97
  | 7, 2, 2 => 0x5f19170b3f000e700050b5a00080e60a0619e90b3f00706a81905564200706190555423f007065f190b3f00157061905565542007065f050b5a130075c06050b3f12087000641050b3f0060006050b5a13126061905145a005b706050b5a3f120870619050b3f00767600619050b3f0070619050b3fac007
  | 7, 2, 3 => 0x6192c050200600065e170b3f0065c0619050b123b7065f19058c3f0070619230b3f000870003110b3f00086000619050200086066419170b3f0070306190b5a005b7380306190b3f4d70a067c190b3f0070619170b3f004b706050b003b080e7060542613f000870306190b3f00f170619170b133f007
  | 7, 2, 4 => 0x19050b003b0e187061917423f0008700190b3f003c1f619050b003b080e706191756423f00700067f053f000868603190b3f000e70003060b5a000860006190500210f606050bdd3f00087061941050b5a00706050b003c3b08700050b133f000e60619170b3f00d47065719055642007000619050200126
  | 7, 2, 5 => 0x659190b3f001f7061998170b3f0070006050b5a001e600067f1905003b606050b3f005b0877c19170b3f000e70619170b613f0078603190b3f003c703060b3f0008c5719050b5a13000e70619053f00213570003060b133f00619e9170b3f000e70619050b12d60875c06050b3f00507000657190502006
  | 7, 2, 6 => 0x830619050b005b7030619370b003b700061905143f00606050b613f1208706050b5a3f0032706f219050b3f00719050b3f008d0e70005423f00080e6065719050b513b70619dc170b3f00706a81917423f0076419050b5a000e70006050b13005b6820619050b005b757050b3f00080e703060b3f00081f7
  | 7, 2, 7 => 0x8306050b5a1300700060c050b005b60619050b3f00b9700190542003b0e60306190b5a130077b0619050b3f0078206190b3f001575719050b003b0e70306190b003b1f706050b3f00081e78206050b5a130070006053f00210861106050b003b087065f19050b00d470006050b3f464560306190b003b087
  | 7, 2, 8 => 0x6490b3f000860306190b3f008d700069d050b003b6000306423f00086005406190502006000619050b005b600061905003b216ed0619050b3f007065f1905564200706190beb3f001f70619050b003b2e7065f19170b5a007030664190b5a007000619055642126005c2c050b003b60306570b3f00087
  | 7, 2, 9 => 0x3192c0b3f001f70619050b005b8970619050b3f005070619055a3f0021706050b46003b087
  | 8, 0, 0 => 0x65f19050b3f127005c192c050b3f007000619050b00513b7005c0657050b3f0075c0619050b5a3f00854065f19050b3f0080006050b3f0051087820619050b3f00088005c0619050b003b700830619050b5a007000019170b3f000e6000006190b3f00156005c06050b3f00087000006050b5a1300600820619050b5a0070006050b5a3f00087
  | 8, 0, 1 => 0x65fcb19050b3f00800000619200b3f006000619170b3f000870000061905564200600000619170b5a0067d065719050b3f008065f19050b3f003c80006190542633f0070006050b613f00087065f19050b3f000e80082061905423f007000619050b3f0018782065719050b3f008066419050b5a3f00800069d19050b3f0070619050b5a133f008
  | 8, 0, 2 => 0x306190b003b6065f19050b3f008d8005c19050b3f000e7000003060b3f0008600000619050b12d660019050b5a3f000e70000061917423f00600000657050b3f51600000619050bc3006000a0306190b3f007000019050b003b0e600065719170b3f0070000050b3f00080e60000061905af3f00600820619050b3f12700000006190502005
  | 8, 0, 3 => 0x62c050b3f0008700061981050b3f007000006190b3f001f6000006050b133f006000619050b3f122570006050b3f0008107cf065f19050b3f00800065f19170b3f007000006050b5a0008600000619170b3f126000006d919050b00683820619050b3f008000003192c0b3f006000619050b5a005b7005c0306190b3f007000306190b5a3f007
  | 8, 0, 4 => 0x7d0619050b3f007000657050b3f00087000619050b3f4600700067c19170b3f007000619050b5a13007000619e9170b3f0070619050b5a3f00088000619050b00123b70006192c050b003b7000619050b003b08700860306190b3f007005c0619050b5a00700830619050b3f0070000062f190b3f00600110619050b3f0070006050b3f0012087
  | 8, 0, 5 => 0xcf0619050b3f007000003190b3f000e6005406050b3f000870006050b3f0008457005c061905423f00700061905425a3f0075c065719050b3f008065719050b5a3f008000006190542003b600000619055d3f006cf820619050b3f00800820619170b3f00700065719050b003b7000619050b3f008d700000605423f0008600066419050b5a007
  | 8, 0, 6 => 0x65f19050b3f005180006050b3f003c087000619050b003b0e7000019050b5a000e65c065f19050b3f008005c0619050b3f127000619050b5a3f1270006050b3f00080e700000619050b123b60082065f19050b007000619050b3f0025700065f050b3f00087000006050b3f12086000003190b3f003c600540619050b003b706645719050b3f008
  | 8, 0, 7 => 0x1905423f000e6005719050b3f000e7000306190b3f001f7000619050b3f005b7001106050b3f00087000306190b3f0008700030619370b3f00700065719050b3f517008206050b3f000870000067f19053f00600000306190b5a0060019050b3f000e187000619050bdd3f007000619050b003c3b706645f19050b3f0080019050b3f00080e7
  | 8, 0, 8 => 0x19050b3f120e67d5c0619050b3f008000619050b5a00087065719050b3f0050800000619490b3f0060000030619423f00600030657190b3f007830619050b5a3f0080006050b3f46000875c820619050b3f0080000069d050b3f00600000619053f002160006050b5a133f007000619050b3f002e7065f19050b3f00a6800005c2c050b3f006
  | 8, 0, 9 => 0x619170b5a3f007065719050b3f000880003065f190b3f00700000619170b003b600000306190b3f1260000061905425a006000619050b3f00d4700380306190b3f00700065719050b5a00700d2061905423f007000006170b3f0008600066419050b3f0070619050b3f0012088000a0619170b3f007000619050b133f007005f19050b3f000e7
  | 8, 0, 10 => 0x619050b3f12087000619050bc33f00700005419050b3f3c600065f19050b5a00700000619050b5a126540619050b3f000880619050b3f0008458008219050b3f000e70006571905423f0070006a81905423f007000619050b613f00700061905423f0021700061905423f00087cf5c0619050b3f008005c0619170b3f0070006190556423f007
  | 8, 0, 11 => 0x6d919050b3f007000619050b3f00507000006050b003b08600065f1905423f00700000619050b005b60000061905423f126065f5719050b3f00800065719050b3f1270619050b5a3f005b800000a06190b3f00600000619050bdd006065f19050b3f00128065f192c050b3f00800038206190b3f007065f19050b3f00088
  | 9, 0, 0 => 0x619050b5a3f007000619050b003b60006050b3f00086000619170b3f006820619050b3f0070619050b3f003c70619050b3f000e7065f19050b3f007000619050b3f126540619050b3f00700061905423f006065719050b3f0070619050b3f0012706192c050b3f0070619050b3f00087000619050b5a006
  | 9, 0, 1 => 0x306190b3f0060019050b3f000e60619050b3f005175c0619050b3f007
  | 10, 0, 0 => 0x619050b3f006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 60
  | 8 => 68
  | 9 => 60
  | 10 => 52
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000f88a1fffffffffff88a000000f0fc0f0001ff800ff38ef88a00d36bffffff88a1ff800ddc71dff7fe2fe7ffffff88a1fffffffc71f88a1f2c94
  | 0, 1 => 0x38e000000d008000000775ffffffffffff8fbe00063ff000ffffe00063ccc30cff41e07e0ffffff88a1ffc94ffffff88a1ffc9c00fff00001fffff
  | 0, 2 => 0xffff1f88a1ffc94ccc30cff41e07e30000e0775e0036bccc30cff5fe07e3ff000ff8e0000000038e0775e0d36bffffff88a1fffff00fff0000000000
  | 0, 3 => 0x775e007ff00fff00001fff9cffffff88a1f2c94000000775e00363ffc30fffffe07e3cc000cff5e00000ff000ffffe00000000000775e00000
  | 0, 4 => 0xffffff88a1ffc9c2238e200800d008000000775e00000ddc71dff7fe2fe0f0ff1f0001ffc94ffffff88a1ffc9c0038e0001e0d00bfffc0f88a1ff800
  | 0, 5 => 0xfffc0f88a1ff8000000000001fffffddc30dff7fe07e3ff000f88a0000000038e000001d0180038e00001fffffccc30cff5fe2fe7ccc71cff5fe2fe7
  | 0, 6 => 0xff000f88a0000000003f0775e007ff000000001e00000ffc30f88a1e0480ffc30f88a00000000fff0071fffffff0ffff0001ff800ff000f88a000000
  | 0, 7 => 0xaabaeaf0c19d7180038e000001d01800fff0071ffff9cffc71f88a0000005545150f3e628e7ff451ff8e0628e7ffc71ffffff2fffffffffffffff800
  | 0, 8 => 0xff000ffffe00363ffffff88a1fffff00c7100001f2c94ccc71cff5fe2fe7ccc71cff41e2fe7ffc71fffe1f2ff4ff000ff8e000000ff000ff8e000063
  | 0, 9 => 0xccc30cff5fe07e0ddc71dff7fe2800ffc71f88a1f2800ff000f88a0007ff000000775e0036bccc30c8801e0000ffff1f88a1ff8000038e000001d018
  | 0, 10 => 0xffc71ffffff2c94ffffffffe1ffffcff000fffe000000ffffff88a1f2c94ccc71cff5fe2fe7ff38efffe00d00bff000f88a0000000038e000000d36b
  | 0, 11 => 0xffbaefffff9d718ff000ff8e000000ffc30fffe1e07e0fffffffffe00000000000071e00063fffffff8e1fff9cff000ffffe007ff000000775e00000
  | 0, 12 => 0x38e0001e1f81fff000ffffe00063ffc71f8fbff2c94fffffffffffff9cff000fffe0000000038e000000d00baafffaf0c1fffffffffff88a0628e7
  | 0, 13 => 0xffffff88a1ff800ccc30cff41e07ffffc71f88bff2c94eefffeffc1ffffcccc71cff41f2ff4fffffff8e1ffc94ff000ffffe00003000000001e00003
  | 0, 14 => 0xffc30fffe1e07e0004510071e628e7ffc71ffffe007ffffffffffe1fffff00c7100001f2ff4ffbaeff8e19d718ffc71fffe1f2ff4fffffff8e1ff800
  | 0, 15 => 0xffc30fffe1e07e0ffbaeff8e19d718fffffffffff2c94ffff1fffffffc94ffffff88a00d36bffc71fffe1f2ff7ccc30cff5fe2fe75500050f3e00063
  | 1, 0 => 0xeefffeffc1ffffffffffff8e1fff18aabaeaf0c19d000ccc30cff5fe07e3fffffff8e1fff9cfffffff8e19d718ff000ff8e000000ffc30fffe1e07e0
  | 1, 1 => 0xff000ff8e000000aafffaf0c1ffffc0045100000628e7ffc30fffe1f07f03338e300be0d00bff000ffffe007ff000000071e00000aac71a8081f2c94
  | 1, 2 => 0x3cf0001e1f81f000000775f9d718004510071e628e7aafffaf0c1fff9c000000775e003600038e0775e0d000fffffff8e1fffff003cf0001e1f81f
  | 1, 3 => 0xffc71f88a1f2fffccc30cff5fe07e3ffc71ffffe00000eec71effc1f2ff4ffc71fffe1f2fe000fff00001fff9cffffffffffffc94ff000f88a000000
  | 1, 4 => 0xfff0071ffffffff820f88a1904100f0000fffe007fffffffff8e1fff9c004510001e628e700fff00001ffffc004510071e628e7ccc30cff5fe07e7
  | 1, 5 => 0xffc71fffe1e07e000fff0071ffffffaabaeaf0c19d410ffc71f88a1f2cf700fff0001ffffffaabaeaf0c19d7ff003cf0001e1f81fffc71ffffff2ff4
  | 1, 6 => 0x410001e02807ff000ffffe00063ffffffffffffffcfffffff8e1fff1800fff00001fff9cfffffffffe000000000000000007ffffffffffe1fd7f8
  | 1, 7 => 0x63ffffff88a1ffc9fff000fffe000000ffbaefffe19d718ffc71ff8e190710fffbefffe1fd7f80038e0775e0d308ffbaef88a19d000
  | 1, 8 => 0xffffffffffe07e3000000071e628e700fff00001ff800fffffff8e1fff9cffbaeff8e19d718faff1f8081ffc94fffbefffe1fd7f8ff820fffe190710
  | 1, 9 => 0xffffffffff9d7180038e0001e0d008fffbefffe1fd7f8ccc30cff41e2fe7ffbaef88a000000aac71af0c1f2ff4fffe0f88a1ffc105545150f3e62800
  | 1, 10 => 0xfffffff8e0000000038e070400d308000000071e00063000000071e628e7000000071e00063ffffffffe1f2ff4aabaeaf7df9d718fffffffffffff9c
  | 1, 11 => 0x628e7ffffffffff9d718fffffff8e19d718ffffff88a1ffffffffffffffffff18ffc71f88a1f2c94ffbaeff8e19d718aafffaf0c19d718
  | 1, 12 => 0xffffffffe1ffff4aabaeaf0c19d77bfffeef88a1ff800fffffffffff2ff4fffeeff8e1fff1800000000000d36bffc71ff8e1f2c94aabaeaf7df9d718
  | 1, 13 => 0xffc71fffffe07e0ffffffffe1ffffcfffffffffffff9cfffffff8e000000aabaeaf7df9d7ff0000e000000036bfffffff8e1fff9cffc71f88a1f2800
  | 1, 14 => 0xffc71ff8e1f2c94000000071e000e700fff000019d718
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff20804410a5921fffff0441000242f0fc0f2209ff92100df7f99a3f7ff7ffffff6619ffb63dddf7dff3be7fe700df700000a5b6300000f99a352494
  | 0, 1 => 0x22208000440800800000fbbefffdbdfffff0461821a63ff6dbfffff7bcffccd34cff01e47e0ffffffffbbffff700000f99e75a49c00df700000a5b63
  | 0, 2 => 0xf0fc0fbbabffdb5ccdf7cff01e5fe30f03f044540024adddf7cff19e5fe3aa208ff9e75a49cfffff0665cadb6bfffff04410a5b6300df70000000242
  | 0, 3 => 0x99e60049c009240000084300fffff0441000242dddf706618a5b63fffffffffffffffdd000cff1940480ff208fffff5a49c00000fbbef5a49c
  | 0, 4 => 0xf2fc8fbbefffdbd22208200c418018ff2080665c08008dddf7dff3be7fe7f0fc0f2209ff92122208f99e75a49c332cb0005c0980bf0fc0fbbabffdb5
  | 0, 5 => 0xfffc8f6619ff9210000000000a5921dddf7dff3be7fe7ff208044100000022208200c41801800df700000a5b63dddf7dff3be7fe7dddf7cff19e5fe3
  | 0, 6 => 0xff208f66195a00000037099e6006de332080005c0800800000f99a352494fffff044100024255df700618a5b63f0ff7f2209ffb6322208f99e75a49c
  | 0, 7 => 0xaab2caf0c59c718222080004408008559240061884300000000000000000554d350f3a638e7ff6dbaf4d539c7b00000f99e75249cfffffffffffffff
  | 0, 8 => 0xfffffffffffffff00df7f99a3f7ff7000000000000000ccdf7dff2be7fe7ccdf7cff01e5fe3ccd34fffa3f67f4ff208ffdf75a49caa6dbff9e77bcff
  | 0, 9 => 0xddd34cff19e47e0dddf7dff3be7fe700000f99a352494ff208f66195a000000000004400008dddf7c6619e5b63f0fc0f2209ff92100000200c418018
  | 0, 10 => 0xff208fffff5a49ceef3cfffe7fe7fcee208fffe75a49cffffffddb3526d6ccdf7cff23e5fe7cc0c3fffa353c9700000f99a35249400df700000a5b63
  | 0, 11 => 0xffb2cfffffde79cfa208ffbef5a49cccd34fffa3f67f4ffffffffff5a6de554d30061821863aab2cff9e7de79cff208fffff5a49c00000099e60049c
  | 0, 12 => 0x332cb300fe1b81fff208fffff7bcbd55000f9fbb52494ffb2cfffffde79ccc000fffa352494000c30000001803aafffaf0c5bdf7bfffff0441021a63
  | 0, 13 => 0xaab2cf6001de300ccd34cff01e47e033208f99ff5a49ceef3ceffc5fc7f8ccd34cff01e47e0aab2cff9e7de79cff2cbfffff5bc9f110c30001801803
  | 0, 14 => 0xfff3cfffbbfe7f4554d3006182186300000099e60049cccdf7fffa3f7ff700d3400000a4360ffb2cfffffde79cfff3cfffbbfe7f4aab2cff9e7de79c
  | 0, 15 => 0xfff3ccff11e47e0ffb2cff6ddde718ffffffffff5a6defffc8fffffffdbdfffff04410a5b63ccdf7fffa3f7ff7ccd34dff2be7fe5554d350f3a638e7
  | 1, 0 => 0xeefffeffc5fdffbfffffff6ddfff7baab2caf0c59c718cdd37cff11e47e2fffffffdf7de7defffffaf4d59c75aff208af4d518418fff3cfff19fe7e0
  | 1, 1 => 0xff208fffff5a49caaf3caf0c5bc778004d30000021863ccd34fffa3f67f4332cb300fe1b81fff2080ddf60049c55000006180000000000a908110410
  | 1, 2 => 0xc3300ee1b81f00000fbbefde59c004d300922218e7aab2caf0c59c718fff3c0665cac368fffff0665cadb6baafffff9e7fffff000c3000e60181f
  | 1, 3 => 0xf99a352494ccd34cff09e5fe1ff208fffff5a49cccd34eff81f47f0fff3cfff19fe7e000df70000084342fffffffffffffffff208fffbb5a494
  | 1, 4 => 0x5df700410a5b6300000f99a3524940f0080ddf60049cfffffffffffffff114d3000182186300d3400000a4360004d350b2a638e7ccd34cff23e47e4
  | 1, 5 => 0xccd34cff01e47e000df700208a5b63aab2caf0c59c718004d3f99a373cf711df700018a5b63aab2caf0c59c718332cb0005c0980bfff3cffffffe7fc
  | 1, 6 => 0x110c30001801803ff21bfffff5a4defff3cffffffe7fcffb2cff6ddde71800de400000a5b21fffff0ddf6006de000000000000000eef3ceffc5fc7f8
  | 1, 7 => 0x4d30000021863000c3f99a353c97ff208ffff75a49ceeb2cfffe7de79cccd34af48194750fff3cfffddfe7f8ffb2c0665c8c308ffb2cf6619de300
  | 1, 8 => 0xfffffcff19e5fe3554d350f3a638e700df700000a5b63ffb2cfffffde79caab2cff9e7de79cf0fc0fb289ffd31fff3ceffd5fc7f8cc924fffa3d6794
  | 1, 9 => 0xffffffffffde7de332080005c08008eef3cfffe7fe7fcccd34cff01e5fe1ffb2c044100020088d34af081b4770f0fc0fbbabffdb5554d350f3a638e7
  | 1, 10 => 0xfffffffdf75a6deaab2c060448c3080000000208218210000050b2a638a5050130041000042ffffffffb3f67f6ffb2caf6dd9c718fffecffffffffbd
  | 1, 11 => 0x21821ffb2cfffffde79caab2caf0c59c718f0ff7fbbabffff7fffffffffffffffff208fffbb5a494ffb2caf4d59c718aafffaf0c59c75a
  | 1, 12 => 0xffffffffbbffff7aafffaf0c5bdf7bfffecf6619ffb21fffffffffffe7fefffecff6ddfff390000000000a5921aa208ff9e75a49caab2cffbefde79c
  | 1, 13 => 0xfff3cffffffe7fcfffffffff7fe7feffffffffffde7deaab2cff9e75a69caab2caf9e79c79c000370000000242fafecffbeffffbdff208f66195a000
  | 1, 14 => 0xff208ffdf75a49c00000009220008400df70000084342
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 243 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 243 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 243 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 243 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 332
  | 6 => 2121
  | 7 => 3806
  | 8 => 879
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x2dce69d52d814cb12c00c4a32bb0747c2ba0bb462b8743552b1974a82ac5116b2a08ea922891c99327b6516e2778d7912776589124a634d123d50ec922fe3995229d8446227ecdf9223f526d21fe9627202cc85b1ee7238a1e731a801d9fa6d51d3ef1861c0e3e081bc771ce1b5ffd8c1b375e071b18cf9b1a7d57441939741118d51bae183948fd18372ee216911cdc16267fcf158b5ac512a5b70210920a3a0ff8e14d0e64a9690ce997f80b55b82b0af502dc0aef1a4a0a9bb168094bd4d8061d132f06107737051e0e3304fabd1e04ed42b902f2026502da428502976ce6023ea6da0237778501dbc5bd01d3109b01658d7900a4ea28006ee6b1002ba6a6
  | 5, 1 => 0x6403262862ad3803625b48be621212f95f7a63d45ec70d045e1e2fff5b039c115aa9b36f594f4e7d5855003257c94e6e564fb02553d01a2152d765c25279a2e25276b073521afeab5218ed9350bb553a4fe14d224f7a03e74e400b954e1047c24c6ec7534b2958b84b21f6354ac140e64a7a5b344a5d5a1649d4405c49aa478448735a5648675b0048248561477ea60f474c8e96472e002a456c0647435f2f1142d2660c419fcebf4196b2d4410daab43e14599a3d8fd03e3d7886e93aa6b0323a384ea339a48a2c3996e55c37d8924d376ae8ba36b2e5163686496e365413693499fe38343c134633babcbf32dfdf7132dec13330b3d2743060f903304e2e26
  | 5, 2 => 0x93c8c221937bc52991df07ad9108e44190cd294a90c765ea90af0eb0909a2470904e5961902fa3148e65931e8e5392888e4264508deb88918db30c3a8c8a4d2b8a95db638a8c12f68a774cf78a34775888c9a4b6880f9df38807cc1d8760870b872aeada85e803fd854f52c0840723e3834f5cbf8349c31a82a0b6e180f9d6917e15b6507d5db2ac7d2cf52e7c66806c7c3ffd917ab435877a9d324d7a538038796c1210794f2df57868f58077dddb7477072c57764dd9bd761ba51575b8abc273802e9972c46a9472ab923971db7460716fdf0171390fd66eb8fd2a6d97354c6beea6cf6b9f367a6aa1bb8a6a69e1f868267e2166b2ee8b65c64b87655bd3e2
  | 5, 3 => 0xc5c425e3c2eacb27c28d0847c10d7b5ac0a06d0fc03fb7c0bf90f5b8be88a90abe4fef88bdc4f73dbcbd98ddbbced7a6bb355b9ab9f9a862b9bbd772b662bb12b6093370b56c4276b4ded545b4b8d96cb3cc63beb34410e2b309a5c0b2bd16adaf4787efae21d161aba30bafab42d4ffab24d674aaf5a122a9755d20a8943920a857854da7f91416a77e4e1fa71704e4a613181fa60bf24ca4698938a3d53e8ca39df475a2641c2fa23ad3bfa1dfc60fa1b4a08da090b48ca073bdc3a0722620a023be4d9f8a8f7a9ead6ac89e4284899c14d5fa9bc5c1279b612f239b2cda0d9b0079d49ae1c3879a7ae7b7983327a896dd8708968c1ab89503c02a9486a26a
  | 5, 4 => 0xf5a1c855f59b5cd7f4eb9710f47b3e97f3dd2d63f362c224f334baf8f27adc15ee83ca36ee291bb5ee05098aed0fef29ecf8de54ecda9b20eb6ad307eb52cc4eeac79aecea3e69eee8d0210de5fa2adae50c75c5e509f134e468f5c7e34b8efbe304b118e2a0a683e0dbeb2be0ce09fbe085d860e07b418ce06edc02dfb76efddf15e419ddfb673bdd88549edc92ed97db480a67d884d878d85290a5d84ed6e1d7b3b1d7d7430bc1d681258dd6273cebd4d2d343d4ab8b88d463c3a6d3d289aed3ab3a79d2bf00a7d25e4b58d0fa454fd0bdc4c7d0999000d08212ebcfb6b09bcf424c79cd1da3c8cbcf051ac98e66e3c8b786e2c838ce49c79a2ca8c781159c
  | 5, 5 => 0xffe8d107fbe2449dfb7a8c1bfa3b2246fa210620fa1b7f8cfa00b7f6f9ebae8cf935eaa9f896be3bf7e54c73f6874eca
  | 6, 0 => 0x6f7c99106eb408906ad7c170694e74a068c91e30678a51006769d45067685e906386227062ecf0305e5213805b9ff2d05b3731805aa30f205a01b61056d0519053fb7e9053703c104fb17e204e917c104e466b6045d931504280699042597eb038d276f038781a403633f1b0332ac5b0328e089031fab5e030a040f0309691102fe60af02f6c97c02e22d0d02d1f1be02976239026fbc42025594450229bfbb0225d63b020b845001f1b64401eec8d501d350ea01bbfc2e01a466690195175f0188392a018269930168ed12015f87b601580cbb01525a5b01341cd2011a125001034b7500d7b3f600ae9cf1009f4309008b0db10077675400598859003ca43e
  | 6, 1 => 0xd275f760d0a60820d0155ae0cf25d810cf12a3e0cd7f6ae0ccd63210cbe85750cb46fd70c91c6500c7961ef0c3d6a5f0c2b8b2d0c22d3a80c1e936e0c11a8290c0b05f50c06e4cc0bcbe2dd0bc500b50bb7f2590baeaf010bad6aff0b9c4c600b6074950b23a6f20aff41900aef74310adde3310a40b3cd0a3ee6050a2b7f450a295acf0a15a3350a1538140a1247a509d61b6709bbefb9099f868209773ec10976d50e09630c4a09438329093f6eca091b98550901745f08d7f62e08d6431508bc84e90891cdfd08707bd20866a87b084214a308418f770828cafb0822e6db07f5c40707e689bb07cbaed3076383fb0759c822073f44a907074eb406f965d0
  | 6, 2 => 0x1385f3fe1377c374134bc43c132d35d013229c4512f08f4312d5074e12d4703812af6c8512a4d573126ef50312575c22122f03d9122ef5cf12272360121927c91215a46e1204e72a11bff3ac11ab864311a98a9f1193decf11827c2311816668116ce4c11164c340113c04951109e6c510e7a1df10bf583d10bd66161074006610523bd4103464180fd5fb550fcb3d940fb71aff0fb606520fa96e0a0fa4d98d0f8a46e10f7bdc100f6f1f400f0546990efd143c0ef542660ee8d64b0edaa5b00eda270c0e9fc0db0e983e040e60071f0e4dfd540e3250260e2cbd680e1eba1a0e06823c0db59e350db081220da567690da39ff50d9193010d875dbb0d6ac165
  | 6, 3 => 0x19b9c86819af3194199ca17b1990ecae197e450c196903a21968b7611960932d194ce4971937311f191923c918cb3b7418b8434a186f8d56185fd6cc185ae1601845cab817fa9aed17f65a8a17ba9f9317b4dc3317a242ef178dcb7517633e1f172da802172b826217273df916d731fb168a94bb1677212816597d23164e6fb4163f420c15ec555c15c70f1215a74fd015a43a6015891687157aefe91543126f154108d115410596151f779e150800ca14f9e3ed14f1c29114dd9fb814c8b9e814c7c3a814be285614bb53e514972e79147ce683147427dd14533c131428f5811424329a142179fd14100e591405f57d13d5939913cacf1113c88549139fd3d5
  | 6, 4 => 0x23db362123d157e923cba57a239b43a12360f7f922fbe73922f32c9722e6910322abeec3225fa95e2247980f22162e21220e8aa621ffb64a21fe11cc21a3ed81218ef63721773a4a210b9d962050e3be2038e6592024b7601fd1359e1f826fa01f694d181f6773b41f1b7df11f0c5bce1ed6945c1ebab1a21e9895701e9073401e8c28661e7a26c41e6309661e3814711e11ab4a1e0b37ca1ded8f631dccc0fc1daf58971da61c611d7078961d6739761d37fa2c1d2ae6c21cfbe70d1cc638dd1cb3b0ce1ca18abc1c7d73901bb9f6c01baae8c01b9191251b8978921b63bd291b0775761add2a551a9f341f1a693b721a3c67541a0bd28a1a0712471a03fc91
  | 6, 5 => 0x2d25d11b2cfaa9642cf97cf32cedfe832ccfdbfc2c560df42c00c4a32bed43eb2bceb57f2bb3ab7f2b81c94d2b4fd7bb2b36ff312b078a7b2af875a62af85c862aebb4332adc19422ab3b9702a8fd5c92a34901329ff385d29bcb7a129b56a2129a77215299295e72974813d29541abe292bcc82291e2b4d2916daf828f8f7d928d476012885f2f5285c42a9283994f928184ee027b897ad2785f4342777d0f3275f9c692711349626d20e7c26af6ecb2687833a267805c3264b629b263943ed2629d1d6260ad54625f6d21c25ee158d25ba77b4259ae111256957f7253e0ff1251b632e251915d12512704c24d836c72495973e2489dc1d2486bc56247708d2
  | 6, 6 => 0x3394c3063380653133641e9c333dccfe3337b1033322ce8033184c1232b9819e32acc719329bd44b329494c3329081f83277512f32124cbd3211a61531d8c5ac31d24ab031cae271319e4bcd31842eef3172c346313dccbd31310050310cb0bc30f1c3a630dbd1c330d4f77430c2e3c530ad829e30a8f28f307c61dc3076df5d3062d36930607feb305c5ec1304b9b6e300cf6bc2ff5b7e72ff435a12fcdec2f2fcb36442faf24172f8ae89b2f7ad77c2f6155352f5d46d62f3c64222f2c82c92f0c39412ee623c42ed5b85d2e9c61b02e6961a82e6731172e5bcc702e401e0d2e0930d72e00a7792dfa56b02dad630b2da5b9e32d85ed332d4ed0932d28a339
  | 6, 7 => 0x3d2bbd6a3d02c7083cb2f49b3c97b1a23c846b233c40b0603bedb58f3bd158ab3bcc4b8e3bc861fc3b8ad5223b797b973b5af9203b3d39543aa7d85a3a953abc3a31872b3a2cf7ef3a2c90503a0a61cf39d7878039d5cf4439c5dc0939bfb9bf39aa8cf639a52308399a2336393630d938e77e5738bc5983389bb2673832fd7d38231223381d0553381c225e3800f10637f2c0653781fc6f376ae8ba3754e25a36f6872936db595136c1f95f36b2e5163683c3bf3645bc773635e6bf3627801c35f40e5d35dd39db35ab1a5b3585ca683569cfd3354a38db34bd92e3349ccb62349b01f8347e3cf6345c04fc3411c9193408359e33ee090a33cdd41733a13f11
  | 6, 8 => 0x44c0523b44b26d8644836a174475d689444d540a4447295a440c5eb643cb1e5c43aebfc6438645da42f5703542e97f4e42d6595e42ad9c6542a37de9427cf1774271c04b42482130424195f5423c51f5422ec186420b1f0b4209d1564203498141d36d7f41af7c5d41a4e243419c09a04164d05d4126f4bc411b55eb4117666c40fccfb540c817ee40a6dfff408f5a4e4064dfc4402e5d98401bf0463fb1059a3f6fb3563f683aa73f55de1a3f4eebd53f2e17863f082ffe3efe3b2b3ee7bc483ea0297d3e9496bd3e87784b3e7ff48a3e535f843e43cda03e08f3493ddb706c3dceb4fb3da3b4db3d9068a03d8f40cf3d7b1e3a3d6d54673d6089e83d4337b8
  | 6, 9 => 0x4c4b476f4c4aadee4c30ce174c2f60cd4b925b994b80dfba4b343a174b2b8a4c4b294c914ae60acf4ae1b79d4ae1916e4ad9d7074aca3f6d4aba41c54aad36224a8322de4a23da1c4a1954ce4a1623954a07fe8d49f837f949eaab9049c5fa42498cfaa3497375f2496d24814969ba1949576ae449473550491b30ee48f565d648da818d48d22b9248c7cdd6489c83da4880d56e4877ab774861f5184838175f48185cbb4802da5147c3650f47b8b02e47aeba9a47a7ee55475e5702475962ae46bd5f2346b0c40f467e6c014668f82b466496c5464adb82463bb56c4617f7e2460355af45d2398f45bf08b645b8eb23454bf10a44e12cf744cf727f44cb2ccb
  | 6, 10 => 0x5414d92153d01a2153bb934d53a2054a539d2b1753653dca535bc67c535bbb8b53569780533d999d53017a8d52dd190c529437dd52774a2052650f29521fea365219dddf5216491c520d8f335204e2cf5200b6dd51fbdb88519ec0a451967772517b86c9516f7f965116b738507bdd2c503766334fea3c604fe14d224fdfc6254fc50ce44fa4fd2b4f9508584f94b3b84f942bb74f78290d4f7272ae4f04573c4eff747d4ef949cd4ed9942f4ed09ba44ec461ce4e681b594e24e1914e1af7ec4df7eb2c4df656554ddbd4d44d5a93834d0adf614ce66c794cdcef874cdbbe474cd2f8df4cb19c2c4ca7b44a4c93f2644c8acde64c6fcc074c6b89114c57da4b
  | 6, 11 => 0x5c5ad8295c0700345bdb882f5bd592685bbe667f5bb55b165bac693e5ba164735b67f4315b5b0ef55b133ffa5afa607b5aabe3c25a95cabd5a7f854a5a77b19e5a5961175a54dc235a4ec79a5a464c2a59e1860159b60dfc5978f0b75949f4a858fbbdd758f4169a58ea2cf258afb4c058ada22e589ad2b1586b36d558696f1a58639616584f3403582d49b95797b04b578f0ffa576046895759d4bd575726155745076757389ebe571da98456bfbe5d56b34ad956a4b3c25689aa195642c22456398c6455df544f55a2beb95593a3e155732aa9556313d055239fa454fb8b7e54db23a354ab31ab546ecab4546cbb7354673f8754552b865452eb2054341b7a
  | 6, 12 => 0x63df0cc363c52cec63b460c9634556e96343e7b96330a5c06307a40662f30c1c62969510625f13ad622cd8246218743661fa048e61e8518761e062f961d369a6613156b7611f8b6660bef3a36059ff2a60548533603c9c73602bef1860153443600a76825fdcb2f35fc97fcf5fa373865f8d79495f7ce8955f724ec15f54ce0b5f3c4d2a5f050b935ea128205e69df115e408aac5e3efc4d5e26d6a45e177c725e05e3d45dfe41b45de7f38a5dda24d95dc9e8b75dab79df5d9a7db95d97b4845d6698645d65ff9f5d574ccb5d3edab75d2a70f65ced1c4c5ce2c48a5cd76c4b5ccb735a5ccac8135cb89add5cadfbfb5c9293ba5c7cf9a75c7316b65c63d154
  | 6, 13 => 0x6b8347206b566c106b3b5c116b3189ec6b26ccef6aecf8796adbdc966aa8493c6a4986f06a3c8bb969d0c72d6992781669904ec969821e2e694ab15c694a34c26937625a68ee6db9685d16b36839c3cd6825b1956817e308680c2f4e67e244ad67d128356796f16a6793702167734ea96768b7d5675059e1674c2a2b67467a8b6725372966c925b066b920a7669c157d668da8a2662662dd660cbf9965fede8165ecfe9565ac000965a1f8da654e8e33653d59ad6523650864f682fa64eef25864eb336364e8dd8464d873c464c7f7be64b7ad3b64b360cb64b0a1f764a58e8d645769236447b3656434111b642ca366641e4d8c640e03c3640a84c863e4ecad
  | 6, 14 => 0x73a0b8e6739fb2ee737d83c5735910277342355d7340f24772ef6dca72bd749572abecfd72a2136b726174b272544e6572404297722a761971fe4a9e71f3556971e3266f71d2899271b89ddb714db956710250cf70fcb92370f5e83270d667f470a25e09706a3cb57026a2e47020915d6fe4465a6fc9a6bc6fc1a88e6fa28b5f6f707b796f69cdae6f57af006f0989966ef9ea906ef0fd586ed0fcf06ed06dff6eb087bf6e50e4386e474c536e2995fc6e173d816e14a9ec6de3c7286db697cb6d686cfc6d1dcb976d17f3326d14f47a6ce5b5e76cbdfcbc6cbb31cf6ca913216c98e3236c49263f6c200cc56bf9ec0e6be0d9c56bdbdd4a6b9d34526b9bc2d8
  | 6, 15 => 0x7cc0f2277cb729807c8f3e9e7c6318d37c5374e07c3ffd917c3aa6b47c10dc3a7bf4f0d07bce0f347bc1023b7b6725447b3832d67b25b7ea7b1b96807b04b6797aec8cc87ad2b1d07ab303347aaf71917aae925d7aac0a597a6f5a907a54abd279fa3d2a79910f787968525e796617bc79200ff078eb4b4878dd4e6e785fbb69785aed19784d94df780eb1f477efbb2077b3cc8e7792b7677791e02f778997fd777c7ff0772fe0de7721d81e771ab964767e493a7671a067764f54c57610f80b758085f375584ebf7527448774f27fd374d44644747af2d8747725a7746f99947455993074401114743b1f9574297a2b74289a0074102fdf73fc553573e6ad25
  | 6, 16 => 0x83e077ff837a8c6f8358103b8305193682d0e67e82cfbae682cbc11982b8d5e582a1db93826c763b82677e718219c1138211839e820a2d7681df85fd81ba835b818e00b38185afdd817a7030815026b3814d79cb814a35948134b7378128988f811f7a778108f5d580de0aeb80c336d480a1645e808545538042383a8034f0d5802e3df3801fca1e800d251d7ff33fb47fba106a7fa590157fa17f2d7fa08e237f9b2e9d7f707bdf7f5ee3247f55c2cd7f323b837f31549b7f1122787efe3da37edb9a9e7e9dc7627e7bea2b7e70de987e65ab497ded71687dc1c7b07db501017d9ac7197d8e09817d6ae9857d5e0d707d475c447d1de78f7cdd11327cd3d5de
  | 6, 17 => 0x88c93c0688a4e8f288772724885f25ed885edf5e884ba7638835b798882e33228827ea5888223b298801d4aa87fd5a4d87e0558b879c00b98791468f87640e0d875f3ca18756f26a8754684287428a318735c0178719d8bd87191cef8702583c86fdb9b286f2d9dc86f11eee86e9270086c2fcad869ee08f869a9b0d867ccb0c86742cc885ea534985dc5a7785d2fa9885cdb6f385c7076685b3137b85a908c185932cb1859118bc8590240b85822928857f97438554722f85217b03851f2d3a851dd98984fccbd184f7a83d84dc045084c7a47a84c756c784c3e2e784c3a2d884bd75e484af717084a3f47e849f08f1842d41f884133b78840d0d0583ee054e
  | 6, 18 => 0x91bd841f91b5a50791afda2591a4094b9190d865918c0b3c91610e9a9145d29c9118dc37911449339108e44190e08d9b907991649070c7d890394b21902d42e68fee5b738fd79eeb8fb5df208f9517088f85dfcf8f6aa0e78f5981578f48588d8f1d96948f14ecdc8f1475508e9bed948e310db58e0dede98dc0ace48dbeebd38d6af6588cd71d6b8cb8c27c8c7345508c1f03748c0b847c8bfa9d878bdab9028bcce68e8bc84fdc8b902b5e8b5a10078b5384d18b3e0aac8b3765c68aec7b458ad1ea918a7a13118a2e304489fef2ad89e8ad3a89e45bf689df78ae89cbc50b89c7b8ce89973f718996f8d2892c1d23892a927689105c1d88f29b1588e18f7f
  | 6, 19 => 0x98b3d94c98619e4a985a0c7c98595028985795a99803e10597fc0b7097ef464697e7c1fa97c2179297b9679b97a78488977f8083977305c7976c045197436b029700bb9196fc981196e6579696dd870896d24b5896c24d9496add4e596a3cfb396854b1c9677317e964a97e296053d6d9602e23c95fe23e695ccefb295ae4a6f958461c5956a18639556268595521fb2954d8b9495207ddb951da65a9516988094ff8b2994f1f4c294cfaf2794bcba4894b1da4d94a123eb9494ca2a948c8cf894866248947f766c94750120945ffc3494541c20942eca18942750119405793f93aeb29b93902224938b0a02936b4ccf93359b7c9229928591cbf93091c388bb
  | 6, 20 => 0x9f9ecde39f8ee6979f46ef969f1dfb699f036b929eeea1d89eedf9bd9ec88cd49eb63d339e8e9d419e65813f9e64ce709e1d6d429deb7a269db63c1c9d92bdec9d7e93259d1c28759d13f6189cf3449f9ce6ed389cdd57e49cd9fe609caac1ff9c9c6d959c7ae5fd9c7aaa2a9c7a60ed9c78d10e9c76e1479c66d87b9c64ce1a9c3e2baf9c2c5f059c26bece9bffbfed9bf1a77e9bc5fff39b9bfb7c9b98b1a59b71a0e89b456b8e9b41dafe9b27dcd09afff91c9aec6f109abfa6b79a7211c09a63a6d49a4454279a2b628199b2aee0998f8fd0997f8a9a99671f219965b5ab9954d9bd994dc72e994890b5993dca69993c0f3b9902444198c5cc1e98c2affd
  | 6, 21 => 0xa776b124a76b0c5ca72e4a72a71a3ea4a6f2266ca691012aa674639da636e042a6069ca6a5f153c2a5d51ee3a58d834da57a1ffba5161f87a4f6f59ea4eb5842a4e0dc78a4c51573a492240ea4876c90a484da41a431ab0da41ad88aa3e6bbdaa3c8e0cca39cde54a39a1810a34a1548a3301a88a31bbbe2a2fb0df6a2c2dc51a29cf83ba2909459a26028aca23b1476a22bfccfa21e100ba216d3a5a20645e4a1f80032a1f58b75a1f38e59a1dd53c5a1d971c6a1830f2ea1745b98a173404aa1702371a1376b8fa123b27ea0d28d60a0a4d1bfa06ff038a0439bcca00b85f99febda859fe2f5c79fd69dc59fd364a59fc291f79fbd040d9fa7a67b9f9ee430
  | 6, 22 => 0xb01a54deb015dc50b00f1a9fafee5266afed5dd7af906d8baf888e6aaf7a35b8af3e3099af2399e2af14859baf124c4daeec9bcaaed7c9d7ae98dc4dae94fcd1ae9485beae57b51aae1f5e05adfb0d1fadb569b6adad2e69ad73f346ad058ff7ace13284acd99b96acb24fa4ac4ff9d6ac4c3d4aac498916ac463922ac023a99abea406eabe5daafab9aa691ab99d814ab93ab1aab6c8e81ab5aecfaab4015eaab299135aa845a4aaa6cffdeaa697781aa2a748daa0d3cb9a9fbfd3ca9e01b7ba9bdf654a9a0c24ba95c9e63a92cc8b6a926e8ffa8ec0c70a8cb6b76a8a8a808a89f0061a84d6578a838741aa830e1bda7d962b2a7d49e1aa78f7857a77e4e1f
  | 6, 23 => 0xb73ba46fb71a8f34b712ccc0b6db4e6bb68d3f41b68300adb65b39aeb64d58f5b6402961b6396c22b6376457b632d107b5f2365db5e1a8aeb59479f1b5743a2ab55b5555b526fdc8b4ff5fc1b4fcce34b4f3e4aeb4e4c77bb4b4f0b8b496a211b474b0cab46460a7b45d867ab43b8513b438df31b4351023b430cc6ab3f31866b3f16d26b3ef8426b3db174db3d98d97b3d4c9a8b34ebff7b332450ab2dc6a49b2da5147b2cdd0e3b2aa3444b2621c3ab228d197b1df591fb1d19a85b1abdf08b1a27f24b19a23beb17bf377b1771af0b15ac357b143219db13e656fb11fde18b0e7594fb0af3b6cb09a9539b08b397eb047fbb3b040b1e5b0366ab3b02cebc4
  | 6, 24 => 0xbecf8a9dbec2a947be868541be7c5cf1be4fef88be20ce31bdf31738bdeb6037bddaae74bdd81e3ebdd5c701bdb368e2bd77bebebd4824cdbd4189b2bd1d583bbcba253cbc7536e9bc695cbdbc5c12d9bc4734cfbc2e13eabbdc6d40bbd8cf35bbcbcd07bbcaa63dbbc6ab28bbc34193bb8ca9efbb836975bae9cff8baa78cc5ba9fd998ba894f3cba655d74ba48d090ba3142cdba170c41b9d372a8b9c4191bb989ea4ab989e133b9896db0b983cc05b98347cab9799f85b975a2fab95e7cffb94c3e77b94b6405b94a619eb938a0d2b931ca15b9301f6cb9213961b909d58db8dc5f67b8d5ca32b88aac22b824d390b7c07274b79d20b0b76afc9ab76840b6
  | 6, 25 => 0xc6960b02c67ded7ac669c5ecc63eca62c63d33efc62abf9ec61d0068c61cfefcc600091ec5f069f6c5b3417dc54ac3e5c53bb6fbc526b7c1c501cfe3c4c8c7dcc4bcccd8c4acc54ec4abe846c47d4687c478bb7dc46fd4e1c4217595c3f2836fc3cf519bc3add4dbc38e7fdac33ccc95c3040c84c2eb25ebc2d474bfc24cdec2c244e2ccc1d66b80c1ccafa7c1ca0261c1c5ae3cc1c3e2a8c1975a5ec17e267cc174161fc16b2e14c1422d7ac1352120c125c4ecc0ff7968c0b5521bc0acaec3c0920075c0845ba5c05fca4bc05b99acc0340c14c02f2dcfc0265a9dc01cf343c00d0e05bfc4b2d6bfa893cbbf9dfb78bf935a2bbf7d7222bf27cfa1bf1f06e1
  | 6, 26 => 0xcf54d149cf4fb688ceb01786ce7d6d11ce513a52ce3fb1b8ce397554ce300802ce1b7673ce14f27ccdef0560cdcc3c4dcdbb4b9dcd869532cd796504cd4f7be9cd12cd33cc9363a8cc78f6c2cc77ceafcc6c3db2cc597c90cc1626e8cc10ddeecbad99c4cba431a1cb780b12cb6380c0cb5ce5f8cb5acf6ecb41e915cb123d34cb081656cadbb452cad4fb4ecaae937eca9df167ca6ee783ca6af7ceca4b3dedca36e555c98bdb0dc9890522c92e182dc929df6bc921bce2c9213135c8ff500cc8a91763c8708001c84cc222c82c64c0c816b9b0c8157b00c7b8fab8c7ada264c76d08f5c76087dec74223e5c727575cc70db456c70cbdc8c6ebf647c6ac92f2
  | 6, 27 => 0xd70f7d20d6e74e73d6d8107cd6b4ffd7d69c7eefd696543fd61f07dfd5cd3068d5bed031d5ace93ed58b2c51d58831fdd55011dad523ab27d50d5fc7d4fdbe0bd4caf106d4bc6a48d47fb334d45e3494d43887f6d3d289aed38d1e07d38b4192d37e4266d352de32d34cb2f2d3225edfd3206705d2ddd005d2a75815d2a175fbd28ea67bd278ccd9d26749dfd26435e6d2520475d216cf01d1f9bc49d1dbf51fd1d3800ad1c5a1a2d1bed8ded1a85ea7d1a508ffd167d17dd15eb365d159f698d154d2f6d131e44dd125c1b8d11dfc41d11d43d9d0e09d4cd0cc64a8d0c1b6a5d0b22991d09a93b8d097bdcdd094e287d05f030cd01ddfe0d009bd4bcfe86db2
  | 6, 28 => 0xdf55ace5df2c1a6cdf0d5508def6df2fdef0a7a2decea0c9dec92836debab3f6dea5caa2de86720ade7b1d60ddfe24c1ddfb673bdd597888dd58a27bdd4acc15dd2aed4cdd165659dcf56578dcf4be91dccb3a10dc92e8b4dc7371d6dc70f951dc6a50eadc5e2ea6dc496d0adc309c37dc21e8aedb3f97c0dae67712dae53738dac5d53cda729c22d9fd3b4bd9fce2dbd9f9fb5ad9e65b29d9c25d72d9183515d90d23c7d90c8a08d90874f4d8d7a20ad8be7f82d8b3c1aad86d6c10d8410d98d83fa881d83c308dd82cc648d82bc6c6d8241155d821e6efd8029e6cd7fa5c0bd7f56e8fd7cc9172d7abfc7fd78489b0d7367c00d73212cad711873ed711610f
  | 6, 29 => 0xe7874908e782a3f0e7416ce3e73d0ef4e7028f33e6ea774ee6e30b61e6d0ecb3e6c4840ae6a21605e69c2063e6745f0ce6646590e6527f1ce6271581e5b4834de59250e9e57f2584e56bb81de542b54ae5218b8fe4f67ebde4c7be3ee4ac1bcde494ac88e460b090e44b066de3f8a0bfe3b24b4ae3aa85bde389c27de2ee5100e2d3a5bce2c9b3a7e2c172d1e2ac7c7ee2735db7e26716dbe262f859e253abf5e217e931e2099b26e1fa29cee1e44b45e1e3569ce1da18b4e1cb442ae176c4bae15375c2e0f1c762e0e308b4e0ce09fbe08b6078e083d2f5e06e49b0e03fb521e03a025ce03536b7e030ee6fdffde09fdfb69cb6dfac27e8df7f0440df5e56b6
  | 6, 30 => 0xeff4d5bdefb15abdef7727a5ef71ccacef6eab17ef516306ef3e15c7ef2de1d9ef2ddac6ef288f6fef230076eef8330eeec2419beea6d1bfee9fbcd2ee9fa4f7ee983d24ee839dc7ee562b19ee2ab314ee291bb5ee1f1443ede5089fedbdfa38eda9ca0bed7b2d32ed2150faeca628aeec7aa896ec65af36ec50ced0ec3850e3ec0dca4fec069f37ebed4b1aeba3e7d5eb9e1ad9eb740265eb5f4fa5eb5ddff2eb4b9c34eb445e38eb206a23eb2014dbea9d1fb1ea498a33ea213204ea176e26ea00f9d5e9ff4b40e9db4980e9c17ac3e9bec388e98455f0e8d88633e8cc2054e8a102bce871ce44e821eb00e80b4ff4e8032390e7e67943e7b23eb5e794d977
  | 6, 31 => 0xf7560a7bf725668cf71347def706d820f6f4b972f6d11c85f6ce374cf6c52274f6c0a9e6f6a69408f69df151f67f9f33f676fc52f66d7871f6082705f5fdbca7f5fc7c7ef5e24043f5dedc51f5c99623f5b86012f568061cf560c56df5384da7f5201102f51d9466f4a1f409f4998b8ef47e464ff476a720f4321bb1f425f4c8f3f4f89cf3ce4401f3cd7e92f33a46e4f332fe43f30184faf2c5d31ef294e9dcf26e4afff24c59b8f21e0ef9f20aae0cf1f0545cf1ecc207f1d4fd88f1c41093f1a45982f1756040f168aad2f1575841f14e40d6f1484c9bf147f2cff117cd74f10f1c73f0e7bbcef08f5beaf06606dff0534097f03cf966f015d6b3f0052578
  | 6, 32 => 0xfed72256fec51e4efeb9fcb9fe96ee08fe9162b6fe5884aafe2195f3fe2153f7fdf4a2a0fdec5f37fde69114fde51eb6fddfd530fdaca9fcfd5f7f60fd5dfc54fd3b5006fd251713fd206b72fcd7d8adfca7338bfca6220bfc999943fc763106fc2cd247fc1eeddafbf027dffbe810d1fbd2c66bfbb25762fb995fa7fb7f4ed8fb524cb3fb40180ffb033c92faf50129faee7be6fa708e36fa708855fa6a5cf9fa33bbc7fa1d4a58fa0b1386f9d8e4fef9c74076f9b644cff9adb550f9ab72a2f99b5510f94acfaef92deb93f91ede3bf90a8cdbf8ee09e8f8edbfa8f892f2a4f8701aabf85db49af835a08ef826861ff80590edf7e4cb63f7d3716df7b5ea12
  | 6, 33 => 0xff55cf6aff54147cff50c892ff3a0d83ff2ee50eff280e83ff240698ff144998fef125aa
  | 7, 0 => 0x3ed92a803e863b503ddb4b703d42f3f03afd08103a7dab8037430a90371beab03705d8703675fb40361e5ad035d30f703429a9803371e350303805c02e65fec02e22d0d02d3c23002c6ab8002c256eb02beec8302976239028dbbd7027b432e027b17cd027063580269625d0265ec62025cfb0e025908930249c9fd021c91d2021a30de01fde65c01f1b64401eb76ea01dfe0b301b60d1501ae1d8b019aea8f0195105a017961310178a59701608235015f4010014398da012ea7810119d7e10118105d0104396600fd20bf00e91f0600d64fc300d1a74d00bcc88900b5812d00ae951800a5a4d50095b9cd0022e4f50015beec0014ac100012918d00008309
  | 7, 1 => 0x8359101082691ea0825ce0e08199438081475360812e9d20810a57708028ac807f8a01807ef062507ce1bcb07cb813407b7fb5607b641fb07983db607850d32076d6b990750f592074491b00742b3f4073f35800735b008073325e006ee887a06d1977a06bdb89706a988cc06a947f106a91e4f0694c235065b88aa0620bd3c06058e7305fce6b405eb878605e2e7ad05e066a505d05fe505c6c8a205bf0a7e05ad0cb505ab6a7705a82a2b0584bedf057fb0bc05782333056fd65a056c7bd7055a5d2905575f0b053850ae0505d3fe04ea58ec04d7cdfe04d6122404c05c3504bfe65604715e16043b1561042e037c041be4ce0406a80e03faeced03f28e3f
  | 7, 2 => 0xcc9b58e0cbb9b490c9328990c7e8f050c6522a70c56acf70c49c6420c3025590c2d1daa0c1f09b30be71cd10bd00f4f0b97e4e20b6ee8fc0b5b24920b53118e0b49b0210b0b71380ae82a630ae4e73e0ac4b2000ac2d5230abd54ce0aba57dc0ab1ebd10ab126a70aa087cb0a9cd3050a8ecae20a5f32fb0a5b2d090a5a70930a51d1c70a2d480b0a2c4ac90a2c0fb60a1bf75d0a13a1ea0a0f27a80a01adfb0a0147c609e171be09d41c9d09c8d28f09baeccb09980d660993718c098e7675098a34cd096007a6095586ce09426d5e091a04a808fbb0f208cb9ce108cacfa108c7a51808c4ca8c08c04d1d08c012b3087efbc4087422cf086df8bb0854a6e7
  | 7, 3 => 0x10e7a1df10e53a4d10d2e4f210bb35d610af072710ad2744109da7f9105d8aea1053c684104dd56b102d5d29101cf310101b3e7b0ff9a7000fdf85b10fcf05c80fbdc5bb0fb89c5c0fa21c940f7f9fc50f5e8c8c0f573c4f0f52f7e70f44efe30f4449ac0f3857a10f27162b0f232de10f1f5e220ef2837c0eef519d0ee8d64b0edc5dff0edabba70e996e460e68f5ce0e61f0f40e61175a0e5f28150e5684bd0e4468b30e41de8b0e1565440dffae9a0dfe78570ded8fec0de050250dde4b6f0dccdd400d92cc860d7874cc0d6a41550d52fdb80d42f2870d2ccb870d2562560d17b2ad0d0c54ec0d0593ff0cfdf2310cf25d810ce4df140cdf0e9d0cd48c5c
  | 7, 4 => 0x162c9eb51601e6a615c8492015c5698315af3244159152e7158e7f8e157fbb2e157ed9321569f46a15613a2615303b881503f23a14c596e114c1c47914b7c4bd149a4ea1148f3e3a146401991460b5921459d313143c8bc11425a52614025c6513fd8af913ec0a3313de852e138bc72e138b29e3137fe98c1357233a1348089f133bd655132b161a12e7b17412a15cce127f9ba2127da1a7127639491255565b1250f041123f5f5c1231c29f1227f09d122391de12235b8f1204e72a1202d49811fe7cb511b8c880119a20571194d57e118ffc6d118f15691182c6e911827c2311664cfb113fcc38113c00b61138b0dd112ec5f5112e0729112b6c9010f31c58
  | 7, 5 => 0x1a0a201f1a0397ba19f66a1f19f1274919ed676819b9c86819af31941996d3a019812182197c378d19729319196c97d4196926bf1968ee0f195e4838195b093719570811193d834c192eef4b192ba83c191c880718fc4ac618f7b2bb18f4e10a18f4153718da7e6718c0ea0318a297e518a064fc18917f94188a4a48186b8f5c184e84e31844ecf9183e4131181b6ec818086f521804d3f117f65a8a17e17fa417e1090f17c0c8c917bee38a17be5b5217b10efc17919cb61783d36c177526e4176707ad174309b41741890b172f57431700e99016ec8eb016c4ecbb16a0d74d168d210d168597dc168319a41682538b167ebc1d165057dd163de6cc1635ced6
  | 7, 6 => 0x1e82e74f1e7897721e6e6ef41e4065cd1e3de7a11e3d7d241e12f6b01e0e95511e0b09831e0943ad1dbf2e791db7b0c81db24c071dac9b8d1da4e0dd1d9ce5cf1d81d5d01d6c99f11d64beba1d4144f21d2f26441d134ea11cd264771cc999b01cbc6c011cb8bbfe1cb489161c9436e11c9375ba1c8d91dd1c85d82a1c71cf231c54452b1c4743d31c09c7461c0377111beeb9a21be0e6681bde7d8b1bd9fed91b9b06e31b8f4bc21b8240731b7ca3d31b6b542a1b5236211b3e85491b2f6aae1b2d95681b289c101b23c71b1b0cee2b1afbbe891af426b81aeeab4a1adb9ef91ad849771acf13831ac426e21a8c40601a7fe1811a6abccf1a1563af1a0f52ac
  | 7, 7 => 0x223cd0d7222ff62422272e9b221a04bf21f97b7521f5914321e3ed0d21c9d5f421b9d61d21b82f642193e1a32192d987217e35af217b852621770d2e2171d80121677a512161cccc215c2f81213b829921377717213473fe2133aa12212934402118d8ca211707542112506520fb4f1320e8a28b20e5768320d5173220c54d0f20b871ce20b14afe209a73f82087c70b207bcd01207a6993206d00e32054612c2051b98a202b40b22016bee320135a992002d0d71ff147e71fd5f0941fcef5c61fce16b31fc8cd881fc1b3651f904b671f6b357b1f61f2031f548f781f4ee6cd1f3ace2c1f1d1a3c1f0666bb1ed2c8e21ea2ec4f1e9a33da1e90f7041e89f025
  | 7, 8 => 0x26c5b4ad26c1988426bd9f6626b1271a269dd4ef269d048526817b75266e37612669301d26249950260e7d4425f0a5bc25ee158d25c4c87525a172b7259e58a9257d5d36257d279f25613c15253fc0f524f266bc24de429724cde72424b3998824a4de90249e7ea9249ba4b62486bc562485e17f245dbecd2457b5f3244ffd9d2443f9d9243ddeef242a74e0241eb847241068ab240171f623efb98523ef534823c774a923c4c63823ba6a4823b15ea923ae6b3923a12dde235aeb072353dcf52346b737234439c92343ced9233d0b0223304577232f19912308cf9f22ef836722ed363622c3010822b12ef0229fe3c6228b5c7e22880a07228611c722670883
  | 7, 9 => 0x2b08aee72af131462ae3339f2adf7d9b2ad7bef92aca669f2ac0165d2abf74ef2abdab9c2aafe6892a556fe22a35c9982a260c4a2a1fbbbc2a170bea29f7907329eedcbd29ebfa5729dab51829d1e5ae298eadc52988c78b297cc0d4297400f8293e105d292cb8d4291ed926291ac2432916daf8290d7ed9290ba1ff290449ee29007e6628f8e7e628e9e51228e6c93828e07b2128c6e80f289d79c2289b9dc2289b697328992b9b2898a3ce2892791e287e885d28708577285ebc002841347c283c9c4b28288f9f27cd29a427c003a927a7a87827872db92773e486276e8c7427453bf22738f9922737a5c4272d467d2718f8a72700dc1926d54f2426d06c10
  | 7, 10 => 0x2f5034ff2f434f702f3d7c162f3d30c52f33f4072f2664432f1652262efe40192efc30ab2ed5b85d2ec2c0172ea07b222e80ed852e68dd842e2cb24b2e217fe22e1f778a2e1add622e11824d2dfd8d012de265ea2dd5e4112dc672312dbaf0122d9502332d903f452d851e242d7eac952d505d862d3e290c2d3564552d20474d2d20343a2cf97cf32cf5eb502cf45da32ce31b062ca651be2ca5acfa2c7c6fca2c6407552c60eef42c53bad92c4ccf172c229cd72c12ac102c01dcf12be503562bdb54b32bdaea362bc026802baecc1d2b93415e2b72e4032b6d142c2b558d382b4f10092b4d82e32b4aa3fe2b49a7652b411ce62b27e2c52b246d112b1f2156
  | 7, 11 => 0x32f5b1f632f354ef32efb38032dcac8932d087a432b97fb332b0148932ac8e8132a1551e329818b0327f1b88326f6bb3326ca84c31f3ad7631ef11e031cae27131bc8ad831b6f59e31b4edd3319ed4c2319e342e318d7645316e3c873163e45e315de65d3129925b311656bb3107d3ae3100715730fab30230f40e0b30f3040e30f18c7d30ec4ec230cc7bd630b6d8d530b46840308ead5a308a8d7e3082ffd1307c5741305329773044b910303ef5b0303ac8283034e8e0303247ff301c9a4430108d352ff39f242ff00c9c2fedd83d2fd2a1332fcef3112fbe19942fb48bb32fb4080e2fa4872f2f9ebac62f90630a2f8b2d892f840f8b2f63e8272f52df4e
  | 7, 12 => 0x379e351a376b719a376ae8ba376a4f693758648937410a953729589337223166371be02137130f67370af112370a336b370601cc36fc90e836b1e54136a791fd36936f68365b88e636374b24362a4120361f349f3614145a3612463f3606d99935f33d5935ecbe1335c4726635afc09335ac22d8358f846f35660ea43564cd08354c0f9d3532e67c351634a534d1c21a34c3851934b3dda7348ee9a334824e4b347babe73477e0e73470c8ea3459e8e33434cfff342d34383408359e3403c4c73403b3df33de028e33d9204b33cc835133ba360733b9b7a933b3dc6c3392fed8337098c0337026a6336f124e3355b658334f6f943331c9d23324392b331102a8
  | 7, 13 => 0x3c1496473c0e328d3bfbc27a3be89f973bd7674a3bd23dc43bc37a773bbeecf43bb3e5603ba62e7e3b94ff863b7296e23b6fdf4c3b4f8eac3b4a54253b22fa393b0fb5c53b050e923b01a1ac3ac378663aa5591d3aa36a393a9deb413a89e9a13a87e35f3a7c283e3a74ace13a70e42a3a46f6ad3a446c543a42a8d23a3c7d603a3459363a2a98543a1fbb533a03227c39f7320a39ef9c8939e89b0539bb472c399e57ad398636d13967a2a239625787395f96ae3946c7173921e01d3910511538fdb8ca38f5e0db38db74c438d197fd38c5ae4938a9e04d389e3ae43888048438879a07387cf5323839e4303830cd08380acf4537e1825b37c6110237a0aadd
  | 7, 14 => 0x40765b4d404651584027cfa640182f173fc6f07c3fbcee743fbce14f3f9f06203f7c71933f65fe1a3f607a9a3f392f083f22e95d3f0906453efe3b2b3ef2c9303ee60e733ecfc2983eb194723eadf8b13e8a1e9a3e7a10813e51fe3b3e4585ef3e4085f23e343ff03e2a98cc3e233f573e2132c13e0296363e0239243dfa8de33de456ad3dc8296e3dacda423dac4d463da22b0c3d9d8ddb3d98ed6f3d927cff3d8274623d6b71c53d4d12c53d4337b83d35d18c3d2a59a03d1bc8603d090d813cfa499c3ceaa2313cb7623b3ca5cde93ca2e1bb3ca233863c9e943e3c90f9c23c771e663c69b05a3c630df63c5fea2a3c5aaa9a3c56aaf93c32dd7e3c25f26d
  | 7, 15 => 0x44b61a4244933d16448673494485a31a44841ad0447e87f54452ac38444e189144408d8a43f8662a43f367b343e74c2043e12dec43d4b83643cf42ba43c5ff0c43c2fb0343bdd24743aadc8643a70ae543a4a4f9439c4239437d258d436f3207435ff13d434d00234347ad1e434424c54340b35a433d198143363d6c4334ab1842fd434042fcabe042f9159c42c78bf942af24ac42ac8814428d32cd4288fb3a427fc4e042658e874258c7cf42496c5942468d624222419b41ff453e41ece84641df900c41cc598e41bf15a941be98b94197cdb1417f83a6417d929a417af1b141230c9a40f9245d40f1332340ee780340be667a40b9407740b8fa0c40a506c4
  | 7, 16 => 0x495c4e39492cd1554917457a491357a7490b118a490997204902fcff48f0de5148ea497248dd5e1248c91b3648acae564894d02c4887d501488041ea4879a973486b9cc548699d50486376754860e5784860daab485f7814485e935b485d3eb7483a13a9481369714804f0f947e015e447dc3ca447c65c0e47c2ddf347989971479792e1475175c646da305e46da15bd46d9577146ade2ed46aab0fb4695e7ff468b2a3e466217a9465237e9463c9e97463b145d462ac2114618925d45f648fd45df76c645cb867745c877ba45bd00e645b72f0545a85a2e45a249ec4591ff1b45804f7e457aef8e455cdf5345529885453f5dcf451f459644f53a8844c9180e
  | 7, 17 => 0x4dc551704dc28e604dc1872e4d950f414d7c1ea04d7144ba4d6d7cb44d5e5d8c4d5aaba94d5415874d3a18534d39bde44d121f5c4d0e5c5e4cd683a94cd640494cba213e4cadf95a4ca53e9f4ca0b7c64c8acde64c87034d4c49ee244c36a1474c2e2dab4c2393e14c172de44bf9df2a4bf3646b4bef9b8c4bdff8b34bb6a0f34bb58e994bafe5ef4ba363834b9c124d4b940b2a4b7eba714b6d7f204b5a26174b4480574ae60acf4ac781234ac6b2644ab175a44a9c663a4a97a0934a7deab24a5fc07f4a35c0054a07ce474a058ddf4a04c69849ff502c49fcdcc349e9097149d9a00e49cec3ce49c5fa4249b6faac49b6ef6349a5fac849601924495df633
  | 7, 18 => 0x51ae9cdc5171a2a851682264511749fc50fcb6f250fc017750f4e59f50e8a9c950d022c950bf5a6250b9f53e50b3fae650b00b3f50a81ba650a187cf50989d6c509453695073a02550613e875051ca7b5048c82e503e3f225036a9805031cd6a5013ea855011dd495008758d4ffb3acc4fe884164fc8b2954fc50ce44fc4320d4fbfe4264f968dac4f5a6fd74f39f6e54f251f904f23a3794f13fa594f0a25424effcc8d4ef588884ed927454ec079ac4ebf4acd4ebdb7684eabf50f4e84270f4e72d8c44e5a8cf94e54bd934e42b01a4e4273d64e3bf0d24e31041e4e2ff7f04e2e2e584e24e1914e0c143f4e0572e64df656554df645384de4268a4de1bf62
  | 7, 19 => 0x55eaa36555e3586255d9162255cfdc9455cfbf3655ca8454559bb925559697f955825803557784d65567461a5546d9e8553eb09b5529dc4954f23c2354b6e70b54a144df548cc5b55478803b5469c3a654552b86544cbfa35445234c542a9fec54158fba5414d92153fd63be53fbbe5e53d6fdcd53c5b5bb53c44b205385715653763ef25359b3fb534c3a7b5337e083532e71fa530f7a3a530dd69552fe543752f219fd52bc8da352b7116c52b710ef52b64cc852996d67529841815291c637528cf0845271f78f525dc762524b30b65232231852162d285209225152090bb651f0381351e1ba9751da055351cea8ce51ca1f0951c02e4f51ba44bf51b23da8
  | 7, 20 => 0x5a06035559d40e5959cb464e59c808ea59bf3e1359b7ce7359b6267959b0e45a59b054e2599774b7596cd6615960b863595f358159544cc15931b200592f854e59196ee15917dafc590cad6c58fc5c9c58f7d5b558e4190158c94f5558c0f65358b7935958a76e4c58a6bc71589ceb6e589c22005874c9ef5868b5295847a614584265bd5837cd815817070f5811d89d580cf400580aba2258039e4a57e3cfab57c41e7d5789f01b578258d057712c1d575efb43574a3c07573f27d25718f8f75710d06856f73cc156e04e1e56d1b67056ca5f7656c60c1156b59cc556abff9d56aa4098567c05d556691898565e118d56572be5563c1fa25608f77a55fdc57d
  | 7, 21 => 0x5dc0c5455daaf8da5d700af45d65ff9f5d4fb8a95d4b8dda5d4b27ea5d42d3d55d3f4e595d3edab75d2418025d0c7e285d0bb0805d017f515d00d2a15cdcbfba5cd1d3785cb8336e5cb2738c5c90af7e5c8c99095c70ee4c5c6f50de5c46243c5c4617e25c3394dc5c31f5785c1389b15bf22aa55be5c6c35be23d125bdb1f905bdb091e5bbd1be85bb9c0fe5b96d7675b7c89cb5b791fcb5b7342755b6d297d5b62bd445b4abddf5b3d47a55b339c8a5b32862f5b26af105b22d3925b212d615b1ef03a5b18ede05b11e29c5b0a164f5b04d3015aef23a75aedd26d5aca5d735ab8a9c85a96d7c95a910ab55a7d937a5a6bdfcf5a64b4d15a24f22f5a1b567d
  | 7, 22 => 0x61f432cb61eea8e661c7627361a6516861861427616dfee361597ca76158bd67611e602560fdff7e60ec0e9560c03ec660c0314560a2f9d260a070026092d9466088d7de60810cf4607909e8605ef7b2605c2bfe603fd012603207d26013f455600fe916600cf9fc6006ceba5ffed7895ffe691e5ff7d54a5fbb47935fbad6525f9a126a5f91e3405f8fd8525f83829a5f6459b65f46862c5f2aa0ae5f165cf25f0fe0325eef7e535ee0352e5ed1d7c75ec7b02d5ec573c05ebaaa545eb798db5eb355125eafa1875e88f3ec5e6b51f15e6437225e4e7aea5e1f89135e1f58e85df835fb5dee6b6b5de6174d5dda24d95dd4c4bc5dd2db925dd205745dcb1cfa
  | 7, 23 => 0x6673126166704cbc66661737665731e36653f889664bccff6648f7da662141df6607820e65fe36fe65ee170e65e0dfcc65da3c0165d8cf8365cb0e5365be5a3265b8efa5659ebb80657f5166656aca3b6567575865576d0365542bc0655258d66551e045653bb5a965295aaf651e0042650bc90d65039c1564ef0a7e64ec986864e8dd8464ce772864b6aefc645200106438425e63e43a6763d98cb463d0608263cf269a63b72ebb63b2961b63ac53e5639a5bfb63965c28637bac95636a64c263668026634f0be1633e4e9d633cbe4b6322425c631b9b4d62ce0a686290ae3f628d611b626ebcc06245d4796241b5f7623567bb622d0e096226b0da61fc5c7a
  | 7, 24 => 0x6a5e2e496a51184f6a3c8bb96a325f376a20e39e6a1ca2e86a167a296a0e13266a06ec336a03c48169f143b269dc4ea969bc1caa69b46fdc699d8126699447e769904ec96986c1e16986998d6983d67d69821e2e69548d2469506ea2694eff3a693b83b46930df5d692e705168e6746468e057d568ddc0d468db01f768c3f13e68bee2ec68badc8d68a3fc9b689eda76689e793d68939ee068832f49682f16a8682cfc41680f5b2667f8c41b67e9fe8b67e8562f67e6a9b26799ca88677670876773c1ad67712e0c6742cff1673f5221672e59816722ad00670425a966f8385566e34aed66c925b066c490a266c18c7966bfacda66a84d036680be2a6678e449
  | 7, 25 => 0x6e27620a6e0c2cba6e0b00166e0a23226e09f0ed6df716036deecba36debd47b6de2735a6dddc0956dc9e3346dc790936dbdca856db673d36daa670e6da3d86c6da19bfd6da0706f6d72199c6d419a0f6d40eb2e6d2479296d1832df6d043ea96cfba4ef6cee2f236ce7882e6cdc10756cd1684b6ccff0286ccf66e66cc215b56cb455396c8d3bdf6c7982e66c745d036c6f25de6c4919c46c24c4ee6c19ec676c1691c86c0ecbaf6bf497796beccc2a6ba8875c6ba70ca76b9ca6a46b8cb2cb6b7dbe376b7a5d706b78b4ba6b67eb126b5844706b33d05d6b26ccef6afb3f026aef56286adad7966ad125e16ac5e7666ab557686aa680f36a9e81306a88787d
  | 7, 26 => 0x7334a583732141b47312259072f14f3472df1cb472dc8f7572d87a3472cad56472b0165172a64171728a2c6b7283f4cf7275c3b8726be43a7245905872428908721880ec71ebea7c71e9a12d71c2dcea71aff3b771afb552719bd1eb71956b60717a05fa71686d2e7162ac1e71541dde71276558712532d471226d2f7114903f70edda1170e8ab9670d8105170d14bca70cd5ae470b88ccc70ac39d170a843f57090df7c708d1f83708c5c74706fc19e70650fb2703080d5701f7d856fc2e55f6fa28b5f6f955bcb6f93c2616f8e9e8c6f8803716f6d0f5f6f508a4a6f28475d6f1f7e7a6f0608ee6eec8df16edf7c9c6ecaacfc6eb087bf6e88f0cb6e665648
  | 7, 27 => 0x780e15a177fc92bc77f91bf477d6999c77d62f1f77ca41f377c708b577c666a777c60fd977af7d447776009b7771a6e7775c01947758d2ca774849a2772d50a8772b419d76eef22276e595be76d3771076d0c1e376c3c04676c0ec2276b13fc476a567fc76732db176728aa5765fad72765f42f5762e2911761777c475f001ec75ca695375c023c975b14543759c7fcf7590c5d17583465475597bab754e9139753c1a0575319faa7528fc1e7527fdbd751d7b857506c33e74e4177e74e0799b74d3041174cc570674947084748374757480d24774653a0473c4e75773ba8fde739f2b3973927848738b1b16738408b3736f7e65736cfd00736c3eab7348088d
  | 7, 28 => 0x7c85f1297c770aec7c529ac97c3f68397c3376367c2e85b57c1ebfe47c0175567bfcc00e7beefede7bdce0307bdb22907ba2112c7b8ebac67b8cbbd17b8929eb7b8055d47b7c8fb07b6af9b17b6675ea7b41f0cd7b2c7ce27b21e2117b1dd25f7aebd1707ad358e67abe47b37aa33c1d7a8c37777a7a8aa97a6bd3b77a5716df7a54abd27a50426b7a42a7ca7a403fb57a372d217a2a5dbf7a1e93ab79f805e879d5350479b5a23179919d0f79913292797ccd6f797b37ee797a41607972fc6c79201753791a8997791876bb78f859d878b151a6789e7b0c7887c63578816219787481927862d68978473d1b784166e8782884277824bd0778204d0578103979
  | 7, 29 => 0x80998729808d6ce0807c89c68077f7198065e9508062e6c08061f032805199b4803de5b1803a6ab48033629c8032d812803070bd8015343d8001c55c7ffd68267fda735e7fa5a9827f9266597f821f9d7f7cb5047f5f04ea7f45c3837f3fea847f348d087f2e03877efbf2597ef9d6787eeda02d7ede64a67eb7f9e87e9ff64f7e9f37be7e960f687e7bea2b7e6fdc217e5eb0787e4c27237e2ed4767e151cff7e103b177df44e697de629e77de22fbb7ddb18c17dcdede77dcada5e7dc7732a7db8f8e07db75a1f7db5a8e77d7827e07d6e9ad67d66c07c7d541a817d4d4e7a7d42df457d1c28e07d0b4e037d0708367ca340437ca027e27c9f7e7c7c9e0aef
  | 7, 30 => 0x85437c808510a58d850b95fe84f45e8a84d6fa6084b7032484b1beab84b001d88498ca8e848ff2d184831b26845d48c084366cf78430e6bc8421ed898420218b841b710b8406f47e83bb53a483ae4b3c83a7f6e483a07057839ca32e8394a9d48369a80983669c6a834f6b1f8339f19c83376aa58315c7328308306483079e278305346e82e10d7782de378c82be229782b0af5c828c74e7828acbc68276ef4c826499e8826355ee823fe56f823efabb8236f38f821eccbf821b36cd8207285281f4712381f16c0381cce06b81af10cc819b4b08819ab9cc81691102815ee8dc8147aab08143339f813346f9812cbdc3810ceb77810ac0a18100a06180e5759f
  | 7, 31 => 0x89482fdb89284873891c2945891a677e89148cd38901afb588d6051288cd9d7788ac191588a9727788a614e588a4e8f288a143d88899b443888b0dc68869664f8856635b88522a64883fe3fe8838fbc3882c96a28820d2418820bb49880549f087fd75db87f2185f87eb04ca87e5a18a87d4a50f87cc9f0787c1d56d87ba31dd876a24e687693cd5874a584a87465dba874437ca87276c6e870c485c86dc7d5786dad20986c6997186bda16086b04cff86a4ae53869ca762868c39b5864f9c18864ebeb88649d18c86461287864345b3863b1f63862b746785f11fe385f0e40385d2ecfa85cf5b4385c3ded685aed53985721f6a85539e728550cccd8544060d
  | 7, 32 => 0x8d7d71178d7869e68d4289378d0a84aa8ceba3478ce4dcad8cdc88ac8cd297818ccad26d8cb915e18c839dfd8c74d8708c3afb688c39f18b8c35a4728c2c48f78be58ad68be3e6828bd6858c8bc200e88bbc70aa8ba736df8ba664528ba432de8b90331e8b6866ad8b5e0f9f8b55b5f88b4eeeb38b49d0598b4447808b3b80918b303a9c8b29558b8b226ac38afd29418afb4c068afa3b698af6f49c8af60acf8ae291308addff2e8ad5ef488ab3e5cf8a84df6c8a7d11458a7a9db88a70cca28a655e318a4bfbf78a1656d28a053d5f89f20af789eaf3ab89e7a54389dea0d689dd480289c21aea89c128fc89bf680789b668d3898e270d89753550894e9e1a
  | 7, 33 => 0x91f26bdb91f2313691ecb7d991ec9f6e91d7069f91d39d7891bebc9491b813ea91afeed591a36be2919d043e919894d3918e9dca918b0092918848ba9125b9c39118537990ed3fd690dca57990a0c47b906c05739064af8a9050c85e903b5a43902d42e690269b489026892b901c0636901bf6739007e3a19007b8408ff516208ff1b1598fcffd1f8fb58d9a8fb464b68fa4fd5f8fa4fb548f9f0b0e8f8c10978f6f7fe28f69047f8f63df1e8f4ddcde8f2f8aec8f1d5d518ee88d6a8ee822ed8ee001eb8ed88acd8e4b49138e46933e8e3d634f8e39c6d18e3270a98e29d7d78e0f90388dfa8a278de98ab48dd4e59e8da5d4788d9aff0d8d9af2608d842507
  | 7, 34 => 0x964c72dd96305e109607d66b95fefb6695cc8b0495c99a0d95c7433b95aa481a95965e4095780f709575de8b95522fc3954a07bc953b8997952d57ed95177ea494f6110d94ee460f94d8a18b94d4c4b194a95f5e949a1183949410e39492ddb2949013839481e9869475b1e394701f069466b5f3945c2a61943cf467941f7fc49413414f93e120c093db5acd93d647e993ce49b893a98caf93a3cb7a938d511f93713f05934f2dc49340ec70933d1cb1933b3f0593384e8a932b53ad930bf36e92fb6e8992e4a40692c1fb7a92c0135a92bd2e2e9277c3599268e2c592646ea39261bc7292610092925c5ae1924e3119923619c09234e509921a903591fc78bd
  | 7, 35 => 0x9a4707359a43ff869a3db8bf9a383b1e9a23b0e59a1b24f29a1aac199a030f4099e092e299ba47d099b2b20c999b8727998f34c6998841669972845b995d02aa995421089944d26b993a66329937be1a9933b1f7990e95b29905d4b79904fb0b98fd698698f5fe4c98dbb86e98c6cc9598aadf4f98a9b1a298a20661989b05a9987437cd986e80b79851b8fb984c11999845da0c983ab26b98267747981e5aa098155c8e980e822f97fafd0c97fa955c97eea95497e9fd5897d1d21e97b2375997a5bdff979e7853979e2e22979dc3ba9781008d976c8913974a5a399735be70973563649733ce0596fce5c696e177169694eff2967edfc89677bd2a965c9589
  | 7, 36 => 0x9f6c35d39f67cab99f5c29a69f2debc79ecc25ab9eb146729eadcef39eada8c49e8fb9389e878ede9e7b41be9e6f30de9e44abd49e3660239e33d4ec9e2a2b7f9e014e379df02fc19deb9d439dc5ba499daa7bcd9d5c02279d4e037f9d3f16bb9d168f169d14bd429cf995a19cee05e09ce503cd9cd5fbe69cc727419ca0fcac9c926e6c9c76c2089c6d66999c50d8e09c3918189c3145639c1d89cc9c14133a9c13384c9bf8bc329bea9eb89be75a369bd4a9df9ba8ca2e9ba3ae399b9a956b9b65def89b543ad39b2df4969b0132a19af9b9ce9af8ecd19af3a5179ae77c9a9ae6ce239acbf7249abbbe959ab8455a9a92ebb29a84bbe69a759f419a5e5fd5
  | 7, 37 => 0xa39e769ca39dd200a38ede08a37df0daa36095aea35f82eea35426d4a3427329a33be304a320a12aa2e3ac9ea2cbbdb7a2a80778a29eab14a28c8c66a28a69a4a2845a4ea26fa34ca26c1df5a269922ba25dcc52a251d24ba24f97f8a241a4fda21cebf3a2193e41a21667e8a207c741a1f2eaa6a1d1a3aea1b636a0a1b60c82a1a6cf88a1937491a18ed7a9a17d8c32a165b6a6a1607947a14a8c27a129dd9da120cac5a10eac17a0fe9350a0e8d574a0d7d65aa0cfbfc5a0b0d0eba0969f4da092415ea07c5f53a07a6a93a06e7d5ea06bbb55a06a0ba9a05bb1f0a04acc1ea03a73baa00a9e069fe1f76b9fbed9729fa831809fa66f5c9fa3366c9f9f4eb0
  | 7, 38 => 0xa7fb6463a7ee2317a7ed6f8ea7e70519a7db6d6fa7c6ddb5a7c13258a7b5d4dca7b3f797a7b0650ba7a02653a78a56b5a78974f5a77e4e1fa76cd643a765d7faa76199bca74f2cc8a737af33a73369e3a715035ca7132ca2a71206f8a7113061a6fefc75a6ea9da8a6e1f0eda6c92605a6bfa08da6b4cb06a6ae2eeea6877131a6768364a65d2ff9a63fddc9a6213dcda5f1ecc4a5daf213a5cf5342a5c5ac34a5ba3af2a5b35314a5a64e1fa58d834da57de989a57dc04fa50c7df5a50738fda4f94880a4f18a74a4d4300ea4b9a5c8a4b7b929a4b3125ca4759156a464d27fa4586718a455c670a454c8a8a43fb907a3b07871a3ac9cf3a3a6077da3a12717
  | 7, 39 => 0xab8e4396ab79d2ccab734163ab6e1e2fab65e7feab647f1bab641a42ab4e691bab4b75abab49c28aab460820ab1d5ce9ab08251eab00b1adaaf8b53caaf860f8aaf7e2b6aaed4e9baad24ca0aacf9ddaaacb7f58aaab18bdaaaad6c8aa9a1fd6aa707e80aa6cffdeaa6baa8baa631bb8aa452991aa3cee38aa3324b1aa19eb2ca9fe6fc9a9f95003a9f55f67a9c2e99ca9a87301a99b873ca99385afa97834fda974f4a6a9744f92a96366e5a95f2f90a9536d8da9188f98a91417a0a90b794ba8f44276a8e5f55fa8dc245ca8d17e70a8cc5a0fa89dd0c9a89dbdb6a88b9f08a87832e0a86f31f2a862bd1da84d6578a8255610a8177405a80ed22aa804ecf8
  | 7, 40 => 0xafce6728afcba01eafc692dbafc14a1bafb5e2bbafa5906fafa392a4af81c9c5af7e5c2daf6b9286af45cfc4af22a460af215a11af1ec88daf0b96e6af0a878baf0a1d0eaf009d22aeec9bcaaedbeef0aec582ffaebb9167ae75436cae57092fae49084eae45eeb5ae448bcfae43e66cae40f7faae16ce58ae12b621ae102bf4adf72673adf62d26adf473f8addc392fadda0e1badd378b9ad8db02ead5ff935ad444677ad2a5befad26a34dacfdeca1acf6fa26acf3c570acebc603acddb1dcaccfe86cacac968aac8550d0ac5efcdbac40f81cac2c1e29ac2bc6f6ac08d977ac0816faac08012babf7c5d0abe5a722abe218e6abc121e9abbbc2b9abad731d
  | 7, 41 => 0xb4267005b4265a72b4122ae2b40181b5b3fa7eaeb3f91853b3d6fdccb3bfa749b3785f25b35f22cfb3312499b32564c2b3129c5ab30c2abeb2f88354b2e664a6b2e24281b2e14a9ab2bc2bc8b2ab853ab2a00218b299699db28e24e8b28d8de2b28cc84eb2831dfdb275c1e6b274a0a9b27410a5b2703a2fb266180ab25e1b81b2069b61b2014d3bb1cdb263b1c54d15b176d427b165918ab15d9913b15bb1a1b15ac357b14fac8db128a3d7b1200722b10bd7a2b104e717b0e12fb9b0c810ccb0b6dc3db0ab9910b09a7092b06325f8b052e304b03f157db03e1077b03b1c5fb0316723b0264eefb01a54deb00cb81faffbc672aff323bbafebb45aafd4d19d
  | 7, 42 => 0xb8fa157bb8db4ad6b8d24840b8a946e6b893cf1fb87a7005b875c2d6b85f3f6eb82ebfcdb802dc33b7ea4c53b7e69520b7df6721b7da88b1b7d88107b7d3b0e4b7b577e4b791368db780781fb765a26ab749d50ab74191a1b7409f0cb731e415b72d6d7cb72bfc32b72283dbb71f4a81b718f6c8b6fa6d05b6f2a7d9b6eca848b6e2d1dcb6b24b4fb6af85aab6a0b6fdb66db2f5b651061fb645a547b63e8ff7b61d2facb61974efb5fbe2fdb5eaa020b5e1844eb5cc220bb5ca4c10b5c668b8b5b30e35b5ac1927b5902909b57f705cb557fa84b554a760b54a1540b53d433bb530cb42b52ab44db4c69b10b4bef9b9b4bd3eacb4ab7f69b4881007b457cd60
  | 7, 43 => 0xbd3a0726bd2dda18bd281e83bd16353ebce259d9bce14710bcafebb1bc92439cbc8cd216bc87dec5bc878051bc4e049dbc3f83edbc3b9256bc28f49abc1d1430bc148222bc0dd214bbf0f846bbecc5edbbe6e79bbbd7439fbbd22795bbbb2494bbb190d4bbb129c4bb60af6abb5318c6bb4d8a57bb35131dbb30094abb151e4fbb067030bafff6cfbad603c7bac1439dbabac4efbab76194ba905f61ba88c30aba6f44baba6ddb7aba606b29ba601c8cba5eb004ba47a138ba395bbeba35e8acb9f8020cb9f6f76eb9f0fb2cb9e25545b9dde73fb9dd9279b9d468fcb9cc0f4ab9ca7d3ab9a82248b9a5abf7b98369edb96663b4b954389eb94491b5b91f90c3
  | 7, 44 => 0xc124aa0ac10c93d2c10adb92c10593c9c1009540c0f7c5bac0f38e65c0b195f3c0aefa8cc0a7fd53c0a273d9c0947713c091b6e1c06ea26fc062bd7dc04cfbfbc03ddbb7c0250ef6bfea19b4bfe1c44dbfcdd77abfcbb853bfcadd86bfb0bb14bfa287cabf8fc338bf8928b0bf875770bf851e63bf7e8ccdbf67da2ebf653cc4bf1f539ebf11ad0dbf09e5eabeff635cbeee1fccbeec347ebec508c4bec23783bec1ae41beb019d9be9f9425be9f0fa5be7b6d3fbe672923be4929dbbe1213a2bdeace40bde3450cbdc5a021bdc416debdb9d175bdb59ca2bdaf6fa8bdae04d1bd9e2a49bd9d383fbd9047cbbd63b217bd603f2ebd5c98c4bd569d44bd472875
  | 7, 45 => 0xc686c8f2c673f56fc66f5ecac66c1ee5c6568818c64c00a3c63dd13cc60a97d6c609a241c5f87b2fc5d82793c5c2adb8c5be3d33c5b6146dc59c950cc53b428bc532c1fdc52e7816c4e571b1c4dfec6fc4bff0edc4b27af7c486896fc4828b8bc4815fa5c45b15b3c43bc065c436a6acc41dc497c4188427c4065911c3ab3cffc3827a75c380b1afc35bf766c34338f0c3291744c310384ac3101f35c3077362c2f087e7c2e0e040c2cd7e57c2b2f09cc298b593c27483e6c264e8a7c256a6c9c23da4f7c23ae89fc22b236ac211b753c1fd94bec1fb6626c1c7035ec1c5ae3cc1bf43c7c1b1df49c18ca6fbc16eae9ec1438dfbc13bbc25c12f7080c127140d
  | 7, 46 => 0xcb4f5e73cb418ca9cb349801cafebd09caf236cfcaf0ddcccaea07e8cae91139cae0f3d9cadd9f3ecac0bd15cac0bcf0cabe2c2bcab9c397caac0d7dca996e56ca9136ffca809efaca3cd449ca011952c9fb55f2c9f8ee7ac9e18a49c9d17411c9c932d0c9c45eccc9c03996c966dd57c928a34fc916f074c8f8b2c0c8dfe8c1c8d10e7ac8c43415c8964421c88f5f62c87d6749c8691d83c85f00d7c85a7903c856047ec85246a6c8253dc6c81e2380c8144c74c813de98c8084020c7e9128dc7e4a317c7b58e37c7b53989c791c312c7878290c77fb61dc766568bc7587c2dc6f6232cc6e6c56bc6bff3cfc6b55f67c6a7decdc69ee660c69e7be3c691b632
  | 7, 47 => 0xcf8a526acf7f2372cf73c5f6cf56e6abcf34abfecf333c9acf2aecf3cf229743cf1ee104cf0d3626cee27a34cedefb63ced54856ced40b9ccea183a0ce9697dfce90fb77ce846d20ce6c81c8ce4aed5fce43ae61ce32f271ce32d222ce317d5ace25334bce1ce070cdfeaeb3cdfe4436cdd100f8cdc0dc97cda0eb26cd796504cd6d5593cd6cfe2dcd543977cd4016e2cd2585cccd22a49acd18a10acd083060ccf7e195cce0ba88ccc589d6ccc52a17ccafb531cca752fccca69450cc804884cc7a28d9cc77ceafcc5cc0d2cc51631ccc4e89a5cc42fc48cc32a41fcc2a050dcc1fd388cbfa07ddcbd93480cbacd557cb916788cb843643cb5c48ffcb5012d4
  | 7, 48 => 0xd39eec29d38539cdd367c88fd35d4250d3592efbd3571d07d34aeb11d342b7c3d33a7929d338bdb8d31bfa10d30500dbd2e61f18d2d4b27bd2d200f6d2d169f7d2b04a79d2a58e3ad2936f8cd281ea23d25d8c25d24ce525d24a03a1d21b65e2d1f61820d1f4f67fd1efac84d1e5404bd1e29601d1cce4d6d1c97d5ad1bac628d1a55699d1a120ddd1a0d865d19e99b9d18613e3d16ca0bed14ce07ad1195ad0d10ff778d10c1a82d0fd2396d0e014cfd0d31777d0c997ced0b87089d0b79fc5d0aa9ba2d0975b19d074ce2bd06fa9abd04a8bf1d049b8c8d037e5f0d00edbc6d008a737d001d7cacfd785f5cfd421abcfd0749ccfc0ca30cf9b93fdcf96ebf8
  | 7, 49 => 0xd6e2b88bd6d828a2d6c72cb0d6bc6be0d6b7954cd697a97cd696775cd6827ea1d66ede3dd6659f56d6631d43d61a4d78d60f6057d60e0d7ed60dee68d5fe0fffd5fbe00cd5e8a824d5c6ed83d5bf975bd5b4ced5d5a576d8d59cac0ed598dff9d594f5cbd5934faad58130fcd57f7a4cd5791cf1d56ea60ed558a97bd5565b60d555b7f7d533aff5d5220327d519df72d4f171c4d4f0f799d4e7b833d4e7b2afd4e60e6fd4dfb9a3d4ab66d0d4a7688bd48df65fd4767f3fd475a5e5d45ca7e0d44957abd430d163d42e0e53d41a74ead40806fed4073597d4050714d4024c64d3fcff7dd3e6f896d3df7f59d3d3e2c2d3cb818cd3c51035d3ac0cbad3a8e0f7
  | 7, 50 => 0xdb33ab15db02e79fdaef14cddacc6cb4dabcacbbdab2ba58daa4971fda89a668da894ae3da803c01da61dd2cda58f74bda50817dda4f6143da4931d4da39b1c2da2a499cda02c7f1d9bfdfe5d9a61628d9a14ef6d99c40dfd993629dd967f682d95c3b61d95b6233d957ae55d94d87e5d94804e8d93d87e6d93b6937d8f5ced4d8ed43cdd8d7a20ad8c85780d8be7f82d8bca61ed8b7b395d8ac13ecd8a9c1e2d85c64d4d825c4b2d823951fd80e38fad7f2cde0d7f0a032d7e15ad0d7c12904d7ad4458d7806269d77e4e07d7668873d755da3cd7479962d73f0427d734ab98d72bce58d71e836ad71bb645d719f753d71460e3d7048b01d6faaff1d6f28fdc
  | 7, 51 => 0xdfe06ae1dfdf702fdfdcb5a4dfd4f29fdfb96348dfa83d6ddf9bd708df8a058cdf739b43df6ad04adf628fb4df4a7a8ddf138139dee4c313deba2771de9976eade7f0b8bde7d5890de709598de62cc22de56404cde510c9cde50ece8de4dbcd2de490a0fde41b497de2d6931de1ab4d7ddf6c266ddd97f6fddc760c1ddb7214eddab454add926bb2dd8cd8e7dd66dc5bdd6356c7dd4c907edd2adc35dd076004dcf65b6edcc2d6ebdcb6f972dca985b1dc990143dc8e32f7dc885626dc56894adc53f17ddc508e93dc335610dc20ac21dc183372dc15be7adc157062dc03037edbc31d8bdbc0f0fcdba4c9b0db999c9adb94eee6db8537eadb6c9bdcdb372c06
  | 7, 52 => 0xe4844c2be46fd774e45d47dfe458c67ce44ce475e41a242ee414a759e40ed606e3f2ae56e3efa859e3dc344fe3d29803e3b93d05e3b83e5ce3990d74e398d376e38d9811e389c27de348efe9e3412cc1e33cf692e32e2bb4e32ad7e4e2fab28ee2e7c851e2e75c7ce2dcb27ae2d3a5bce2d1c9bae2d0f16ee2c9b3a7e2ba2073e2a94d28e2a82170e2a3a791e29554c5e283c095e27552aee221226ae2199ef9e1f74cd8e1d8c22ce1b55813e198f737e17cfb70e1785573e146d760e1412719e1340614e12ddecce0dc51f5e0db269ee0bfa32fe0addcd6e0864788e0750ed4e068b406e0666700e0549dcbe0528bf0e043c6e3e00d26c1dffb16f0dff5649c
  | 7, 53 => 0xe939b56ee935373ae927ca3ce9231e99e9060583e8f3d50ae8e77ad7e8e13f4fe8b2556ce8a202a5e89acd90e851780de8384e7ee80b65fce7f71fe2e7f1941ae7deeac6e7d6a0e5e7c060b3e7bd6f55e79dfa21e7705d18e76c92fde75e6341e75621b1e749b073e73af1a6e738178ee72b167be7253829e71705cde70699a9e6faec4de6ef7a52e6e489dbe6d3c175e6ce8c2de6cd35a2e6c7ab20e6b6f618e67be0c3e664ba9fe64eaf5de63dd496e63703a6e626c786e5ff52e7e5f81236e5e8b48ee5d30d51e5888bf5e57096d1e5589c89e53549fbe5325c74e53126b1e50cd6afe4e8984ce4d6fbb7e4c24696e4c12274e4b92357e4966ad9e48f5f95
  | 7, 54 => 0xecf6989eeceb1d3becdc5d87ecc5cb2aecbb0ab4ec99ef6dec91d1aaec87d0bfec7cce0aec7800eaec519efdec4cabf8ec4191a9ec38359dec31def3ec20b13cec180b64ebfeca63ebfa3cc0ebf106b5ebde244cebb6ea70eba52384eb9e1ad9eb9e1840eb9304d6eb8f5511eb576e8feb406b8feb37fe48eb2df816eb222eefeb2014dbeb093577eaec1653eae6ea5dead47602eaa5f6f1ea9a6fcaea8706daea843f78ea698b8eea6043fdea5d0618ea31a50cea2ee938ea2a6b8dea21ae40ea036fe4e9f1eafae9eb6b25e9e08265e9c5a1ace9c4d5cfe9a6a013e996270de98bb91ae9840b59e97f9331e9799f20e95e1494e95bf76fe94bd022e93d90ec
  | 7, 55 => 0xf0197ddbf015cc17eff20803efd8f629efbef722efb0ea66efa703a7ef9aeee1ef95be8def956c91ef7db586ef746709ef72749bef4940c7ef488b4cef366c9eef2545deef19bf5fef015542eef07f60eedfda63eecbebeaeec4f473ee9542c7ee91d2c2ee8c5e67ee894606ee35adf1ee33f0d4ee21a2b8ee16be6bee12c54dee0e2995ee091011ee07bedcedfe44b3edfb96caedf34286edebcf4cedde780dedc45974edc224d2ed929b2bed8629efed8311e1ed75d9f5ed717529ed6818c5ed55fa17ed436f29ed433b74ed41d782ed34212bed2d3eceed26731fed1c0faeed127202ed105b43ed09f100ed07d4aded06602fed03d35fecfead04ecfc3b00
  | 7, 56 => 0xf474fd27f41c0488f4168d58f3f65f4df3efb15ff3ea6d26f3e6b4a2f3db11d9f3d61ba2f3d596a5f3a8a818f3a1c7bcf39fce9cf399338af396896af3865b77f383c215f37209e4f367d1f7f32da28df30d830ef30990fef3087430f2fcb59ff2ef55a0f2d6ebbff2ce76d1f2bdc7aff257469bf245a6a0f21bf636f21939acf217ee22f1ff12b7f1ee3dd6f1ed4b33f1e60876f1dd36eef1ce1097f1b9ad5af1b3849bf1af66a1f1aa4a0df19722e4f195bf85f18e4e24f165d328f147f2cff1448c39f12742a7f1260796f1167821f0f73096f0e4d49bf0be3d76f0ba83bff0b9eb6ff0ad96f3f0aa32a9f08f38a7f07e8afdf0799319f065cdd6f047ce9c
  | 7, 57 => 0xf8c23d46f8bf77a1f8bb3084f8b97696f8ab1084f896582af860f528f855973ef84aa17ff82f30abf82e5cddf82966e6f821a1bdf81aa65df80abc96f8021a24f7f55be7f7f33085f7dd5dcff7ca2db7f7a8b911f78e65b6f788e2e1f7813a1af7717167f768559bf75bf337f75b3d8ef730a2d6f7273050f708134df6f8e745f6f4507cf6d72280f6d2d1aff6b5bc52f6b4fa10f6991ffcf68e4a3df66b780df6597dd5f65743f7f6452549f644d5bcf60c94a5f5ece40cf5e7bc4bf573e595f560fd0ff55b511cf54c8b6bf5471d38f5373f08f51d9466f517e2e5f4de17fcf4b59057f4b303e2f4b2526cf4a1f9dcf497a006f48e01d5f48492a0f4782ca3
  | 7, 58 => 0xfdccdb51fdb34b4efda28674fd9d02e8fd90ee05fd676c26fd3ce5b2fd2d65a4fd2050c6fd03f230fcd7b509fccb74fdfcb782c5fcb37a38fcaa473ffc7614e9fc700e83fc4f964efc3eb1b8fc37fc8cfc2b8bc8fc02cecffbf76859fbcc8b3cfbc1bc8dfbb66340fbafb367fb9d539afb9c1d90fb88fb78fb668744fb564cfffb2f82bafb2e4632fb26bad0fb1b61d4fb10d8c8fb0a0772faa86ed7fa7c2726fa708855fa6a1de0fa2fd5f9fa2b1dc8fa12ce2afa0187f4f9ffdd1ff9f27b18f9ef8a24f9ee6814f9b38880f9986142f98a212ef983ac7ef983276ef96ef36bf96395eff9554771f9552142f94ab239f93275d2f91c22e6f8c8dedef8c4e5c0
  | 7, 59 => 0xffff0634ffe99237ffc58e99ffb3f673ffa3ee39ff9de4daff89b8c6ff86098aff837588ff73a40eff635442ff3d1588ff17c595fef815ebfef77c56fed227d0fea35548fe7e7e7afe770e46fe69f639fe5df694fe541571fe365f61fe35e288fe24198cfe1584a5fe03d2ecfdfcb7e4fde87715fde21811
  | 8, 0 => 0x13ec0a33133606d912d88d1712b53745128177ed126f593f126ac74e11c9fc59118cffeb116093e11106cdc710eee49c10dfc44d108a8de8106602d21026e8da101b3e7b0fff73020f970d4b0f52f7e70eccb7400eb2ba8a0de1f81f0db3a33c0d4c5b2b0d359d660d2e3d660cda57470cc838990c11c00d0c041eab0b5e54bb0b15b6280b0770120a5133e10a4a180909c8d28f093db6800907828d08cb2a3508692cc30801277907a3890607852a5a075d3abb07540f0806d33f7406940e5505c078cc05a02dba0544cdf604be9b5d0499b2c1041be4ce0406a80e03e57276020fff7e01dd076b01c0cf2f01b8a8df01737d880132a60a009cec3f002f4827
  | 8, 1 => 0x248902c7236bac932358f6eb2331811322f2b39022ccb6442290b61e2238b79e21f40ce021d460ea21b4474221a9023c2136416c204508b51fd5f0941f2e01ed1ebffca51d42c60e1d2459041d0c61251c91f0b51c8d2d2f1b9b06e31b96e8611b54b30e1b36540e1ae554351ad3e37a1a52295d1a51558f1a3039c41a1563af19edd2a919ce3c5219b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be1844b0bd180f157b1804d3f117c028151773f9151742223f172f574316c885cc167ebc1d167506e1159b56a61568bc1b14f312d414c25be714b7efae147be17a147805fc147387c814445611141f8fdd140ddc32
  | 8, 2 => 0x3a9cdd1a3a4a87f9398f9d1e3889bf72387f886f3860df7e380b1a5e37fc88ca37a1d1e4376a4f6936fa74a836cd5a4a36aa157735db239335a833393551f27834e3ed3034d1c21a33ac494933833edf3354954533513a6032db8bcc32c96d1e326fbc013265f7993263f9b8315f0dca30797d6f3044248c303ac8283028a97a30161e8c2ff1212a2f1583e82ee5f83b2eaeae152ea7d59d2cf45da32cd93b1d2c9d909e2c8995d12c33b3742b7a0cc62b3ed3972b384c952b180f542aa950482a9cb8fe2a5066c52a430c7b2a339e292990644b2974afef292c0d972900b4f728a5bcb4285b3b5827a4a97827928aca26c74c062563fe1924f1d90e24ba3ed6
  | 8, 3 => 0x4d2e4be94cfebf194c8d80f44c6125d84c50a0f34be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc54a0c99e049e5240849c137dd497bcdb24937a4af48be36e948a30f48479295b94749554c46d9577146cd9c50463a0f1745c57163455fb1d04541e848452bb7f644aae86244333198440fed9243fdcee443ee7c4343cfd02243cb0728438a0115434d744141a234a6417604ab41403734412582f0409e34a440300473400015073ff1a89f3fe16c1f3fd89f2f3fd242ec3fc0243e3f643da43f521ef63f1911403d9cd9ed3d41059b3ce7d84a3cc117773ca49d893c79d3023c5cd0913c05e1c63b9517d93b8c25f93b6b92a33aefec36
  | 8, 4 => 0x611f665760f5b64260a45f3260965ffb604bbc7e60364b425ebd6c475e4f53365e471a635e0ed8325daaf8da5c6c86d75c5597f65bf8a09c5bc1505f5b8a9b545b7badac5b5cf9ab5ab5abb15a44828159bf3e13595fd07059428c4e58bcfd2358652e3d57c4634856b13491567057c4563a36375619d07f55e7a0d65514da2a54bb11625400b90d53fc1e2653e9ff7853d9ee5053d9433553ad13b65370575c5325690852d41b9452b2351451bfab7251a2f1b55123e0195111b38450d632f750c1bb7d50ba5f8b50a840dd509f8ca35036a9804f85907a4f5d08d54f4e6d214f1c75a54f01e97c4ed13bb34e828a574e2dd3f54def43ed4dcff4e94d476b1d
  | 8, 5 => 0x712a2db970821968706ffaba705b213270519bba70227bd6700149d46ff5e9676fef2b266f36b6b86f1f7e7a6f014b916ee55b736ea16f056e85fdac6d97aec66d42739e6d16df326ce0bd3b6cd46e566cb455396c615d286c3774eb6bf5ec266bf2d3266bee9c076be3cd786be357526b567fa56b3d020a6a75398c6a3c8bb96a314b076a20792e6a0e5a8069999003699447e769904ec96940e6c4690b818468f8c50e68c0c4f06874221a685bd80f67a3692b679e3ab8679b211f6640f86d6601c8f46580f960655e0be1655be55d6502a58764ede01564d6e24c64bb1a6864a0a815644d152063e020e463ce0236636f1d9662a89ff7615096cd61318505
  | 8, 6 => 0x84135e958402ce3784013fe783b31a7d836a9b7e8319913682fc9636824f20f681a2fbbd817a7030816c4ed881691102814773118128f3f38124f5e780d4e88780d29a3980067e947f2d59fd7ed5e67c7e2a903d7dd7bdf57dd6920f7db0481d7d57e2b57b901b097b4367897ac3e1087ac297f57ab727867a98c0657a5bb7ea7a5ac6337a076bf279fc07f679930e217985c097797a416079200ff078e4f5a278d7caf178ba6f2e76e1ad9c76cf8eee76abcfae7673e45e7663a7c676518918764401fc75a337077584e273752759ff749a204b742c1b037414985b740279ad73f742fa739f2b3973793d24724ff73c71e9018971cfa26f71801e447134998b
  | 8, 7 => 0x960bbbd995feb81b95f9626495cb9afe95b97c5095a70165959b5dd2958aec45956af0e49542aab194ea2150948431fc9479d4429452b81d938d511f93080b4c92e1305c92ace0bf928a05769242763791ffdd07915051969145d29c90943691903af60b902d5b0c900cc7b68faa1b9f8f95124e8ed4acb68ea1b5b78e3118c78dcbb1a98dbf9f568d29a2818cac4f718ca877188c8fab938c5ba5cf8c27a7848bfac0a48be8a1f68b9a7c8c8b4b4a8a8b3625d88ac1d3288969c355895dd9a18910560288c8f86088c3fb8588ac19158889de6888626890881c49d687a846248726336286bb27768646d6de861a5c8185a3bc0f85823cea857f377784362643
  | 8, 8 => 0xa61c3eeda5ef21d7a5dd0329a5c5513da57263d1a558841ea553fccda54e664ba549f6c7a52b97c7a4c9dd97a4c92733a45e67e1a451de4ea3efa234a3dc3944a3d3d878a304b735a184c90da156df12a0bdc985a08ce91fa07a6a93a05bcc13a05927dda039bc45a022680c9f9b20929f36c9de9ee8568d9eadcef39e86591b9df24a1a9deb9d439de491ff9ddb52d89dd97e959d717a869cf9c3bc9c6b500d9c4dfd449c31e4e49c26fc249bed4a379bca85189b6ed1639b4c7f429b2df4969a8d182a9a7af97c99661cd8992a250998fd6fd798a7fe439839f57d97eea95497b3be8397a2ad88979476b89790a9e0977c745d97181da996bc0ec5964fc4fc
  | 8, 9 => 0xb981579cb978175fb96af156b93140c9b9046fc8b8db3bf4b800f691b7b328feb7acf0edb7794bf6b750509fb6b375dab682980eb5611d4db535655eb51da5ecb49043bcb41a71fab3ef6d88b3c7f7b0b399a266b35ff266b3439a7eb1f1f8aeb1846315b1838f47b0e39820b0bd8805b0b06ff8afee5266afe37ca7af7aafbbae6ff2a8ae5dd3faae08364cadb8d1c0ac719787aba98afbab858806ab7128a0ab2b8525ab08b705aaea7c7eaabb0592aa6baa8ba99d0106a9536d8da92e1f67a91c00b9a906a98fa8fc3611a8f48ae1a8dc75baa89dbdb6a88b9f08a87a7848a8211e54a7e190d1a7de7870a7787976a6cb0c5fa6bea662a65d0717a643b4c5
  | 8, 10 => 0xcdc8ba32cd578ecfcc3ce3decb78c448cb5da1a9cad7f953ca965058ca94fea2ca93785dca5896e9ca3cd449c9ad816cc972257ac92fe007c9123a57c90dcec6c88323f1c87c4895c7fd48dcc7abb727c77d5d96c76b3ee8c6457565c638f60bc58557c3c5825014c5742e9cc5547d17c52d073fc4c41b66c492f2f4c33bcbb0c3101f35c2157f87c1ad5ec7c18ac36bc169a7a0c165d7e1c0c29e03c09467eac08ae272c088584ac026c9e4c016ba9bbfeb7902bfd6d0e9bfb0bb14bf75efa6bec508c4bec1ae41beaf8f93be769f18bdb79b24bd541193bd4946fdbd15572dbcfd0d22bc41653bbb553d6fbab4727aba7a062eba2b822dba11faf3b9fc0058
  | 8, 11 => 0xddce86eeddb2f137ddae2572dd659b15dd44ebefdd039da3dcf66048dc9be9a1dc06615adbe0235adb7c6105db4ac3addb0d61cedae80bf1dae1e332dabcacbbdab6ff36da067d68d9e2caf7d963f390d916e5cfd80e38fad7cf11d9d7c3a15ed7a6873cd6fa1347d6a4388cd69e5019d696775cd68458aed676da41d6494dafd6363344d60dee68d5e9694bd5e8a824d58f793dd533aff5d4d1d63dd42445edd4034cd6d3f99519d3f12e28d3bfef39d3ba0645d35f5289d358ca24d2c7c583d2b37aa2d277431ed271ba71d2517d30d23eabb7d0bc3a17cff609b7cf931936cf7791e2cf54f589ced40b9cceb7c1d8ce904c00ce16f6e3cdef810bcddc3d11
  | 8, 12 => 0xf1de1c4af1dd36eef1dccc71f198da04f179c596f0715766f071128bf029aa86eee28738ee18b783edbd194fed6973f8ed070007ece124ddeccf062fecc677f9ec9f0221ec663512ec4ae460ec31def3ec01c0ebebed4b1aeb7d2b56eb6b0ca8eb5bd121eb2014dbeb0c2808eace13c6eac36ef1eaa4dc92ea5d0618ea483678ea36d74ae9f6ba3be9e3dfc4e9877a69e95ac8b5e9430aa7e8f3ed30e892c0b4e78c552be72b167be6c3db03e64eaf5de59e6d1ae5685c65e5563db7e4ee680be45de151e4386609e3a3bb46e3412cc1e337d007e286305de260d469e2182b15e1f09bdde1edd638e0fcdae2e0b0bd65e042b81de03fa7b4de2570bcddf5fcc6
  | 8, 13 => 0xfffdfc59ff89d50dff257e59ff123350fee73185feceb7ccfe87aae0fe09dc14fdf7bd66fda7dea2fd95bff4fd1304b1fcc46471fc4e4806fc453af5fbadfa39fb8cf931fb25dc2ffb1f7172fabd7400fab21684fa1398e4f9d0f0ddf8d1a3fdf8437cc5f8037aa5f7a272fef6b22f67f6b00b97f6a010b9f63e7977f5f81425f5b49804f57b24d7f4ed8e48f4da989ff4c886ecf4b6683ef4643038f452118af3c7c4c5f3898ba0f36e4cfcf2f38a17f2bcd50cf29bf981f2084b3a
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034e5f2c308dc21e8aed43a869fc708d5a6c68acfd0c0a94172c02871deb40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff74dcf06ac44efaef6448b58423d084ce73ba4536017a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2880440a0026406048c00002aa120118200000420c5202000004000440400000100188040084a18031818019400806303eca180b21a8009d068410490013a0d08207200000000080a2020012a8600c6009900806049000008480c071818000005006204001826000c6060000055008810b80d102072000000014402201000002081c4040000806048c0c000008205101264020180e4004a9b28000c800000180e048c0c000012a031037650c0590d403002b00100c60600001090388100000180051012550d43006400
  | 1 => 0x4a9826000c8005c06881049000006a02c209818001a10412303001020302460600000c532080800000820110100000048412024aa028000c8009d06945431000002c004091818000031402202000000001c203d82540201900000000200510100000000000060000082982404000001231480800c4a1803181800000080e20200000000000120001816424c0c000c8a801181a741a154c0400000040b082607954250003900c000010005101000000000a1024e80c070248000000000000008002a102011818008100806303
  | 2 => 0x342081c6069d6500201900000000a240101000810180e3034c9b20b0828000025402018c01ba4c82c20a000001a154c03034c9a80b0828000026500018c0c3a2c02c40a00000d9400063030000000000010004350c018c0c0000000010810000000000005000000501c4049900816105000004082c20981a741a1550040000000628144040026406008c00000d0aa8018180000144c0202000b00101c6060005109018c10000100c071818010940006303001b20b082606000009100880bb26002c60a018010901812303
  | 3 => 0x346aa00606002550d018c00000000006080801154240e303002128601c6060000000000028002a98a8018180000000c5102000b20a01c60600000410488000000000070810000000002101001326000c6060000000000013b26002c60a000001a5150c303002120b0826060000010018814000302c4098180000304c02028e9320b0828000062501018c0c0000000070828010140006303000006298040400000c8028808000018a07101000000484120700000649904040000105320808002a212011818010900806303
  | 4 => 0x2420c0043016434c0c000000040081000000488020200000010244060010402038c0c000001c09100000000000a105000000000001e0025500018c00004ca0007180000810080e3030000084804408000000030041000c2a180718180000000061060000068882404002040e048c0c00849a820981800990180e300000000000001a001040e048c00000d10209181800000000000e000008080c4060063509018c0c006c0820918180189404c530300000000082020000000008410000000000000800000000000c
  | 5 => 0x1c0b212606000180e048c0000001024010100000018122000032a8498a6060041416104c0c00000000108280000000c010100000030244060026500018c00000d08209180001190500e3030000040a1840000000003204080040a2a629818000000000003000000010a20c0063509430c0c00c29a8409800000000041101000346a082606000000201880c006282c20981800000000a10600000000142020036041048c00000000007082001582050530000000000000160045416104c0c00629a8209818018c45441300
  | 6 => 0x1026a082606000008104880000001a8029018000000806200001826000c60000254c0018c00000102c8498180000000c1102001b02080460600000c5200808004ca280718180105058813030020a6a0826060061549430c00004098a0918180058058813000018a6a0826000031416204c0c000000020881001094540e303002b04098a600000010900880c004c82c20980001894300e303000b00101c60000000001044100080a00071818018535500303000000101c40000164c0038c00008a9a820981800002400e202
  | 7 => 0x4080c406000004100880c00c2a1807180000550080e30300000028244060010481038c0c000000c0110000185425003030000084182404000010c008800002ca2807181800d910402303000000b0824060020406048c00000000003082000552040e303002180b2126060065041038c0000c2a1209181801894040e3030000084980408000004103880c00c29a820981800004350c2000000001024400000010001880c000d1aa8018000081038123000029a0b212606000011430480000001a8209018009530406300
  | 8 => 0x1aa848826060061481048c00000000003080801094000e3030018a40882606001040e048c0c00002000710180109350123030000407024600003154c414c0c000c82c84981800990500e303000000021a214005354c424c0c0000100071010000005909204002320a01c600004240e048c0c000d292861818001a2040e303001326001c60600068d4104c0000ca08207181800d9104123030000048082404006114d424c0c000000407101801154500e3030030aa62126060043016434c00000d0aa80180001951040e303
  | 9 => 0x1c20c0000000018414004080c0718000000244c0202001326001c600004140e048c0c004082c209800018d525013030018a070246060026416314c00004aa02031800018c45441303001aa6a082606000010931480800c6a128018180000105092040030a848826060010509038c0c004a98a60181800002040e203001800b18260600164c0038c0c0000228071000018d4140e303001b20b0826000061495300c00006a82c20981800594000e3030028a0b1026000063509048c0c000100c09180001854350c303
  | 10 => 0x2a0044060010416424c0c000102c2098000119514813030003440824600000000500880c0000000408810004153509303000000301c4060041514314c0c000d12a80180001091040e3030000000000000000014540080c008002c84981800d9155003030030aa4a186060042505038c0c008498a0718180099300063000030a6088260600304c5300c0c002a98a601818008135041300000008a0824000065509304c0c000002a09100000d8514813030000003004406000010143080000408820718180000000d110a
  | 11 => 0x30a609806060035016104c0000c4a18031800011931412303002b220a126060031490038c0800caa00071818000203812303000006001c4060006949404c0c00c4a180718000105059093030029262a186060061509008c0c006282c849818000003812203001022a81c6060026500038c0c00828820718180000424c12040018a2081c60600204d5104c0c004098a01181801453150c3030000062a184060036041008c00008c88207181800000008010500000a298040600424c5430c0c000100c07180000150500e303
  | 12 => 0x408044060065500038c00000018a601018005905909303000000018a2180041402038c0c000029a84902000d91040e3030018a0101c60600424c5400c0c00a2a82849818000030006203000008a18a400000001641480c008498a091818018d42402303000008680c4060036500018c0000ca0040318000006058813000021a8600c600000000030040800c29020118000000404c520200000a018a4060042515314c0c006ca8a409818000035005200000344081c6000005414038c000084804071818018131402303
  | 13 => 0x1aa62a0060600614d4104c00008698a86181801014000e300001aa080146040006855300c000020804071800000005909203000008602440000000d4048800004ca806298180041500c5303000aa2081c6060026414038c0000a6a8284981800c553105300003128a18a6060031509104c0c00c2902071818001a5250c300001800b1826000031441048c0c000021203101800000590c203002128a18a6060010481038c00000d28a409800011935441303000008600c400006150d104c0c006a9a82098000000058c5203
  | 14 => 0x30a8481c6060010416204c0000849aa209818010931402303000000a01c4060006895300c000040a0a071818011551481303001026281c6060020402018c0000caa1220981801154500e300001aa6a10260000464d5204c0c0062804091818001a1040e3000030aa4a0260600001454308000040804071800019431402303001320b20a60000464c5008c0c00002120310200180535093030012a62a006060016500038c00000d28a861800000010480202002028000c60000344c5028c08006a902209818000000041105
  | 15 => 0x6a882400000005503880c00001020910180000254c0203000000010220c000008110480c0000000800800000020406200000004a9804000000000300400000020a091018014505909303001b0a29026000063509038c0c00c290207180000411540e3030020262a0060600000d510480c000008286100000c53440a302000826280460600000c101880c00c2a128618180185255003000030a408246060063141414c0c002c82807180000005250c2000000000192204000010c01880c002c9a8091818005935002303
  | 16 => 0x2aa0040000000d4008800000020a0910000000434c12030000020a124060000101038800000021262901800000500e200000008498240600000d404880c00000aa8010180000104812000000020824406000011510480c0000102869000000035500200000006aa004060000095400800000028a8610180000000121030000040882400000010140080c000000009082000001040e200000000b102400000010d43080c000021a0110180000154c0203000006881440400000d400880c000012a031000000051509203
  | 17 => 0x8298a40000000c104880c000018a071000000000006103000008a81c406000010c03880000000220510100000104812030000084882406000010903880c000029286101800005310920300000409824000000101018800000021a0110000000154c0200000008a01c40600000c130080c000020a071018000005881203000004aa004060000115314800000021209101800000010c100000008a98a40600000001044000000000848820000000002103000008681c40600000d41048000000000090800000042505203
  | 18 => 0x80a0040000000d420480000002000710000000204c120300000a0a1240600000c9008808000018a2090180000104c120300000a6a12406000000043040c00001020710100000000c1106000004081c4000000041008800000002a07101800004140e200000008601c40600000c90288080000000010830000052501203000000b21a406000010531480c000000080081800004544120000000a29024000000006038800000018a071018000041402203000000b0824000000115204800000020a209018000042500203
  | 19 => 0x86882406000008143480c00001822090180000204c5203000000b21a400000001631480000001800310000000414c12030000040804400000010103880c00001820910000000314c1203000008a81c40000000c003880000002128690180000454812030000048004404000000020440c000018a0910180000304022000000062902404000010001880000000a80110000000304c02000000000082206000010d04880c000018a0910000000314022030000086824400000010943080c000022a60900000000540e200
  | 20 => 0xa0a0a40600000c9038808000002c6090180000000c1100000008a18a40600000d5204800000028a60901800000010510000000209924040000000028410000018a8010180000204c52000000040a0a4060000016414800000008260900000001540e2000000020a1a406000011530480c0000182071018000000041106000006a90240600000c100880c000018203100000005148120300000a2a1a40600000d00288080000182071000000031441200000008098a40600000c10288080000082869000000053105203
  | 21 => 0x18a200000000040440c000000080880000000000e100000000000c200000014c41480000001020510100000000c11030000009192404000000003840c0000000628820000043505203000008698a4060000091104808000000086880000001048120200000828044000000000034418000021a6090000000535052030000040a0a4000000016304800000021a031000000032481202000008681c400000014131480c000020a2090000000314022000000062992404000000000840000001020110100000000c0103
  | 22 => 0x1051030000000212206000000020440000000008688180000000c5103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x300203813048120300c0300e0441003c0e0340c0300b02809014080140501c060140400c0200400
  | 5, 1 => 0xb40c0b02b0a80e06c290a0270982509023088210800e07c1e0741c06c1a0641805c160380e05414
  | 5, 2 => 0xf80c0303d0f03b0743a02c230e4380300c0081003837074360d4340380c0cc320c40e0c02f0b81e
  | 5, 3 => 0xcc32074320c84a0380c03049058480e42211c461140e1104308842104050cc1e068400383f0301f
  | 5, 4 => 0x504b0b0541441a14c520300c14450018050e80c0102f13c390500c0a40e0384e134051303912c0c
  | 5, 5 => 0x16c0c0205a0fc1d0d40c028051640c160320e80e030570300c0302307c1e0e40c14c5606c0c1540e
  | 5, 6 => 0x684e088420cc341086619438190140500c18c0c08c1f128620b81b1841b1800517c4c178141745c
  | 5, 7 => 0x7c140746b0686a0a8330e41d1a4071943400062098020180e1a05a068120b0260140c014670784e
  | 5, 8 => 0xd01e054410301d0f0080205103003074410b05e1441a0ec6e16c6d030120301a0300e038091b057
  | 5, 9 => 0x30700580e0d01b0dc0e0cc14030220380e0740c18c340080c1283e030281bc0c07c220380c0382c
  | 5, 10 => 0xd80c1cc051c80e030040cc5101471
  | 6, 0 => 0xf0862041e214092100e20c63208812000c1447f1e8721f87d1f0330907b1e8791e0771d8751d074
  | 6, 1 => 0x26097258950509416825204930142224891240660ac8f1d0502388d14c332308b0b88a0388922087
  | 6, 2 => 0x2905328c48090a228478214a027c7c1447b2789d0cc510cc51038220649b270981249b2689920075
  | 6, 3 => 0x2d4b40ccb32c883088b1294b02bcae2b4ac2ac7d1d0812a888108a92a07a1e851014a72988b29433
  | 6, 4 => 0x240c11d0741d0720e8c0030bf1f8242f8b91c87614cbd220942f0332ecba2e4b81bcb72d89108009
  | 6, 5 => 0x27c820300c0cc8232882338a53341e31ccc284cb3287232478320c7204c628c74314c430c9e140c2
  | 6, 6 => 0x35c68324d6220d50d0b81d0723503907cb40ccb214c22078d3348d12dc8d090d01d0ab02c0533ca6
  | 6, 7 => 0x1c8e2384c8380df204c9248b0294a30b450378a5284dd370db24c05368bf24caf364d80a8880b0b8
  | 6, 8 => 0x30c5302c9f3b42e088813b0eb354ea3a4a7220a5030e839c33398473949c3908038c7403053204a5
  | 6, 9 => 0x294ab3d48123083294f43cc6a038f22c8b23c4903c0330d033188723bc9f260a51e0ee0c41e1885a
  | 6, 10 => 0x3fc742b0fe008ef3f4811d0be204de050b9168133f022220fb3e8f93e0f72307538433030c93d80c
  | 6, 11 => 0x41869414301d4901d40e0388b27ca54100e08903200224087527c8f0e098404a50509920500204fe
  | 6, 12 => 0x2f1132dd1207c7539c8e1e0513251127d10204a52010f2050e18c0e3250d4310b4283111d0942107
  | 6, 13 => 0x29c0e464a30acc34606d24917318903cc9029ca514c14458502409235ce02749f455142948820881
  | 6, 14 => 0x88821d11f0cc780891d478c607878438914750d4709b100810cd1b0183c2943b294ac2a91a2b075
  | 6, 15 => 0x194444a52814d27205260183309c0e494421e124370d62e07d1b12329522484ac11d202091525912
  | 6, 16 => 0x4c08c208ca144a70cc5a2fc740cc6f4609f11d2f4b8b8144ac1e0e70cd1c1d09f4b52c4acc71152a
  | 6, 17 => 0x4689319c584dcb82209413c334d90529414038514d4240e0c94d1062b0d74cd3206c9f078a529531
  | 6, 18 => 0x20492500091d109208d84fccc248a54f93d4f13b4e89c0a8a71d02f144220913929cf3200141a538
  | 6, 19 => 0x16948294a53a491168cd08947108420814610d454fc88511340cd4335d420cd1d29541140312309d
  | 6, 20 => 0x3bc82168c02a00e4b851534b80c0a52954c52c744cc513fc815285a1d40c524b9468812040c21433
  | 6, 21 => 0x1c8f3078cd0cd503c40c27027008220885020cc92e14f08910510751f4242214e1d0820cccc088b0
  | 6, 22 => 0x8df0cd551e00c5500e2c851235533f8380c422200822e11a54874250a31455106c24200702149d
  | 6, 23 => 0x4407d2e15c56cb44515a29c33259591d15829c3d03880208a84d0d7079092945042ca555d5628c0b
  | 6, 24 => 0x5848d584801c8b02fd60070880cc990cc421cc145755f5788508880088255740c2b0785449d468e7
  | 6, 25 => 0x598a510d67599652f41e1683d591590388158c664242b32433434a72947420881038a72947224d62
  | 6, 26 => 0x4b8181f48a2e0a512d601d8435b0d01496b5a88130cbc11c39031691f8050183335433214f128168
  | 6, 27 => 0x29c741d033204c9304da3c447230782c1530cc532b0a72e16f274330cd6e3347a5b4821d0540b00e
  | 6, 28 => 0x1d00c01411168564f08d3cd722995e54ca50cd715c0a31400f20063168133a8a5168f9224ac27c43
  | 6, 29 => 0x5d503360c61fcdf0cca52409d0c4a71d03d0d0f3208dd440d01d1092e07d008f15d04f5cd6e0cc2c
  | 6, 30 => 0x5e8eb3a8335e4a70e45a380882951010c4827d5e0cc511e8744d4492dc920bcaf145785dc3014d76
  | 6, 31 => 0x3dd7f1d01c5f85120578089760cc43028ee13c241f04b1157d1ec225f0342957b209332c0c609c8c
  | 6, 32 => 0x38752518206c80038335e45c064d72b0c929c72604513cce410c22379571358022090438224d080
  | 6, 33 => 0x1446929d2b568742042c0cc9e31912568f13249f3345d3cd834cc2227c900cc82030a71d02c2940e
  | 6, 34 => 0x2c605798812d592ac4761c0c49c4d3c87461985145783b827610750b8800803822151268df3187a
  | 6, 35 => 0x2418d00880630cd03874038221d88814c472204b6200e0789d6248562c7c4441e0258a604b462405
  | 6, 36 => 0xd191458330380a37c902e07a030b21d0c80d12b1e1342059029cac584a52412763d8e0ccbf27d35
  | 6, 37 => 0x3cd943585a0cc9f04cf34cccd168a5230331d1930b433220a524c8144005354c96483310c820a8a7
  | 6, 38 => 0x22d1739c821348b009102689f660221f414231972485820c7847596300241f5950b91a0cd1d234c9
  | 6, 39 => 0xcce949d9d29cf367082144910e8c51d07466c330c59a1d0c92859922c822dc800911718c92208b9
  | 6, 40 => 0x27c935901f090df3a45124da2685a01e8a72959f094740799f67805144ef1a4973341e2e0812940c
  | 6, 41 => 0x274c5698a5200b8694ac1a12a3240e578b8690d968c514845326833014d759133295334843316080
  | 6, 42 => 0x490a50cc5149c9803882038331c099038961e8754fda91dc5a2ada8140024fc96378f11d1a702433
  | 6, 43 => 0xcc1444093520880ac6c18c4529547364330e8336acc935cf30b8053b0a80f49d2003a205056a8e7
  | 6, 44 => 0x6b0500ac142f80e0cd701a924141152a80c201122d4b8200b9274bc090390cc822f50e28d0d0cc22
  | 6, 45 => 0x61b3368220cc82471b26c4ac274751fc332a0a76c07426daf22dae17c431009e26877419ad1f4ec
  | 6, 46 => 0x425b509062440e91682211d350bca50cdb40cc2e4108c5e0ab2c0880385111c0c2955a29c5029899
  | 6, 47 => 0x2f11a29db95b8b86e84f6e48e078336e0a3088b817db70cc0e2080c294454300e35db61104259082
  | 6, 48 => 0x294222955f1d4a5208220cd0457d186f09c008ab2082e4f0c9294821c8741d5bb028241d11039ccd
  | 6, 49 => 0x23110599bf3348e0cd6622165260a56f83b1d08c2009f6f50c169810cd092401a089342dc6d09072
  | 6, 50 => 0x391d551c4204883308c209182b0b82084b090a770c930509d629c22e022274e1249c1161c056c82
  | 6, 51 => 0x1dc9029da93e8a771cc6214cd380021945f1d00b474a55107471850200f3715441e0600e0745e124
  | 6, 52 => 0x2652a72dca14c503850529505261c92ac242207e030c92959f1c8502949d145c81d09f0048e13433
  | 6, 53 => 0x1d1d0734770795173dce0edcd27dcc1d0d90889f144670bc50014933a85a2c1091e874628141d0c0
  | 6, 54 => 0x882c749d1268bc294b804c2c47433294820cd430e88010cda0301819474235432e40c144822087d
  | 6, 55 => 0x3e8052213475c9228cee7589f1e8a514dd627c903245123090754c94781b7510a2748820c0c421d3
  | 6, 56 => 0x2209035cac13c227689d10dd920830140821d0a70c0754402219c517611d2f4885807a2d05a14451
  | 6, 57 => 0x42ccd201414901b0ccdf30c54200a7079dd44d570d1dc09113294a31491d1405176c702c08c1a4d9
  | 6, 58 => 0x1c8227851d4000c04c7445081088623c5032956e78085230220255e0cdcb77caa27dde0b8753f00e
  | 6, 59 => 0x4d0a50910b208512a9e22a8df2bcb81ccc5158f92955a1442c4d0b81444b26072335570e89a0c0a3
  | 6, 60 => 0x2953f2c08d0908028d2a0f0800cc8228c8079c824411414503039e610cb8089e57904257de3208c9
  | 6, 61 => 0xd01b6601e4d0050909c248b0260243e9e3425e84a8311f4920909217578025760193f28d8a0cc33
  | 6, 62 => 0x2c9ec221eb0f1275d8f10288909103188a1620857a80c474902bd7949033030337a48b11d0629c9d
  | 6, 63 => 0x27c0e0300e030a55905f7c05c0cd2a200df54c6f1d5ef03c24208a5325ee295ed13ca5004742051d
  | 6, 64 => 0x14c222741e274221c8722248c78cc6201361fc850e4330cdf12c04241cb8604b0088744145d044a5
  | 6, 65 => 0x194756788227df33dc30018331e06f208742f59c24082180b2078744ac8d2203c0cdf22748820105
  | 6, 66 => 0x1e12d644d0f37cc3050df4
  | 7, 0 => 0x205fe33472090141d0fe7f4307f1fb4147a1c9fa1e9f97e0c6090f30cc727dc22090ea5c1f67d4ca
  | 7, 1 => 0x2760a18c308260881e068142220481810ac206032044b800727e8e18089d78e0173881800de651ff
  | 7, 2 => 0x84213826121e21136210205707ba0f2060e0cca50cc7681c39204342c0757ec884b0818360c82ce8
  | 7, 3 => 0x5c0b81c872294c3416181ca17384741e9b88587a466151c9fd198a526422264752047a850e627cc3
  | 7, 4 => 0x2047a201fb6d8fe54ce72c0308187227c721c8722c1fc870720c072818f186c2286a16204e12aa19
  | 7, 5 => 0x89a0a54c74842258915788c2283de381c331422220621204a3880802c21f87833874e7318811c8f3
  | 7, 6 => 0x140721422e894301ca2d208bc628a70bd3f2f0e882d7028c902047a8b22b248651ea2a206298a227
  | 7, 7 => 0x30e38386048dc308963620451205708d6348ce321c84f78e168c6308bc222de1527c822a8a320613
  | 7, 8 => 0x63c338d8723347457e1e1c9fc1e8f38f49d1ca3c206252c23b8512c30c813fa3a274721d4728e62e
  | 7, 9 => 0x8a4484c303aa43908a32947820472204e1050824147619c51906405644b62072850818fe128f9b8
  | 7, 10 => 0x68e361ca4b92a49372488d09d4a4728547581a4791a158e221334812de4585081089705c22e8b490
  | 7, 11 => 0x265056a55939c720c20f1ca3b9409b4147227e2193e4e93081265700924d82a2e93204384dc1ca16
  | 7, 12 => 0x934818889f854782608126e5291a53334888f9b80882280a061465220651206362048186c4b57cf3
  | 7, 13 => 0x96a5988d53206529608095e177f881930b74b0812064c8c4a50cc2295a319549f204242948284a54
  | 7, 14 => 0x204c31c8e197a1b2403054cbc4148192c768f09b1e830976108187882254971fb088cd204720c25b
  | 7, 15 => 0x7dc72820f3144a51ca628b8a57903383e5b6a48113e5d096618ae36888302f07a2aa609065f29422
  | 7, 16 => 0x894748f8ca27c7255c7a242042225b8d977960884b264946621d60b84c502e651940817e0f31ca63
  | 7, 17 => 0x3cc722c0509a6683a850738819161799e5e088721418f94a5b0c266090ff99450204811c9570e882
  | 7, 18 => 0x3866483d672c0820c19f55d8a914e18b66a6a48114081834dc820999b26b204812c0a5176150c26a
  | 7, 19 => 0x8b5fa091fd94a5f0e8331c9943fc8829c500be25204333cc888522c3f9b62e21f8ae2c204513a882
  | 7, 20 => 0x20505790222c0b08298a378750c0810c1f81c8880c21f47472276522207283dfd144815c07298890
  | 7, 21 => 0x2ca071d4811ca6f9b881200811ca2e204ea386529b65f088e81e04f8b2372c0508889b4b0e187e21
  | 7, 22 => 0x4c881090e1204a56d99f0c0e19a22567cb294081840bc1ca72144817de0d20830092717f6701ca22
  | 7, 23 => 0x8f4818ac331442e8621a274ea47451204881e8243cd2c805b80c0885c0b0204887b81420474998ea
  | 7, 24 => 0x20675205db0cc888259295e251d422092582aa6290e5c20a359d230205fb9cc510c0a31c89d86cc3
  | 7, 25 => 0x88e70088aa3a87294e7a5c0780c0b03fa7990ccd2f49d20678220e19de6d8da09090807fa7626d53
  | 7, 26 => 0x294cd3727c9ec78276324b1b80cd9f3a0a50ba1f7b830816193fca53844b918b7248ca90c8137a25
  | 7, 27 => 0x9f4307d4e1088747ea1f8d67173a1088462145570c0758ae5281c8854c302e222204382c21f3fa2f
  | 7, 28 => 0x1447a78c880c0309f8223fa5f1c872146220907220a0a980888202218db88199295caa1c822140c3
  | 7, 29 => 0x1d0cd1c8ca1e8815dc2294c8891e251e0811ca6d206024f07583e7f26c500c0ea2de590c05085213
  | 7, 30 => 0xc0725c13f29677a0081141b809050204721c8c024a25205fe1d4763847294a7757c503a878864fe
  | 7, 31 => 0x72353cc720c23b4162293ce783e432043054c09912827e8dc855132052c1420a9de099ea810c0dc
  | 7, 32 => 0x141ce204245c22067e437e0b0121f78022b55e7738482206461e080222859fa8412081336830c212
  | 7, 33 => 0x204811c87a0c07a2a9e21c83a7ba1b2043328e87918e12961f0509da1a0838472222151e8301e872
  | 7, 34 => 0x8e2881c8248ae0420888090815649f0cc30220ff888722dc8899a000c0ca08a0120559205fe1e24c
  | 7, 35 => 0x9468b82474a2a252c87a0887a82d5f20622838f3146888ba89206061e0727d6383a8811c8c39622e
  | 7, 36 => 0x2207439e8e1c872a362c9c25914e1f39cc3091e4894753fa168543946499141ee2048114625a3264
  | 7, 37 => 0xb8817fa0d828339d9e454e2998225274d827c818ec338e244204a59595f76e0488a6593d5f8a072
  | 7, 38 => 0x7e890812431c953208dc7fc33220f31e82c9de288ec9b3349920450294819cc2419553a3c746823a
  | 7, 39 => 0x4147297c72220752065208824088222f2901427181d579b5fc0c0721c9ee7d472909fc140307a830
  | 7, 40 => 0x19505902931c87421e041c9531d0812c21d0ba1830de2880092089f8c0814b2709b692274fea449f
  | 7, 41 => 0x1e8721d07a2ca2c1a47a88a4318a25924de19ce13cc8228c309de0a1c9a3205fc8a4538510583472
  | 7, 42 => 0x2215f220887f4f3142468f4811ca0454d700cc8108a0984481951573a0ea5c033808221d42208881
  | 7, 43 => 0xa55fd93022a5034144920889d328a33359284024904b020481738b03841499a079052c8547295822
  | 7, 44 => 0x894e1824aa5c0aa8647a54e533a081880722c2240c0a539c30950b237072890a5474992424741696
  | 7, 45 => 0x204302de218a45178e307f4801c8222945381e97876479d8814147a94d05888fe54c76900a576e12
  | 7, 46 => 0x2f25289c8855e2e856543aa8d14204a428a22159a6453810a53fce12e20d32a8c0ce3a2de464b298
  | 7, 47 => 0x2de6d1c99f0c082221293f9f867c7620636894827ee881da3657e4c9f07a1745021c780888214610
  | 7, 48 => 0x27475089577e1f6a4872206650c204088762065f2062614088a00aa2aa7184cf327505a6a590907a
  | 7, 49 => 0x8355357c50a78818da02204241964598e9d294722c0721ea9c54c7468e9b41433205537d6403865f
  | 7, 50 => 0x1c8506a4800c2a02f4722004f33451564723a9faa28e10924736236204818068f26dea628a3a7d59
  | 7, 51 => 0x8483090c728760e888aa8ee338b1ce08a47854b02945088ce1274816e241a84516a4b21e8810cc81
  | 7, 52 => 0xcce720a849943020953206122061391e52092731d652089fd204b02664c62a0892c2c84cf32ca09
  | 7, 53 => 0x20208a8a0f2048897e251e231a7de40c21f835a9205708d97020481a761b088721c8331c9a9864a3
  | 7, 54 => 0xc2628b08b5dcca88e591c8813863081422a90cda8cbd2762263c7208872092202c0ea144781c8fe
  | 7, 55 => 0x9a074240818c0769a0c3201597f47220472204b030c09294331e83012e2299cb7804652f2621b20a
  | 7, 56 => 0x1e20d08a221ca14476291b1fb0d2698dc223fc8020519895a93f888200f384874205fe1e201a9430
  | 7, 57 => 0x266488e0510c0811c9e33a87220622854ea67e62414a52ca8c08a0e8de1c1ca01836841407698957
  | 7, 58 => 0x206133ccff99082a98147fc823a07483a1f39a060c067379772047237a4d90e8f682479dc5165236
  | 7, 59 => 0x318810c1e31c8227f606088ea81cdc1d4752047283e298e22c146523357026488834e13a2061ca25
  | 7, 60 => 0x8722414225264720bc2283e4c93e620929a99c508e0812048120433a82a5a9c818161662a4684215
  | 7, 61 => 0x9a0308c0e19b2411d4517f1b8aa1530c0b06e09d1ca478887238624200bc9d6473a8e191e161c8a5
  | 7, 62 => 0x9dc22222590c0d88288194e698d4720c0819763585657990bc8266920430a4e0227e069b21208850
  | 7, 63 => 0x86c721d4f136062091b87f074a52437e481205feaa47a84a06888a5206778ba688b4e118e4c83e30
  | 7, 64 => 0x1e23b566168d47278e531e09f81c811e20e918092060f20a2b8d9b81c830294a580cbc906349a5e2
  | 7, 65 => 0x20a08858638f8246e0900c0301d439911ce0c21220451265db3ccfe2c881aa91d141701caa014422
  | 7, 66 => 0x9f0811c87a29c3037a5c944331e2a720a220c1cea968b2047227cfe1c8a31c8727e2018c1f79a970
  | 7, 67 => 0x1c8312422b144229497092e843a088204811c8f381a25839b893a387fa560c2081448184c8189eab
  | 7, 68 => 0x8b830810301e09f2060f20475221057ed0583c3355c383a8f18b2ac920b7a4c50274a5264e16d888
  | 7, 69 => 0x26d058d8721ca134145357c2e54cb239c7291481205ff2603002c999a0b7275fd1ca5197e3020430
  | 7, 70 => 0x33481a69fa854728b0811c824a892c8107588a02188303861727e72820781ea770909f928221d2a9
  | 7, 71 => 0x2aa0581201a80331d081336730c050800b208a851c8bc9963baad572064a140993a8b77f20b84e73
  | 7, 72 => 0xce69912a2205ff738750895f294b9a40bc1c88f3a8818ad70834829a2282ca2b8c0908952c8b875
  | 7, 73 => 0x7e57087cb07388108851240309e4c31c88826e141e09026e4ba3a0827caa6a609ab61613caa37872
  | 7, 74 => 0x84cff8fa35089778bc741c83032a8a1c8241e8227f0811c881a24881e830a92084b09f206073a2a4
  | 7, 75 => 0x200302b0cd14c228de298a850141e323e25ab8c3140224b0c30c0301c8888e0342c0a56e0308418a
  | 7, 76 => 0x2de622002218c721ca9a566369703037153206221e9b66d8249920491c301d433912918a68c91c74
  | 7, 77 => 0x94e298125b1d625386229b4810c072abc220c20914570144e778c9b91c723347a0c03a0c2ab3ce7d
  | 7, 78 => 0xc1e3a889f57e249de94276132048155e703fe291e0ca8912c2c1b832a28141941d4228ba382753c
  | 7, 79 => 0x2009d089ce4147497a704b26620481901eea309d4160d5664d8a0517ba4044c811c9fca408190e36
  | 7, 80 => 0x1d4e10887227422970812ca003849f0c0885c0761ca088148185c503aa466d8b2208741c87267ca5
  | 7, 81 => 0x96c88926291e048414300b0ea900811c822ac0787e07a1c881205f71c87255ca5204d82059214e57
  | 7, 82 => 0x2aa36738ca13e1667e132c20d6a570206498baaf1ca222064076ca5949701e8723ce2e3fc8126204
  | 7, 83 => 0x8dc24aa8a32dd53384811c8a599a1487a08a88a794c3020881205703a87887c81088aa91c92864b8
  | 7, 84 => 0x1c8aa990999cdf7204247e4729c553264810cc2208a2d918cd7e88278e5794ccd02db88248183a22
  | 7, 85 => 0x1442229c784b25d204812dc812483094c2283899894723cc502dc81900309f8813f8d8900b97ba35
  | 7, 86 => 0xc07a2ca38a32221c872988820ce5a8d213385fe1e8757e1e49362e84e08828b78123584c811ca44
  | 7, 87 => 0x9226883c30804818ac811c876648147e02212e4b8ce377dc2c294ea8d8240926457dfea3c2420606
  | 7, 88 => 0x98c973fa0d7e1fe930223f8cd7de6841630abe131ca7117481140512f2af7f2144b07280c2209072
  | 7, 89 => 0x1d6a41c90509081206043fa2f202211427c54c503a8098385167c22914303fcc39a88126c813ce8d
  | 7, 90 => 0x2748187e7e628811d5fc809a97ece10c2579626208a2d4148120481088812060a335052645092613
  | 7, 91 => 0x1c9ea30159204e8931b61ca09295f51ca257ba0226c220c072854de86c4f94d705dc802661b14081
  | 7, 92 => 0x6e21b88a2f2a875840229f0bc3a8742a8a51e8e184a4667e07206087d9881ca0d3348114c3437022
  | 7, 93 => 0x89df784a35902b28ee6994ea4a80784165293e4382822a8a688945186eb18c17085872a7625a024c
  | 7, 94 => 0x2c8a3334bd98e028b89d0c2044f0c320615800811e881334501e872088c3a3c728deb38966985476
  | 7, 95 => 0xc10530ca512cf3888821423655e5b3faa0ad4b80c0a5a2293a7a43205e3932b4204769da2520422
  | 7, 96 => 0x205f794c8167d5799c7226c501ca802de696e20d8961b880512063828eae918725c03038482894f3
  | 7, 97 => 0x26ce10c0741c824202060ccdc84a6d8d6069a23b1a50593e2e1c822812883a8a37e2948bcaa9d5e2
  | 7, 98 => 0x83e2c1d8229ec5154e0f2c0878883080236204de20651a2e2426e7f57e4778ccd8a4dc67472ada6c
  | 7, 99 => 0x1c8240c2678222c890dc7b88209251384508a5a0a9a15318722b28e33481204722068d738780c225
  | 7, 100 => 0x55c30204501c953206087f5a020472204eaa88b208a063ce252c0b80ce750c153204820924c9bab7
  | 7, 101 => 0x1d9e41e8811d669206366e09f93478980721d2b81ca88910813848083c7490c51264510c2132caa3
  | 7, 102 => 0xa2092a3a8d90c81a28308ac518d4332c1ea8ac819f89d0c290944c3a2e07a2e3b95225415a938640
  | 7, 103 => 0x2e2090895755ca53843a8786c98a25206b9328a58b293806227b8ca54c74204301ca96384721ea19
  | 7, 104 => 0x884a32a8814a4c31ca08414a51c9e492a0e208e18ace8205ce208330898a29cbc1c8887f5a02c281
  | 7, 105 => 0x27e1590c309c0b220559836370e28f0c0742048883c30a74301ca430c0811ca124647226488089e3
  | 7, 106 => 0x57e649da121ca3d9f08287a938913c205db140810c0de850510908127cea204390c08867c300cea7
  | 7, 107 => 0x204c3899fd2a830208fe81c721c881791f978e2920472a588161e253a22c89cf3834922dca587a23
  | 7, 108 => 0x8833201e4ae8a73aa721d87a628721e85067c2284c72398bc20622889fca30dc842a4ab20d1c89b
  | 7, 109 => 0x1d68c38673334c39963a361532042e1408184cb71e0c3220e70bd8f1d024aa4909a230414e11ca27
  | 7, 110 => 0x76c883cc72a04870b8486e0e13847a2212c334722047884c7a7f081300729a6481e92c9dc9d2c15f
  | 7, 111 => 0x1889d8d629204694160d7fc222048898a400cc9f5dc227f8811ca762067e97e53090a5209ee82570
  | 7, 112 => 0x1d0722b0ac3f9a9a28724b24a296889e40b0907220481200a58b82291888378ea2060e94e0284e45
  | 7, 113 => 0x3f8883fc53328b01ea5920194370332020768c507d4a52f1b8372273783057c9814c81a30e191888
  | 7, 114 => 0x27c306a4aa84024465fd8947424081980b081cd888a357dc881448154cfe86e1a870e81460a3fd57
  | 7, 115 => 0x3fe7c2202220607808817fe455c07213c51a464786e641ca111e105792611c8c381a859024395a25
  | 7, 116 => 0xa4c750cc7a294cd1c8721c8812058f2067a1c87a8d2533f8721c9ee7ba0f84022144ca8e07a895b8
  | 7, 117 => 0x204809b4e6204e78f82467c7590a3f99d1385a0da5e282c0381c851205f68c85d274220c2051e833
  | 7, 118 => 0xcc72334b21c88114119854721c8b720450222ba1c8993728902430146208b6132200b79030
  | 8, 0 => 0xa6228206be1ca56af872ae022af621206bcadab11c830a8a2608830206b189881aec72204720c022
  | 8, 1 => 0x1cab10c2c1144b2b02242c226afebe99c72a88cd0c26e09030089f68f2bca72b61e8810c0727d872
  | 8, 2 => 0x8abe892b1892211cac18860c1cac2b04728987299e21206b61e8229b872aeebf83081af23c99e0c
  | 8, 3 => 0xb0ec308ac01cab68920c8f0757da49a81f908ac3b0d5999eb81c872206287d872adaa0b020c1c872
  | 8, 4 => 0x1e2bca62a0b04d808a67ad88189830b0e2183081892c120624924221c8818862689256b047599eb6
  | 8, 5 => 0xac43099e21b06c408822a8051206a099e211ca6799c728f075ae153a8a28926b808abcb10cd1c881
  | 8, 6 => 0x7dabbafa0c1c8301cac4adaa0b08241d5f9ada2495a2495830a72b1adabc99eb61ca212c02289881
  | 8, 7 => 0xb0030890818f1e3b0621ada0cae2b808a6708a2683081ac43062a0c898220c1f6ada218303089256
  | 8, 8 => 0x2c09da8a289baa0ad881af959a70a3206c1af0307d8512ca260c224b0e67892bdae2c01415309072
  | 8, 9 => 0x8a2bc832a2886bea72bcaf02220649206be9babe564722c0720c226a820cafea2899f9088220c20c
  | 8, 10 => 0xac472206c01c8b0140888926708a267e63c1c8b089a67aeec01cac099e249ba24a8a28b0e3cb0aa2
  | 8, 11 => 0x1eaa28a0b20c2bd8922195a210c2c4aee9cb0abc832b63620c1ca26b0881a720c0c267b0ec483022
  | 8, 12 => 0x2c2bdaf267afccd2c2a2924b0a8a2808a988925608851afec3926491c87aaf024ad9f69b9f9832c2
  | 8, 13 => 0x8907a95ab6b120cb12bca7267884721cab6ae226926bd1c8721d475b0a0caf4b0a7224ae2bc88628
  | 8, 14 => 0xb0e67ac422af48189abe89256ada670923cafebbadaa27e4721e2c3206c42c2bf206a22058aa8ac2
  | 8, 15 => 0xafc817e62495a671cac0a887289249ad8221cabdad953afa3cada2199c811c82289822b06b8886b1
  | 8, 16 => 0x8848154c810c20c0c2bf78e49886c0a8a2689072a8a280c23c1c9f908872a82bca6081b05e3ae1f6
  | 8, 17 => 0xadaa28a03099ec0a8a9c7e472a62492062199d53832bc206260c2b81cac10c2be54ea01c87208a67
  | 8, 18 => 0x89256af422b05f9adabb9266eb10221cac0090512ca24892561c8810c2a0afac208a989b8b09b824
  | 8, 19 => 0xa7267832b895a49af4cd206c4b02bd08aa078ea2a8298566b8b1022b0abeb020c89153a70222c030
  | 8, 20 => 0xc2bdafe0c1ca24924221ca21886bf1c8810c2a220472206b67e49d28c2289888b0224a6022206c4
  | 8, 21 => 0xaf078b0ebf8a2a2af953926c1a8abc830813607599c30886c4a8a281ea988f2c11c8d8af881af20c
  | 8, 22 => 0xad83008872ac450b0ac31cac02047889a21892980c2a08860ca72bbb02c4a61f91c822b005189081
  | 8, 23 => 0x9263c7d8308f2c3a826e54e0c54c721c881ad8757e6a2092c454c72b10b0ae26ead8751c881832be
  | 8, 24 => 0xa82b61ca980c1f608abc09075b062478c720c2672c022af430926c199ec18f0b089a6799ebca618a
  | 8, 25 => 0xad878aec22092b183081a8081276b6afe2495822b12a2afc8154cb0a8a28958229babc832a014667
  | 8, 26 => 0x889d1c888adabc99c72b0ab6af2b8206b10c29c8983054e2189a24958722c8881c9e39b8811cac4
  | 8, 27 => 0x88ae072aed537d9f61c8308925608a6e831f9
  | 9, 0 => 0xb0088b054d532c0b02c1532c1532c15354d53088b02c0b054cb02c0222c0b0088b054d53
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 7 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 8 => checkCutEntry dom_26 roots_26 4 s ws hint
  | 9 => checkCutEntry dom_49 roots_49 5 s ws hint
  | 10 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 11 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 12 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 13 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 14 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 15 => checkCutEntry dom_27 roots_27 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 101 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 101 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_464 : ∀ i, 464 ≤ i → i < 476 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 464 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 476 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336))) (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)) (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)))))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 661 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 661 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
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
private theorem z8_176 : ∀ i, 176 ≤ i → i < 191 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 176 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 191 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 20 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 20 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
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

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (6148910278868095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [15, 14]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126939__k11_aux

theorem PEqualNP.Outside.V_meta_126939__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148910278868095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148910278868095232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126939__k11_aux.upper, PEqualNP.Outside.V_meta_126939__k11_aux.lower⟩
