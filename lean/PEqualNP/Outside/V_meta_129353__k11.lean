import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129353__k11_aux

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
def goal_25 : Nat := 0x5500ffff5500ffff5500ffff5500ffff5500ffff5500ffff5500ffff5500ffff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x5500777755007777550077775500777755007777550077775500777755007777
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x500ffff0500ffff0500ffff0500ffff0500ffff0500ffff0500ffff0500ffff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x1515151537373737151515153737373715151515373737371515151537373737
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xdd55dd5577777777dd55dd5577777777dd55dd5577777777dd55dd5577777777
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff0055555500ffffff0055555500ffffff0055555500ffffff0055555500ffff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xf003f3f0f003f3f0f003f3f0f003f3f0f003f3f0f003f3f0f003f3f0f003f3f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x500373705003737050037370500373705003737050037370500373705003737
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x9d159d15373737379d159d15373737379d159d15373737379d159d1537373737
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x151500003737000015150000373700001515000037370000151500003737
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xff00dd5555007777ff00dd5555007777ff00dd5555007777ff00dd5555007777
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaf0055550500ffffaf0055550500ffffaf0055550500ffffaf0055550500ffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaf009d1505003737af009d1505003737af009d1505003737af009d1505003737
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (25, 9), (16, 24), (25, 24)]
def r1sG : List Nat := [16, 17, 25, 16, 25]
def r2sG : List Nat := [0, 1, 9, 24, 24]
def mpG : Nat := 0x1f
def pool6G : List Nat := [27595584307200]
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
  | 0, 0 => 0x7e96
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6386
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

def isoMv_28 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25

namespace S_27
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (18, 2), (11, 9), (25, 9), (11, 10), (16, 24), (18, 26), (25, 24), (27, 26)]
def r1sG : List Nat := [16, 3, 17, 3, 18, 11, 25, 11, 16, 18, 25, 27]
def r2sG : List Nat := [0, 1, 1, 2, 2, 9, 9, 10, 24, 26, 24, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7bfdf70a
  | 4, 0 => 0xfde0ca606a5fbd6e4a5e9c7539a061352543baa61327a5fb
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f5050505f0a0f0ac0c0c0ca0a0a0af0f0000f000f00a0a0808
  | 0, 1 => 0xf0f0c0c00f000ff000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0xa21342439428434143742146425434
  | 5, 0, 0 => 0x21434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaa311ceeabaceef55ce0cee
  | 0, 1 => 0xfff31fc40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff99fe6a98066f00fe0000
  | 0, 1 => 0xf9801ff00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfe59022b9d277db1662eab1f
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 6 := S_27.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 24, 25)] (by decide +kernel) (by decide +kernel) low_28

namespace S_39
def pairsG : List (Nat × Nat) := [(3, 1), (33, 1), (3, 2), (6, 2), (6, 4), (7, 5), (37, 5), (33, 32), (35, 34), (38, 34), (37, 36), (38, 36)]
def r1sG : List Nat := [3, 33, 3, 6, 6, 7, 37, 33, 35, 38, 37, 38]
def r2sG : List Nat := [1, 1, 2, 2, 4, 5, 5, 32, 34, 34, 36, 36]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000f0000000f0cc000000ccaa000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc2e78b3d5e7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7030c063
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 5 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(3, 1), (33, 1), (3, 2), (11, 9), (41, 9), (11, 10), (11, 43), (33, 32), (35, 34), (35, 43), (41, 40), (41, 43)]
def r1sG : List Nat := [3, 33, 3, 11, 41, 11, 11, 33, 35, 35, 41, 41]
def r2sG : List Nat := [1, 1, 2, 9, 9, 10, 43, 32, 34, 43, 40, 43]
def mpG : Nat := 0xfff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x17880f79
  | 4, 0 => 0xcb178e05bc0e117b67d9f5dd4d45e4873869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000ff0f00000000f0000000000c0c00000c0ca0a00000a0af0000000f00a0a0000000080800000808
  | 0, 1 => 0xf0fa0000000a0050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x62304243a46439462484624346437465434
  | 5, 0, 0 => 0x62434
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x387f92c1036dfffc78f9236d
  | 0, 1 => 0x6dc78000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x187fc0e40b64a5be78a40a40
  | 0, 1 => 0x3fa585a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (33, 1), (25, 9), (41, 9), (16, 24), (25, 24), (25, 57), (33, 32), (48, 32), (41, 40), (41, 57), (48, 56), (49, 57)]
def r1sG : List Nat := [16, 17, 33, 25, 41, 16, 25, 25, 33, 48, 41, 41, 48, 49]
def r2sG : List Nat := [0, 1, 1, 9, 9, 24, 24, 57, 32, 32, 40, 57, 56, 57]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 33
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xed15e3d2eb1dce78e0a8eabee0288d13da906242d9909b02d01b7e88cc114500c9032eccc5cb340ac4418df9bc812eccbb7d273ab04f8172ac632236abf3c2969f92e9e59d862a23931146698e9206848ddc8f116ee98a775ee6b0f45c6408e751ef252d3f024cd53aad882738dee3433587c868348d691b1065ad2904cbdb57029bf661
  | 5, 0 => 0xfda35008eb1dce78e4690f30e2441e89e0a8eabec7c704b3bc812eccb301d67b9f1f72ba861926d87e4193966d2d5b4b5ffe5a235fbb00714b3af45d3aad88273511aa232a9cc6690b8640c6
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c020202020000000040404040404040700020003000200c0c0c0c000000030300000303000080808080808080803030300030303
  | 0, 1 => 0x80008000800080000000003030303808080808080003000000030000000000c0c00000c0c03000000030000c0c0c0c0404040403000300030003
  | 0, 2 => 0xc0c08080c0c080800000002020202c000c0c0c000c0f030300030303008080808080008030203020302030280800000808000300030003000000
  | 0, 3 => 0x303030302020202c0c0c0c0c000c0303030303030000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1302e41050e4384cb411ccf411cae4188ed4189854188a8413026419c2b41882a4488e54104c8411cc54188814188204
  | 4, 0, 1 => 0x1898141882841dcf141b02b418aa141850b411c3641d42b41d1814488e14188e54188f3418a4f411cd1419cab418a014
  | 4, 0, 2 => 0x3856e4
  | 5, 0, 0 => 0x188e12a80620a10623856a0188e541d0470a804709932311c2a311c315c0c470a8ee2385462385ea0188e1400ce15a0c476054623850a3148e15
  | 5, 0, 1 => 0x470b900313029a188e15
  | 6, 0, 0 => 0x188e14
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x3362d144884cd8fc532ebb77bf37
  | 0, 1 => 0x33600ebb7780c83453223fcd7327
  | 0, 2 => 0xfffc0ca3773efbb772dde8328cd8
  | 0, 3 => 0x3fdeff73fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf3e28805d878f8fe038e0a27871f
  | 0, 1 => 0xa26007fa2038e01c7c000ff84307
  | 0, 2 => 0xe3f801effffcf8a263cfea203ce0
  | 0, 3 => 0x3f9effe3fe0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 9
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfda35008e02f75c29f1f72ba75daf61a4b3af45d4a9a5e2a3662dcf11ca456f7128a9dd0
  | 5, 0 => 0xed8a1f23a81ab3c34c0dfc712f6cb821
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 33 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 33 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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

def isoMv_30 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_30 : Lower dom_30 roots_30 goal_30 6 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_30

namespace S_47
def pairsG : List (Nat × Nat) := [(3, 1), (33, 1), (3, 2), (6, 2), (6, 4), (7, 5), (37, 5), (11, 9), (41, 9), (11, 10), (14, 10), (11, 43), (14, 12), (15, 13), (45, 13), (15, 47), (33, 32), (35, 34), (38, 34), (35, 43), (37, 36), (38, 36), (39, 47), (41, 40), (41, 43), (46, 42), (45, 44), (46, 44), (45, 47), (46, 47)]
def r1sG : List Nat := [3, 33, 3, 6, 6, 7, 37, 11, 41, 11, 14, 11, 14, 15, 45, 15, 33, 35, 38, 35, 37, 38, 39, 41, 41, 46, 45, 46, 45, 46]
def r2sG : List Nat := [1, 1, 2, 2, 4, 5, 5, 9, 9, 10, 10, 43, 12, 13, 13, 47, 32, 34, 34, 43, 36, 36, 47, 40, 43, 42, 44, 44, 47, 47]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 9
  | 4 => 28
  | 5 => 64
  | 6 => 21
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfe012bd2f91e1300e5b00ae9bc8430d2adcdc7818580437c4a85b1c43878286d0d6fda38
  | 4, 0 => 0xedcb35ece1e7a290e002d72ccfda1939cb7fb78abcf59e24b83a3b34a0c31add95631c9e90db6743908003cc7d11fbb575bacca8664c1e42616905705b5b376c53e6219e53a05b1e4dfafd59452fb84d354fa268269caabd1ebf46461618b9f10f242efd0c06e6c3042d5915011de08a
  | 5, 0 => 0xffc986c7fdae0f0ef92659b3f8caf63cf2bd2838efef490be55cee25e2acd566d9e1654ed4683e24ce512dc7ccb19334cc33711ec3a629dcc1a98113bc0fc686b6929e85b6213712afbe2037ad7aaabda99c7068a835d8cba49e7f3aa3ae2370a352bff99b8f49e1995bfd0e8ee79d2d7d7c7c387c1ba1ea776f216d7764c7f8773889186b6a5fa76968d2fa64175001610028c55e3e476a5d0c34a75ba028a858fb8eb35802747a4f9c2c004c53e1ff47baaf734617139e43c98ccc396f66ea38250ba9346dd31930a1b3ac2deb890a2be83d9925409094214b93ca1e8492181c85056e19fcdcbd19a1794611dce5640fa8ef620e0202b80cf9cc920af1ee9b
  | 6, 0 => 0xe9475e4dddfd62dfd975ad84d91a4a0dd37ae575d0d157b68dc9fe8e8151f4be7f3856a27bde9db26f36f0fe6bca2ef067219c705b081aa83f42ac8c3c6da0a33c08d02318745f7a14f99a1c14de6d04058fe465
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000cc00aa0000000000373700003737aaaa00000000aa000000aa00ff000000ff00c8c80000c8c855550000ffff
  | 0, 1 => 0xaaaa0000aaaafafa0000fafa333300003333ffff0000000000ff000000ffff0000000000fa000000fa00c8000000c800
  | 0, 2 => 0x55550000555500000000ffffaaaa00008888f8f80000f8f8cccc0000ccccfafa00000000ff3300000000f0f00000f0f0
  | 0, 3 => 0xffff0000cccc00cc000000ccffaa00000000ff330000ff33ffff00005555ff550000ff55eeee00000000050500000505
  | 0, 4 => 0xeeee0000eeeefafa0000f0f0888800008888cccc00000000f3f30000f3f300aa000000aa00ff00000000ff000000ffff
  | 0, 5 => 0xffff0000ff00ffaa0000ffaaffcc0000ffcc00000000aaaaffff0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x110b328110c9044304810c7044304418c210530440cc20403
  | 4, 0, 0 => 0x8e4c0439310b428e4c44002044330120f42904d543894c4430704f40944c440813c4409304443931c4409204f44503cd408e10d43020444
  | 4, 0, 1 => 0x39310643023c5409311843013c344504cf4302057408e044439310343013cb40813d6430a04f430904f4
  | 5, 0, 0 => 0x30e4cf0d5f2904cf53104cf795d0904cf54131cf594c08e4d750904cf014c40f34b531c4133d4240f356530a40f35504cf10b56c24133d4c6904d752904cf11424194cf5
  | 5, 0, 1 => 0x2904cf595f09090f5302393114c0a34cf53104cf894c4133e1531c40f354c0904d553103c3354c4131d753023813d504cf10358104cf594c0905cd531a4133d424131175
  | 5, 0, 2 => 0x4133c3594c09304f50903c4354c3931cf53204133d4c4135cb53028cf35424135d6530a4135d4c08e3cd54133c419423933c450904c495504cf2d6508e4933d4c0933d85
  | 5, 0, 3 => 0x904cfa54c3933cb508e4cf594c28e4cf500c0813d029933c4530e2533d4c4130d756c24135d680904c453101cf354c0944cf5302427954008e4c444131cf114c0a64cf5
  | 6, 0, 0 => 0x3024133d7600c4131cf53024274cf63024133d6600c0903cd50024133c45a0c0904cf632b0904cf600c08e4cf53024133cd67cc0904cf632a0904cf600c4133c353024133c463024133e5600c0904d75
  | 6, 0, 1 => 0xb0c0904cf600c4133cb50024133d6500c2904cf530241390f6
  | 7, 0, 0 => 0xc0904cf5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa802fa015804100564505095db41425603ae03f80ff80a9bafaf6a24bebd
  | 0, 1 => 0x576faf9ffffffff5645050bfff414201fc01fff804100fe03fe02a00be80
  | 0, 2 => 0xa8905060000bebd576faf9fe7efefda9bafaf7fff4142fe45050be74f478
  | 0, 3 => 0xfffffffc06e003dff6d050bf91ffc2fffd556bfa4ff98fffd05080000000
  | 0, 4 => 0xffffffffffff57a012aaa96a6e0000ffd7d5e805b006701fc010bf80ffbd
  | 0, 5 => 0x3fffffc2ff6fff9ffeeffbd0002aa97fffebe7
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcd22380314888003adddfff1488800c523a603fc8ff80c5222000eb777ff
  | 0, 1 => 0xc523a78fd78f9f332c5c7cffff880000dc01fffc88800f523e6031488800
  | 0, 2 => 0x3adc587000077ffc5222003d78f870cd3a3833d788800ffe62003c70f070
  | 0, 3 => 0xfffe3830006000cff222003ff9fff3fffe7873fffff9ccd3a2000287060c
  | 0, 4 => 0xcd3bbfbfd78f870c522200334e8800f3c7c7cc000006300dc0003fc8ffff
  | 0, 5 => 0x3fffff80ff23ff8ffceff8c0001878ffffe9e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 45 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 45 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 45 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 45 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 3 => 1
  | 4 => 3
  | 5 => 37
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x5b5b376c
  | 4, 0 => 0xf2bd2838c3a629dc2dac53e8
  | 5, 0 => 0xfa0b22b5ef72843ce2cad788e14790c3d204f96ecb17515ec6b73912c50e44b4c4efad0fc13f19d5ae94b5a1abded2d698fa57c18c0846048b90cdba8b778fc17923caef78fd1a207167d63b6ce020e06c84bd69657c7a8951914969506e7f2e4d09940e4cae3097463cb7eb3b576e7922616193213471ea208ece9316b4c83a0f49110e0cf263e302a1645a015de51800d48175
  | 6, 0 => 0xec19ac9ce2354b11db303c9fcec1e1d5cb56f506bcaa8a54aeeb5503a7be4e76a2db35a498367241578aea253b576e792c66de410bf0396e058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200400000210000028400000e100003204000000000000184000000001002104000040100003004030040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x210
  | 5, 0 => 0x442464bab4aa49874968746434654131
  | 5, 1 => 0x65144
  | 6, 0 => 0x6466666446466666
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 28 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 28 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 8 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (33, 1), (3, 2), (18, 2), (11, 9), (25, 9), (41, 9), (11, 10), (11, 43), (16, 24), (18, 26), (25, 24), (25, 57), (27, 26), (27, 59), (33, 32), (48, 32), (35, 34), (50, 34), (35, 43), (41, 40), (41, 43), (41, 57), (48, 56), (49, 57), (50, 58), (51, 59)]
def r1sG : List Nat := [16, 3, 17, 33, 3, 18, 11, 25, 41, 11, 11, 16, 18, 25, 25, 27, 27, 33, 48, 35, 50, 35, 41, 41, 41, 48, 49, 50, 51]
def r2sG : List Nat := [0, 1, 1, 1, 2, 2, 9, 9, 9, 10, 43, 24, 26, 24, 57, 26, 59, 32, 32, 34, 34, 43, 40, 43, 57, 56, 57, 58, 59]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 21
  | 5 => 140
  | 6 => 117
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe33e0e27df9bdc80df74eb5ed486bde9bd499829bc5a9bfeb3cb3162a58484a39c1eaca589c670f0859b5958845b9be67d2ca5216ce634b8621364e65a56db741137d8b60ee480da0d1a87170750c4ec014fc477
  | 5, 0 => 0x7bc9885a7b360c1d76cb3d4f72bb3d416ee96c316a63e08d69cb3c2c67fe672b65e03974635f846d63508bcf60c3122b5e1c458f58b1f4e6588b03c45822f41955c47ab154600b52531963d252aa374d507306414fbfa50d4de777ad4d22687f49b983634932500848b114b54703d98f465c86b64586913d448083cf40e2c2a63d2dbb403c55f3473bdc15173a91c41638718e223858689d3805e2a837d756e43570b4643337229532b239c431b9acd92bf97fc22b7791cc27882bf81e9a9d091e43c5491db2d3031c800dc6144cfb0510eeeb950e988a040dc8bd880a4ea90f0a46b3ea0a3568b709b148c206ada57b053ff4f802f57739024a175d01f4bf50
  | 5, 1 => 0xef2b078dedcc4aeded0d3101eaa3bbe7e8f9df0ee850a7ece806720fe5c52f8fe3ac8f3de049e89ddf0170a5dec68442de24a862dbe8d5d3db297d4cd560ac44d36cf3dad31d6ec4cc1f0128c7f3e990c7a7fedac6d5942dc6a21a19c308708fc232fe10c1b308e7bfddce8dbd9d9b85bbe54403ba506588b437c387b3e498d4b1591820b0723cd8afa0b5beaf799cfcaec7bfd4ae877c75ae6d86dda99c1144a94f56d8a668c7f6a1baec9a9f7d55f99eabc11a9da0603b9caf6bac9b55648598efb2e297a70ec595cd739c93e425fe9398db139330c4ca91ef8c87914df98c8a3303158823e42e871dff6d8687f43b8374c3058066dd527f9750d27d0d7a9f
  | 5, 2 => 0xfec35a75fe3c271afd71b44cfc07fc50f8ed7376f881c7fcf840a0b2f630f00ff4ca37ddf2a22452f0bf460bef547bd1
  | 6, 0 => 0x8850daf3883e11d2883d248688352f618823e42e8747e981812576f37cb1d5ec7b602fc3751e14b67504d45e7493c4e072b8b3546dc3019c6afbac78696d0a1368420393670c46a45f99a3845f90f1ee5f4ab62b5edd3ff35e63dae35e6198e259092ccc58f1d00356fd873c53f08e06519c681a518fca974faa48a44c33872a49d2c3bb48d48d6a46fc9e7344c40fa4444d4f883e70bac73dffed743de9876c3ce606333b8c16fc3483af6e344e528932263efe3060454f2f4793972c72e1272adb6a2a278a8cbb23e5bb8620a80f5e1fce03491c2883c71bc5544f19c45e541742376015c5841215862d3b14fef9e0125ffa720fb6f6d10a625f7c0447e247
  | 6, 1 => 0xff7f26a1fd61eb87fc8adb6bfb19a5faf9d48034f7ceb243f6194ea3f18240daf0dd32ccf0dc2aa3f0a9b8b8eff65784ee82f3c0e7066a39dd36efa1dc3b20a1d88f1b14d82603d4d6e04b7ad5fe7452d579ca03d50c53cbd4ec02b3d3d117a3d2dbdfc6d0c36bd4ce10085dc7a7fedac5dd817cc5700b44c5564e21c1a9de74bffd4df6bf8fd7bebf660ad7b840471ab7d2d0e2b1259e0cac2d6267a9e7fb39a576a76fa4705b8ba3ff4a9ca3954a7ca2bbd5e8a24e5fb09f150c9a9e068e3c961dd61192590b099257979f8e3b86a88da57248
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bcf7e460ec7c13f32bc5f363eb23cce009374a8b29113e5437d6da2187407ca1a6ecbae4343cbfcf310478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000505f0f0f0f05050505f0f0c0c0f0f0c0cf0f0a0a0f0f0a0af0f0e0e00000000f0f00000f0f0000f000f000f000f00a0a08080a0a0808
  | 0, 1 => 0xf000f050f000f0500000000f0f0f0ff000c000f000c00a0a0a0a0a0a0a0a00f000a000f000aa0a0a0a00000000505070705050707f0f0f0f00000000
  | 0, 2 => 0xf0f0a0a0000000050a050a050a050a00000000a0a0a0af0f0f000f0f0f00a0a0a0a0a0a080800f000f000f000fc0c0c0c0c0c0c0ca050a050a050a05
  | 0, 3 => 0xf0f0f0f000005055050505050505050000f0f00000f0ff050f050f050f05500050005000500000030300000303f000a000f000a00f0f0c0c0a0a0808
  | 0, 4 => 0xf0a0f0a0f0a0f0aa000a000a000a00f0f05000f0f0500000020200000202f0f0f0a0f0f0f0ac0d0c0d0c0d0c0dd0d0d0d0d0d0d0df000f030f000f03
  | 0, 5 => 0xf000f000500050000f000c000f000cc0c0c0c0d0d0d0df0f0d0d0f0f0d0df0f0f0f00050005f000f000f000c00a0f0a0f00000000d0c0d0c0d0c0d0c
  | 0, 6 => 0xf0f0f0c0f0f0f0c00000000f0f0a0af000f000f0a0f0af0f0f0f05000500f0a0f0a0000000000f050f000f050f00f000f000f0f0f005000500050005
  | 0, 7 => 0xf0f0f0f0a0a0a0a00f000f000f000000000000f0a0f0af000f000f00000000f030f000f030ff0f0a000f0f0a00c0c0d0d0c0c0d0df0f0f0f0f0f0c0c
  | 0, 8 => 0xf0a0c080f0a0c0850f050f050f050ff0f0e0e0f0f0e0e000000f0000000ff000e000f000e00f000f000f000f0ff0f05050f0f0505a0f00000a0f0000
  | 0, 9 => 0xa0a0a0a0a0a0000a0a0a000a0a0a00f0f0f0f0f0f0f00f0f0f0f0f0a0f0af0f0f0f000f000fa0f0a0f0a0f0a0f00a000a000a000af000f000f000a00
  | 0, 10 => 0x5050505f000f000a000a00a0a0a0a0a000a00f0f0f0f0f0f0a0af0f0f0f0f0f0000f0f0f0f0f000f00f0f000f0f0f000f000000000000f0f
  | 0, 11 => 0xf0f0f0f0a000a000000000000f000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xa10095404280124080450042804500404345004100869341010012410088904101478c4080400e410106804101460b404045094100400740c14201406080804
  | 4, 0, 1 => 0x1010c8041060201410100894085c080410088964
  | 5, 0, 0 => 0x10080a218a202011869440508646288280461a5040509e1ca20282403142842e0462880a08f12522305123aa181113c4941011868729f040488c50244f1d1ca2011c226d400808040208043461a5
  | 5, 0, 1 => 0x40489e2aa088a9184944020200f2830a0808c510080a818a093914c39442502446288040462450a0808c2aa201213c4944230a04628004045004100861234a14101147944113c48ea8202305005
  | 5, 0, 2 => 0x101410c5ca080a11479440222305a812230e955040508c1ca08c911839440202b46282023051a50c0888c24a18202024540911478ea88580809e5101408c0eaac1012231440504a862860a0809e5
  | 5, 0, 3 => 0x49c88a4ca0809118d941352230aa880484612568080913ca201013c6943020284f28266446125100888c64a2011118c54b8222309288044533050c0489e3aa20c020231440202304a8604bc89e5
  | 5, 0, 4 => 0x10080b918a1812f22315c0804346282028460a5101420d18a08c9118294a05023072880a093a65105028d18a18101227944014278ea88580808c510142014ca18282023142821a3072886e0868c5
  | 5, 0, 5 => 0x444f121ca2011922794405740462824ecc8a65100879118a213914c755a0202446285043090e50c080a118a0998122794b820244f28804bc89e50a0998118a180911875440508040285080460e5
  | 5, 0, 6 => 0x100868c00afc40508054282022802880a0809350c0809118a446123a3944014230ea85043460a52e08c9118a2011118f941012231ea880a106125660488c3aa2013c227944140a3092880a0863b5
  | 5, 0, 7 => 0x101008c00a2012723194282182892888a080805101408c88a20282863142820278728828046005100a11118a202821a7944025e446285080460a50d0410122a208c018494101180072940a0460a5
  | 5, 0, 8 => 0x4446122aa1010122554402180092880a1009e510080a83ca2128122794402232a4a88052088c5044451e24a20a05027944024030d288051c08c5
  | 6, 0, 0 => 0x100809119118005040460e5111428202318202024460a600202821a3141012230f0e6982010122318401223131d6280809118298405040460067e2011118499f880808091611041012231840222309496962011118498402024531e6
  | 6, 0, 1 => 0x2028218494402024464f61009381229980012230e8e51014101186984022230f126100809119398404040489e61008091186d80080a1008c5105010122798002223051250020a0502314402380488c600080913c396688040488c6
  | 6, 0, 2 => 0x10080bc22318008223091d5040488c14798308040489e6040488c24398127024460e6100809922318404046488c61008091191984510444612610088ca18499f88040489e61008091194180080444f125085c10122319f880a0808c6
  | 6, 0, 3 => 0x96201012231840202446076002028202794001223051d50018101227944020244630610093911849800202446155002010118014405040461e60c0809118798423040488c600080911479690804446126001410118295f88024461d6
  | 6, 0, 4 => 0x2010142796908040489e60020101186940080244f1d5a4202820231840202446556040488c4c39810122305126049c09118298308040488c610080a11879aa08040488c6a620111184984012230f1d610141011a31840202446496
  | 6, 0, 5 => 0x109c09118758402024650c6280809118398441040489e6a62010122798402035888c60018101223144022231312610093911899840404048a66a420091187584020244f1261009381227984370a0808c6101410118498405049c08c6
  | 6, 0, 6 => 0xb220101223184140444612610e810122318002223090e51008e0122798008040508c500201192231440202446586040488c14998202024460e61008091195d8008049c8a65702028202318451040488c6049d98122318401223091d6
  | 6, 0, 7 => 0x4040444612610080913c6d840504046266a62013c2231800804f088c5
  | 7, 0, 0 => 0x4020244612610093812231a908040488c6002009118754008040489e5002028202314402024461e6000809118295f88040488c6002011118494404040488c6105010122318002024460e510080911899a988040488c6
  | 8, 0, 0 => 0x8040488c5
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7ff864a7c7bfdefffffffffff00847857e294383cf81429e6d6
  | 0, 1 => 0xe0f3e00007fbdc003cd815ebe7def1f0c1fd7a804217ac3253ffe0108
  | 0, 2 => 0xfff008450a80078003cdadfd5ffe5af5f3ef78f860ff0732ce4bd5ffe1
  | 0, 3 => 0xfff0084285060843d40eb4bd5ffe1000000007080420383cf81e3de6d6
  | 0, 4 => 0xaf5f3ef07079f03c2bf14a1c20108fffffffe8f679cf47b3ce61c3e7c8
  | 0, 5 => 0xe0008078f060df0733ce7e3dfef7fff0c9487079f03ffc02118399672
  | 0, 6 => 0xffefffb8007fbdc383cfadffe0108af5008478f860ffc7c3cfea141821
  | 0, 7 => 0xffff3ef78f860b4003cdac1c1e180fff0c9fff57ff970732ce5fffffff
  | 0, 8 => 0xa14f36b78f860ffffffffe02a001a0e0f3e007079f4bc2bf14be15f8a5
  | 0, 9 => 0xaf5f0c657079f13fffffdbfffe7defff0c9ffffffffe854003c1c1e7c0
  | 0, 10 => 0xc1087079f02bd7cf91fffffffffffcd6ffff9f23c7ff17e0000652
  | 0, 11 => 0x3fffcf900001837
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2f0118fffff8c7f73fc61fa1fdcefdca2007c07e003fc3ff815a14400
  | 0, 1 => 0xffffff88002effff43fc015a145ce0000007568510014bd77fffff4400
  | 0, 2 => 0xfd0a2002902e838000039dfe1ffc0ad0a200007800ff1732c615bf45f1
  | 0, 3 => 0xfffa318a97ae8c41fc0fffffffff15205d000118073ff43fb81fb94400
  | 0, 4 => 0xff0ffe756851703e83f40000001ceff0ffe762fe58c75ff7c63fe7ffcf
  | 0, 5 => 0xff0ff00006000c31737c63ffffe31fffa218ff87f802b7e8801af9be30
  | 0, 6 => 0xffcfff80002e73bfc3ff9dffffe00ff0a200017808fc03c07fe01e0031
  | 0, 7 => 0xfffa2e700780000001779dfe1fc0002f00fffe87f7031ff2c63ffffe30
  | 0, 8 => 0xfd0ff00297ae8fff73fffc01e003ffd0ffe07f87ffffebff4635014000
  | 0, 9 => 0xad0a20056851703fffff81fffffcefffa21fd6fd17fc000001dfe1fdc0
  | 0, 10 => 0x5d18ff851702b428b81ffffdceffffe007fffff03e3ff07e00003ff
  | 0, 11 => 0x3ffe8b80000003f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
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
  | 4 => 14
  | 5 => 145
  | 6 => 207
  | 7 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb0a0433d9e11b76b798e476afdc5b04a320f95c81615e855c2d58e34d40106138c38db72a0c3d79184b7c4116f19ea40f0b71fc07b20e3a
  | 5, 0 => 0x7bf4df6978d05f0e72b8b354715d64c87131ddab6eecf4856ecbae43699167cb68a4bde05f26cc2d5e3585e75d722aa55a73029859d7514a599dcdbd57cf96ed57a28dd3556e89b053f0659d53df1a6a531edaa052bd6068527000815158912448eb3d95486d0c284681cc0645107b9544f886f040f40dd93e73e9903d8a7e9e3ca3a356393f07b2372a7c5d36592b57338667e632c77ce02a3a5d1529de22a227aed376253c66e61fcb251c1fc687291d4b00d319e9044f1644efd814554aac139abff410ea060d107f45e00fb50d6c0f0260ba0e02395c0bd39cbb09a2140a0926ba99076bba990756f21106799a120658de2f028d044001e47fac000988c5
  | 5, 1 => 0xe4fac21be132439bdc62f8fbdabd96f6d97fc8e3d7dce10dd677e492d4e27b33d4d13000d3bba5f7d2d3d01bd0abdbdfcfcce195cf7e460ecc4f820fcbdfaa51c95f21bec7c13f32c63ad84bc5eeb8e5c5e0b045c58fb670c4034cd6c3e5d254c2606500bf65ff26bc986908bc4645fabbb18dc0bb259a63baa35e24ba446ebeb5bb3732b3b99276b2935eacb292bd3ab23cce00b12a749bb1259e0cadc72417a8b535fca5d3dbcda44a51509e3d16699de422559d0eed7a9b397c4a9363351692faf80692949db791715b769113e543904a863a8fede01e8a730b7f83f6043582d990a88108e5de80fb9e5b7fe05c9a7f7fb8ca7daeae6a7cbb39987cb1d5ec
  | 5, 2 => 0xfef76155fd82ee1cfcea80f1fb02c9d3fa0df30bf8c01b92f5c664aaf4a8dc1cf42597fdf234eb3cf223f341f0fd1e05f0a9b8b8f084f952eff65784e97dba26e62e0954
  | 6, 0 => 0x4268ba3841a37f503fc300563f6479383e7591563d6f1eff3d45a29b3cfbeaba3a9ef4f83a86e47f3983e33f396d0f6e385ec8e5380242eb378eeb7936af15f8362c809033a9b2a931b0089231a80ded30d9886e308138b12fd1e49d2d2ec19c2cc6a8922b7939922b11d46e27a96b342571bac02407673221f45fcd213b33882092ca611f67255c1f65d2121e4484171d5d7cea1d328cd31c69f4651c311d641c2d5a561c2b91e01afd6b9b1a4d736b15ba0beb1550288014ecd21f13ccb4d5134e83c4128d66fb1227ae880f87332f0f0260ba0e6d31dd0e5af45c0e310d2b0bbb604909310292090c821006b4a15706a72c5f0387678202ba013b01e47fac
  | 6, 1 => 0x8eebea598be91fc38a001e738902944a881a6c7a82d598f58114018c806d0a777f95e64c7ebb14a77df8043c7cdff2217c8bfab27bb003667990861f76ae9709766ca3b6734caeea730a829271f4eae17010d4096daaec266d380ad06b26dd0e69e39a5d68b6b4d4641c84cb61acb0385fa23d215f9e7a135f5742815f4421ba5f2fdeee5ebcee5f5e6e8b585dd032dd5d0e41fb5cf4d2525ccf1b7f5b25c004592b2ba858550ce053de03915366037950fd74fb501b71054db527d74ca2224f4c2eb4744c0bcfb04bc13e3c4b7aca9c4a25c1144a002b7b49ce25c8495a244b494e4b354928d854485e7ca747979cfd4638bc0343e5a6ea4370c8e142ab3da9
  | 6, 2 => 0xeac8395de63fe7e1e5ece2a2e59d0667e519d867e3671ea8e17805f1e13f0746e0908fa9e021f484df9b2bafddc13115dc502ae6dc02bcbcdaf47542d9ec5d2dd7735298d6dc53aed413f5b4d39940c0d2502e8fd0b1d339ce1d5439cdeaa29bcb3c9edecacf28a6ca1aedeac90664f8c84a408cc4261685c0b515ecbf67a6ecbedfc812bd59f062bc5f363ebb78fa15b8ac1506b81bfaa1b76cb34fb6285ee9b3e83135b381f3c6b1857134b0b5f857b0a92a8db0895a51a828d88ca3f04d9fa30732c0a2c94220a01711039db9a0939dae82859d1f6fec9b397c4a985a0a27968af44e95f17ba9949eeb8493621e3d92cc13e3925c6e2e907948c58f8041d0
  | 6, 3 => 0xff8168a2fef79a7bfeea19d2fdd207b7fc34942dfba20aa8fb02aea3fac9d792faa9b50ff9248aaef33df63bf1098be0ef6113a7eec460d1ee56ea99
  | 7, 0 => 0xdf9b2bafdd329d31dabd96f6bc640ccdbb341e12b5f0be62a967b5099d544d8989a9dbc07a230fa478f12a1a771306256cb2dc48638b81de5bafac8c4638bc033d5622630f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40804400000084080c05100400c9200208804000002840800070808080620040980400d100880000010800280e20000000004c1028801a020900000c010220814400000284040062880800000016000c40080018801000710021080200601004010031480608409003408120040004400000000002062900b0040202
  | 1 => 0x1c20000214401020310000048102608044004100880000400812040e200209804000020440180201000000e1026080c400410188000040080000c81022081c4010031480022031000000a1000101c4000202880000640808000210160014400001004082007100410c920000010204c00088000c0710000084100
  | 2 => 0x102202003044000062880000c91000000c20000300400002008000041100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x38a12203060e182840608080
  | 5, 0 => 0xa80f903c74d1a386cd19305c8162a4ca0204089920c4480f1c3460b
  | 5, 1 => 0x563141a5478a1e3ca0f0d284d4820aa1396046812608952230441121
  | 5, 2 => 0x66758324e54a8246c4d984ea4a9660a0a215eb098e5cb45ac1c08e8c
  | 5, 3 => 0x28086823265c272cdda1360acf0e4a09b236a91434508908d0aa868c
  | 5, 4 => 0x2689959b7af063b04a9d1572e5a1a
  | 6, 0 => 0x811218c84d89997e55f907e09a3e584c14104fe01e1cfcaa87c3098c
  | 6, 1 => 0x1a09f3486e61b42afd61e8b0cf0c26089ac18089a8270c6021a5610c
  | 6, 2 => 0x8c4e1152712193840941326b09c2863200c504c61326d86137f14619
  | 6, 3 => 0x18b098c2a40610260a11518541022ab098c184dfb62b0c99a330899a
  | 6, 4 => 0x1a30abf191a2c21830aac844c9938c4cf133cfca93184cd0c2ab20c3
  | 6, 5 => 0x864c6436cb098c8519643591063f04d06102ab07158701b131c31f43
  | 6, 6 => 0x10c6c22b0e19a82b0d0c04fc747
  | 7, 0 => 0x4c9820408102043011326301021808102
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 140 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 140 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 117 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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

namespace S_61
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (33, 1), (20, 4), (21, 5), (37, 5), (25, 9), (41, 9), (28, 12), (29, 13), (45, 13), (16, 24), (25, 24), (28, 24), (25, 57), (29, 61), (33, 32), (48, 32), (37, 36), (52, 36), (41, 40), (41, 57), (45, 44), (60, 44), (45, 61), (48, 56), (49, 57), (53, 61), (60, 56), (60, 61)]
def r1sG : List Nat := [16, 17, 33, 20, 21, 37, 25, 41, 28, 29, 45, 16, 25, 28, 25, 29, 33, 48, 37, 52, 41, 41, 45, 60, 45, 48, 49, 53, 60, 60]
def r2sG : List Nat := [0, 1, 1, 4, 5, 5, 9, 9, 12, 13, 13, 24, 24, 24, 57, 61, 32, 32, 36, 36, 40, 57, 44, 44, 61, 56, 57, 61, 56, 61]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 6
  | 4 => 78
  | 5 => 314
  | 6 => 210
  | 7 => 23
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd225a05da04e78db8e64699b4a8d8d8139a661f81641ff10
  | 4, 0 => 0xd0fb5161ced0c4b3cdf2d569ca45ac24c585e7b8c343f40ac2ab44fbba7ce40fb653c556b5507070b529b552b06a98a5affdde5bacb5fdd49f5cd5b898e52c04982cc40897b5882193ed60c193894ad29354010593314bb08f461d9c816989057ba1caec77040540726c14a36f20ac466e0332a7685bb53d631eaebd5fc76ca85c61211a5b1921fe59bad3725735686054e3d7df4fc814104c4b37a348e94d2843e0191a41ebb2033efe757c3dc812003da852433d68cac733bf5cd6316f5ccb2d64f4f42b54fd3c21c44216201b0a261e29471c1ca1ce6718ab77941594fe8713008b4d12b9e6fe0fde1f8c0cd4f4770440abe203a7fcd3024148b50218c982
  | 4, 1 => 0xffa9f0a0f9d17629f948272bf80cc1c3f2afd7fef0c476ddf0c35617ef6f3cbceec87280e98767a4defed758dae5226dd9297be0d6e846ba
  | 5, 0 => 0x3bb0bb333b520a7b3a63ed503878328237c4c45b35b7630d35b560253466969734421b7c300a6cc22f3ffb042ca064922b547def2b0ba0472afe16d02ae5b394285a208626cccf692594ed48255aeae324469cbc23bbdd152395a6c322c0355a1eb969371dd4eced1d7876931d471b4f17c58a98179f9de5144b2e1f13ffe50312629765115e582411209ddf10c8f0140fbb749a0f4400550f3139be0f0b55500eaca4980e47204e0dfba7f50db6daf10d9cf73d0d8ba1c60d71f7ae0bd2cc9f0ba509c20b48de8b0ac31f440a5bfb470a2d17ef0a105bd409742842086197ff08290f78073683db0427c087040c586403f026fd023e63da0186dbfb016bd49c
  | 5, 1 => 0x6f4f54016b76af486ad2be1169c0ccb76912628c674622a867042e0b66e771f066ad73996577160b640d99f760c210d25ffc37d55fae814d5f41c7035ee3164b5e5df2175c093e525bf9e67c5a90a01e59dc2d9659906e7d58c2c6fd5876d0fb57b6c82557395e09564ecdb65559040f54d08b475494f625545f861053c8ccdd5374f5bd5264524151b369014f08a7674e52ecda4d6b76254c70d1fb4b1521c64798b629473a057146f970c945a9e69545816c3d44e4ee3144602d784331496943039db142d298b142cd337a4297e9ad4275345841b34ce141392adb3ff8c0b83f0db7943e9a939e3e8a06443e39eeec3e34dade3d1e1ffb3d06ba2c3c0cb15c
  | 5, 2 => 0xa50a3769a4869feda427ef35a1f3c0a6a14e173ca0085f85a0073ebf9eec12c59e8a62fd9e30d9359e1040f79e0c5b289debba6f9ca743ae9c03e5ed9be9041e9bb208479a94785a99c0afb298a4e0c1949bda779412fb19924cfce891581409913005408e42c0008c88cb6a8c1711208ba956998b9f46bd8b59eceb8afb3c338a290b15891c19b88850559e8821643a86942575862c2f6285da192184a79e7f84546dd48430af43840eef708096c614803f3a0980145ab97f974b767e14ad5b7d5789437a4029fd79a1d90b798994cc797b1ded79307ca27803523e77ac95e074f9baf173388c677287dcb272292bfa71ef2da371b0435470da14966fb4637b
  | 5, 3 => 0xd483abfcd4063ec3d3af844cd337a136d06c9855cf5ef2cecde6a3cbcdc19548cd37041acc600099ca0e2c82c9fb638bc7ef603cc65c65a8c6242583c4a64b39c3f543e7c391ac0dc2cce36ec28aeed1c26e32b6c24e2c27c24473f5c23b8a7fc1fdcfa6c1e2531bc1775215c168542bbf945abdbf220834bda3834cbd708164bc18dd1fb9e4b2ddb93398b2b90965ecb7dad59eb599dd19b524fb9fb384948ab325e3d2b2ebe57bb2cd8ad6b2301a2bb185315db153f9fcb142551cb0b48baab04c0bd9afed595daf37e60aaf112aecaeedd948ae661e16adeb1307ad52f39dab7def33aa19e6b7a9df8752a88c0fd3a885979ea750aa6ba6e58fe0a6694127
  | 5, 4 => 0xff0bfcb8fe1d05b6fd544cf5fd3d3714fbb50cfefbb29d43fb8f204bfb19ee34fa1123c3f99701bdf8d8c54af840163bf68ec198f52e8b6df32401c2f254b374f12f9aabf0ea1135f0229b3defd1bc74ee425e24ed0bfaa8ecdbb786ec9530f8ec489d3dec24d236eac66b09e9f72165e8bab34ee893f830e8354778e7fb4921e79dd1e6e6adbb8ce55b6f7fe4b62716e3e339b9e33236e1e3161dfde303457ee1d7f0c0e162d8d0e09cb756e04709dfdfb45692defe18c7ddbcb15fdca8dd9cdc421de3db463241db1e0c3cda2e9f5fd9b01984d95168ccd7b95473d67790d3d5429ab1d53d5d83
  | 6, 0 => 0x4e2ffb6d4e2887e54dce4ba54d74c1dd4c65983e4c06e7864beb2c564a751f1f492d0f8d48cb8ba94798b6294779459b470002204637ada7456c2c504441741443e2c35c43dfc31f43bf601d43bc545e4356e3c142f8330942e5c3df42871327420269624108eb63401e5b103fad3b2e3e0a75e93aed3f413a26d96d38481177382d598f37d9ef1635abe04d34d6177a34421b7c343d686b33eb87273352d81832d208542fdaaebc2f9ed8a72e5cb2342de2902e2c9b71eb29ea52e6285a2086270d52a324a78eaa246e29ae1be960571a81b71a1351829f120450360fc4edaa0f699aad0ef334200b8b0e6404c36f2003d8decd03b5e5e9018aaa500182928b
  | 6, 1 => 0xaaf8f5a6a9550c6ba93cae5aa05639b7a02df9dd9ff788ff9fbd8aa89fbcd9fb9f6683e59ed5c8239d5df0fd9d1db10693fa0fbe9360afdc92761f899132a113913005408e58c91a8cd8e3ec8b84ec7a8b7f2d768972880788ab1481857113ac856ec4e784868359827b89de8268ca7381357f0280bc606c802e4f707fb080fd7df505407d0dd7437c198fe07bdf91897b80e0d17aa3c063793fb7e778a708d87803523e77e32820747577fd72d594b57276daf270ac3cd36ed843656cb46a0c6a00ee966877815a67f910586711cf2a648c8d736455fb335f31420559e07bb9595dcf5f58b4109957c9804656955d3e546d316053ef87fb52207b5e50d3b5b0
  | 6, 2 => 0xf3dfe92ef21735f1f0f73589f0bdfbf4ee30414eebdda1e5e97b344ee8bab34ee85c0296e828ad6be822043fe7ad1545e7146636e708ad03e702f0b4e5b63f85e5822a9de4f948cde23bf65ce236a178e0a604e7e0632a72dff5a6efdea8d90cdb02d8fadaa42842da4f88efd94f56b4d8d4ca31d8b6a7a5d7ca5049d7ae3765d5faf238d53d5d83d2cb44ded21a5b9ecee006cbce0c3e23cd133ccaccf06f32ccb48c12cc003137c9f928a4c9dab419c99fd69fc7d0788ec7a5af52c7902569c7097340c6cbd1a8c6597ed7c208d707be752266bbb03a6fb79a6cebb67a6c83b5810d73b36c735ab350410caf7648c1ae8bb86eae1a988cabd57362ab5134f3
  | 6, 3 => 0xff343c92fd3c3506fd0694b5fc32b63ffbf13dc3fbdcfa7dfbb4baa3fb7e49c5fb534a36fb439ac1faa50d48fa590a6ef8a471ccf71871dff6d67d42f6b9c127f66afed4f4a6a8c5
  | 7, 0 => 0xe8865fd0e3c1d732dda09adcd56418a1d3b21256c7ac3e4dc57e2f84c2a4578bb9bca21db479dde1a323d1d68cff9f0a788d0285782e51cd755479d46921a5eb6888f6dc433ec291390efd9130ead967300049142f8f29321944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cccccc00cccf232000032320000cc00cc00cc00cc033330000333300008c008c00040004032330000323300008888888800000000033003300330033
  | 0, 1 => 0xcc000000cc000003232323232323232c0ccc0ccc0ccc0ce200220022002200c800c800c800c80111111113333333300cc000000cc0002323222201010000
  | 0, 2 => 0xcccc0000cccc03332333233323332c8c8ccccc8c8cccc10133330101333304000400040004001010101010101010000cccc0000cccf333330033333300
  | 0, 3 => 0x8c8c8c8c04040407232303032323030cc00c800cc00c803322332233003300c8c88888c8c80003333333300000000c0c0c0c0c0c0c0c2222222222222222
  | 0, 4 => 0xcc008800cc000002211221122112211c8c0c8c0c8c0c8c3300330000330033cc008800cc008803232323232003200c8000000c8000000101000001010000
  | 0, 5 => 0xcccc00000000cccf333222233330000c8c00000c8c00003322332233223322cccc8888cccc888b300003333000033c800c000c800c003230303032303030
  | 0, 6 => 0x40c040c040c040c133013301330133ccccc8c8ccccc8cb233323332333233c888c888c800c80303300003033000000cccccc00cccccf300330033000000
  | 0, 7 => 0x4444444444444445111111111110000cccc88880000000323232003232320004040c0c04040c0d0101010323232328888444488884447232323232320000
  | 0, 8 => 0xc8c8c8c8c0c0c0c3333333311111111888888888888cccf30033333300330000000000cccccccf0333333303333338888888888000003030303030333033
  | 0, 9 => 0xc0c0ccccc0c0c0c333333330033000088cc888888cc888b32233220000000000000000cccc888b2323232000000008800000088000003030303330303033
  | 0, 10 => 0xcccccccccccc0003333000000000000cccccccccc00cc03300330000000000c0c4c0c4c0c4c0c5111111111001100cccccccc44440003333333311001100
  | 0, 11 => 0xcccccccc0000cccc000333300000000cc888888cc88888b333333322222222c0c8c0c8c0c8c0ca22222222200220000cc00cc00000003333333333000000
  | 0, 12 => 0x88cc88cc88cc88cc02200220022002200004444000044440003300000033008888000088880002222222222220000c0c0ccccc0c0cccc000000022222222
  | 0, 13 => 0xc0c0c8c8c0c0c8cb000330030003300cc00cc00cc008802200222222002222cccccccc04040407333330033330000c0ccc0c0c0ccc0c3333220033332200
  | 0, 14 => 0x8888cccc8888cccf030313130303131cccccccc0044004510011001100110000000000cc88cc880000000003300338888888888cc88cf030303030303333
  | 0, 15 => 0x88cc88cc00000003033303330303030ccccccccc8c8c8c9111000011110000cc00cccc000000000331133003311338888cccc00000000000222200002222
  | 1, 0 => 0xcccccccc00cc00cf300332233003322cccccccc00004447333003333330033000000cc000000cf30033003300333300cc00cc00cc0003322222200000000
  | 1, 1 => 0xcc00000000000000033003300333333cc00cc44cc00cc44000000032323232004400440044004703033303030333000cc008800cc0088000000000003333
  | 1, 2 => 0xcccc0000cc000003333333333332222cccccccccc88cc88000000033330000cccccc00cc00cc0333333223333332200000000cc00cc03333333333333300
  | 1, 3 => 0xcc88cc00cc88cc03322000033220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x60109304050830706013050201304030130201003
  | 4, 0, 0 => 0x41d0e014041c0b01404051b014040f0601404050a1241a191817404160b014050e0a114051501114040501144040501134040f011240f0e01114100f0e014040d010c404050b0a4
  | 4, 0, 1 => 0x40f2801404050e1f404270e0141a0419264040f2501404070e014040b0100404241918404230e014040522014040f210140405012041a070618404051f014040f1e0140405060a4
  | 4, 0, 2 => 0x2e050601404052d014050b01114040e01094042c0b0142b0506014041e010041a061809404060100404051f124040f0e0a41a2a19184040529014040112004070e011140e0100114
  | 4, 0, 3 => 0x40501364040521014040e0a0043505060141a02180040506011141005060140434010040405330141a0f321841a321831404250100405011211404300e01404051f1842f0519184
  | 4, 0, 4 => 0x405150141a050218404053c0140525011140405013b4040f0b014040e0131404050e3a40405340141a05193940405380140405013742e0f0e014051e01114
  | 5, 0, 0 => 0x1a040f281851a04051945504050d180151a4419181150519180a11505193f114351a0405421851a040f194151a0405401850519013f1151a040f2518504050e010051a0405193e50004050e0a43d0519181151a043218005
  | 5, 0, 1 => 0x1a070e181151a04194d005044c1918005040519184b51a0430193f504054a0b185040f19014951a0e1800115040e18004351a0405481851a050d181151a04471800504050d1843546040f191851a040d18095040e1801005
  | 5, 0, 2 => 0x1a0423191854e04191809557561918005555419181151a0405531851a040519525510405193f5050e4a181151a040f0e3f504471801005500405191851a04052918504050e011251a0418120051a054f181154e040519185
  | 5, 0, 3 => 0x1a231918115042319184351a2c190c115042319180150519010c1151a0405321855c0419010051a045b180051a0407191851a04195a0054605193f1151a040d1859504054a1812504050e06015580454191851a040618005
  | 5, 0, 4 => 0x1a07191864504050b184351a040e180951a042c0b1851a2b0506185051901631151a05196211504050b180151a040f6118504054a061851a041e180051a040f0e0151a042719185040f19186055f0519185e51a045d19495
  | 5, 0, 5 => 0x50e18011151a0f61181151a680f191851a041967665042719180151a0405613f500040e01004042c050e0151a071918115040719184351a04052d1851a0405194d51a0519636551a040d3f005040719180151a050b18115
  | 5, 0, 6 => 0x3d040f19185040518011251a04300e185071918114351a0430196252e04050e0154c0519181151a04194d0950719180111519180011435050e18114351a0547181151a0469180052b04050e015191801001151a04193f315
  | 5, 0, 7 => 0x40506180151a070f191851a040f0d1851a043418005460419180051a0f193f115040f19180a5040f193f4351a100f193f505471801115040f19013f51a05613f1151a6a0f191851a0425180051a05181211504051812435
  | 5, 0, 8 => 0x5c0519011151a040e3f0051a040f421851a3505061851a0442183151a04050d3f51a0419180951a05195a1151a04056e1851a046d191851a050618115040506184351a1005061851a2b0f196351a0407196c56b04050e185
  | 5, 0, 9 => 0x1a0405183751a0405691851a056e18115041918010951a040d186651a051e181155756301918504050e011151a0405701851a07196c1151004050e0150004050b0141a0405183651a056f18115040f0e4a1851a040521185
  | 5, 0, 10 => 0x40519187351a0461180051a040e0100504191800605040f19010c500050e011141a04540d185045419187251a0430191851a0405381851a04051971546040f193f53504050e0156b0405181251a19180911504191809435
  | 5, 0, 11 => 0x510405191851a301918115043019184351a0405183b5043019180151a040f0b1851a040e1831504196701005040f1901635040519017451a040f196251a0405341851a04076118500040501124500405193f51a046918095
  | 5, 0, 12 => 0x40f0e18015000405060141a0f19180951a1918310951a0405151851a04050b3f51a611800115051979181151a051977785040519770151a0405761851a04053c18504050f0e0151a0525181151a0423193f575040519185
  | 5, 0, 13 => 0x1a040f181253d041918005040519017c504077b191851a0419187a5044c0f191851a05196c1151a0f0e18115040f0e184351a100f0e1851a0407193f51a040f471851a040d180c53d0423191851a07611811546051918115
  | 5, 0, 14 => 0x4197f180050004051e0141a193f001150419180a00504193f00435040f47180151a0515181151a047e180051a0405181451a050e3f1151a045d190c57d04050e0150419013f0051a0405181351a2e0f1918505197701115
  | 5, 0, 15 => 0x1a040f195a51a0f19188351a048219185040519670150416050e0151a040f061851a04050b0152e0f19180151a2b1963005077b191811557560f191851a0419188151a04160b18504800f191851a07193f1151a2b2319635
  | 5, 1, 0 => 0x87041918595051918116054e041918005040561180151a0405063f51a041d0e1851a86191811585040519185040e4a180055c040f190151a0d1800115040d18004351a841918095040d18010055704050e0151a041918315
  | 5, 1, 1 => 0x1a04058a1851a0405011251a0f19181151a191831115041918314351a1019183154604193f0051a0419188950419180131500040525014560519188855504050e015041c050e0151a040f1e185040561184351a050e01115
  | 5, 1, 2 => 0xf191801115100f19180151a04193f095056118114351a04230e185056118011151a04052218500040f0e0140419010c00558048f191851a040f211851a0405182051a0419188e51a048d1918504050e188c51a04190c8b5
  | 5, 1, 3 => 0x1a04070e1851a058a181157b0519181151a04050601504050e0b0150f1918114351a040b18005100f1918435041901630051a041962005
  | 6, 0, 0 => 0x1a042c190c51a04540f1918600040519010c500460405193f51a041918005961a040f19183f60055045419185042c4c05191860004050e4a1851a045619180061a04050f193f61a2b0419180061a2b04050e1860405191843916901a040519186001a2b0519635
  | 6, 0, 1 => 0x1a04071918116551a040f191861a040f19184361a04191800116001a0407191851a100419180061a04050e181161a1004050e1861a040f1918016001a04050b1851a040519180960004051901635001a0405196255c1a051918116571a040f19186001a042319185
  | 6, 0, 2 => 0x41918004351a040f19180c61a040519188861a92040519186001a050e181150004050e184351a2c051918116042c051918436001a04054718500041918010050004050e18015042c0519180161a2e0405191861a3504050e1861a045d0f19186571a0405193f6
  | 6, 0, 3 => 0x1a041967180062e040519180161a040f19186361a040519187461a2b0519181162b04051918436001a04051812557045605191862b040519180161a04053019186001a0719181151a930405191861a04051918726551a0405193f600044c0519185001a191800115
  | 6, 0, 4 => 0x5c0405190151a040519187c61a051918115e61a0405193f0061a04051918646001a0405195a5001a04050618500575605191851a040519771861a040f19180061a04050f0e1861a560519181161a04051918836001a040f193f50004054718015581a040f19186
  | 6, 0, 5 => 0x1a04050d180061a0405191865604051918114361a1005191811610040519184361a0519181178604051918011161004051918016001a0419180951a051918116461a04191800666001a04051e1851a040519189467d1a04050e1861a0419183f0061a05197718116
  | 6, 0, 6 => 0x1a0430191851a041918010061a0405191831600051918114355f1a0405191865c1a040f191860005191801115571a0419180060405191843946571a04050e1861a04051967186571a0405196261a84041918006000004050e0141a045419180061a0416050e186
  | 6, 0, 7 => 0x1a04050e0b1861a041918630061a2b040f191861a050f1918116001a040f0e18504050f19184361a10050f191861a042c0f191861a0419180c0065f1a051918116004604051918504050f1918016001a040525185551a041918006551a04050e1861a04191800436
  | 6, 0, 8 => 0x1a04050e18126551a0405195a6001a040d180052b3d0405191861a040f191849657040554191861a2b0405193f61a0519183f1161a840405191861a04560f191861a04050e18006001a04193f005001a04050e3f51a042c05193f6961a040519186951a040519186
  | 6, 0, 9 => 0x1a05191801116001a0419183151a040561181161a68040519186001a040561185001a04050e015571a051918116000405191860557040519184361a0405193f7461a045d0519186570405191801655040554191861a05541918116871a0419180061a041c0519186
  | 6, 0, 10 => 0x40f19180155c1a0419180061a04970519186001a056118115581a0405191861a6a0405191861a040523191861a042c05190c6551a05191811655040519184361a04050e061861a040f19181161a051918114361a10040f191865504051918016041c051918016
  | 6, 0, 11 => 0x40519013f51a2b0405196361a051918631161a04051918916003d0405191851a040705191861a040f8f19186001a0f191811500040f19184351a2b0405190c6001a100f191851a0405193f1161a100405193f61a0519180c1161a0405193f7c6571a043019186
  | 6, 0, 12 => 0x1a040f19183161a2b042319186871a0405191861a05191800116001a040e1800504051918004361a041918000961a042c1918006001a04050d1851a042c050e1860405191801006001a05193f11500040519180a5000405193f4351a049805191861a040519188b6
  | 6, 0, 13 => 0x1a070519181161a04990519186
  | 7, 0, 0 => 0x1a04051918016571a0405191861a040554191861a040519183f61a04050f19186001a051918115000405191843500040519180151a040519181161a100405191861a045605191861a2b040519186001a041918005001a04050e1851a042c05191865c1a040519186
  | 7, 0, 1 => 0x1a04051918006001a0405193f51a04051918636001a040f191851a040519180c6551a0405191861a04051918436
  | 8, 0, 0 => 0x1a040519185
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7d7df93c88f35ac7c3df03e8afb5b05c01203e8afb5b35d41290e0f083f
  | 0, 1 => 0xc203cd03dfdf7feff3ebcfc170d6c0c7c3df0328afb5b3828206cf770ca5
  | 0, 2 => 0x3de8326fdfdf7fef7f7dff83770ca500000000202080105d41293ffaffdb
  | 0, 3 => 0x3ddc3297dccf77ac7c3df03df5f7e4f7f7dffbfff04a4e7329ce0d75d6f6
  | 0, 4 => 0xc7c3df0037adec9e7f3dfe31f00c9bc7c3df03dfdf7e4c203cd002020801
  | 0, 5 => 0xfa280003fffffffe223cd63df5f7f6ffffffff085f364c703dd039ccf778
  | 0, 6 => 0x180c201ce0f083fffffffffffffffff7d7df93e8aab1b3dfc32ff1f0f7c0
  | 0, 7 => 0xca28a42728a2909fffc1293df8f7da08cc2217088f35a3003494bdfdf7fe
  | 0, 8 => 0xf7f69ef3fff2dad35d75bdb1f5f7e40003ed6ffffafbf35d75b939ccaf3b
  | 0, 9 => 0xe7f69ef3fff0cbf3dff7bffdf504a40003ed6fdfd04a4000349039cda73c
  | 0, 10 => 0xffffffffe8a0000ffffdf931f00480ef3abce728a2100fffcb6b7fff25a4
  | 0, 11 => 0xfffc129017504a4f7d7dfdbfffd6f6f7369cf8d75d6e4383c0093ffff7e4
  | 0, 12 => 0x3dff7bfcc05003600000000170048030034948d75d6f6e7f69ef0000d252
  | 0, 13 => 0xe7f69ef31f0a780c7c3df00175d6e4fffc3297ffaffdbff3abcefffaffdb
  | 0, 14 => 0x35d75bdb9cca738fffc32b708021000003cd48000081b35d77bff9cca738
  | 0, 15 => 0x3dfc1293fcfa73cffffdffb28a2909c7d41290e0f083f35d4129017504a4
  | 1, 0 => 0xfffc32ff1f5f7e4fffc1293e8ffb7f001400931f0f7c0383c20ffdf504a4
  | 1, 1 => 0xc2000000e0f083fc7c3df00000f35a082820279fca7b8383c20fc0000000
  | 1, 2 => 0xfa2bcd03fffffffffffdfd8000fb5bffebdf03fffffff0003cd03fffffff
  | 1, 3 => 0xf7c3df4bc80f352
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffed20c000ffc3ff03f20f800fcc3e002d20c000b483000000f003f
  | 0, 1 => 0xfc83e002decc7fea73e1cfed20c6c0b7831f012df3fff00000003f20f800
  | 0, 2 => 0x3401f03ffcfffeb7ff1ffd2df3fff4840e0012133801037c1fffff0ffc0
  | 0, 3 => 0xfccfe006decc738ff83ff03ff0ffc0b4830003fffc000a7321ce2d20c6f6
  | 0, 4 => 0xfc83e002d2fc6c9b7b31fe3ff0c03ffc83fb02decc7c0b48300012003800
  | 0, 5 => 0xfc831ffff20f800b4830003ff0fff6fc83fbdbf2ff83fb7831c02decc738
  | 0, 6 => 0x484ce01d21f383fffb3fffadefc7ffb7831f029008000037c1fffff0f800
  | 0, 7 => 0x4b7ce4252df3800fc830002de0c7c0484ce31c0cc07feb7ff0426decc000
  | 0, 8 => 0xb7b31ce3ffff909b4831ffffffffc00000fffe9df87ffb48300029cc873f
  | 0, 9 => 0xa77e1ce3fffc000b4831bdbff0c0000000fbdadecc000b48300029cf873f
  | 0, 10 => 0xffffe003f20c000ffffff03ff0c000a73e1ce52df3900ffffe003ffff900
  | 0, 11 => 0xffff1ffc0df0000fc83fbdbfffc6f6a7321cfad20c6c0003c0003ffff800
  | 0, 12 => 0xb4bf1bfc0000036037c04240d007c0b4830002d20c000a77e1ffc00006f6
  | 0, 13 => 0xa7321ffa9d087c0ffc3fb02d20c6f6ffffe007ff0f800a7321ce3f20fec0
  | 0, 14 => 0xb7ff1ffe9df8739ffff00252d039000000ffd8000003fb4831bfe9cc87ff
  | 0, 15 => 0xb4bf00029cf8738ffff1ff92003800ffff00000df013fb7ff000000006f6
  | 1, 0 => 0xffff00ffff0fff6ffff0427f2ff83f003c00ffff0ffff003c0003f20c000
  | 1, 1 => 0xfc83000000f07ffffffff2400007fe003c00269dc87f8000000d800007ff
  | 1, 2 => 0xfc83e003ffffef6ffffffd80003800ffc3ff03ff0fff60000ff03fffffc0
  | 1, 3 => 0xffc3ff03f20f800
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 154 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 154 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 154 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 154 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 380
  | 6 => 275
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8aa87e6f0ea1135b8a3f0d3afed595d9ca743ae9412fb1980bc606c8096c6147872cdd666382a8463acbee561e132a35340e8f34c70d1fb4513af7b206899b2
  | 5, 0 => 0x30ead96730643156300049142fdaaebc2fd628802f1fdc6f2e3fd1472de2902e2dd275db2d75a4bc2d3c86422ca49e8f2a2f97ce29d0e71626f70f1d267a9b72266b80a724aa5cf52312171622bf8e6e228ca40f219639ea216bbafb1e2dad211be960571b5d4cf8188723b9169c1cdf165c777014f784ce147a7c8012857f18123dd0c311e8375211a0a48711251b4b1123e39110e189c410360d8c0f2f613b0f21bf680ddcc7a40db01a610c8c71c60b8311020b28b3be0a809d650984487507d3b0170791bb7a0774ff5f0743171b06aa707c067e0ae3064b4e4405ec9d8c051f618004d972d2049b276604192ac503c451b90312c593013a2b3800b386b0
  | 5, 1 => 0x54fa535754f392c7549e0194533cb97e5331d19452bfd07a5275278052207b5e5219bace51c4299b51a634f350ed53ee4f8e41914f702ad24ec4511f4cddbd884b7bde8c4aefcb2d4a2b3b324855afce4813bb3147f6ff1646ccf020466e4bdb45c3e5e6456c2c50451d271d44fd59b4446760c743f1701442f70c7242d29a8941fb7eb641a6179f40fdbce540da7a23401e5b103f6d7f3d3f17f06c3e9dce663e00a22a3d249e433cc5ed8b3cbfab8c3c9d8fd83bfbdf113bc843553b69e60c3a053c9839f7f13d39ec159239994085395f422e39155ebe38e83da237c890db375a6a97372b649f36fb77fa36bf688c352967e634bf80113206cabd320604cd
  | 5, 2 => 0x7f81ee867f1fce1d7c61a92f7c29674f7c02f8777abc2cce79975e757929207e788d0285784a9092782e51cd77dc866677a44e4a774de52875f1a61075ab679d7561ec9c755479d47517cdda7511396b74d5d93d74b91d2274740d2f7436b1e973e611bb71df4529718022f170d8fffb6de6223f6d269e466cbbb0a86c2f9d496a9bb9f1690b0e826827d23966ba0f49665b5e91664993856621603a653667d864b223c364aac6336455fb336381869863418e256322646061fe419460f293576034da505fac538d5f3142055ec4bb255cb8a73e5aad4ff15853f4615844d84d568c5dd7568739e2562eb4df56276a8855d0fa895552437f5552196354fcb24c
  | 5, 3 => 0xacf39e54acb99ffdac5c0e2fabe1ec29ab1db9a8aa19c65ba8d0d2c2a85972f0a7ee708ea7b190c4a73879aea6f1f9b3a6597c81a63beb6ea5f02d1ca52cc5eaa50cae9ea41821baa26d85a9a1eb4378a1ce60f2a13e76e3a13297a79f0388f59d5df0fd9d49f1289c402ab299fc58f099f7fb7b99e8bc5299d4f941996652b998fdb23498d5f418989703ca988f7d0c9833e7369830cc5497ba506e96a96a3f957eb20395646c7b9556f45b9520014b950a8cc49246295291020cb7908fbf909003ac318e01026c8df50a078c47794b8b3321138a7c6c0189c6920d88be90768801feaa8706adea85cd7eaa857f596b845875ba82f3a6b180bc606c7f99f023
  | 5, 4 => 0xd32a780fd31ac599d2b01556d22bf25dd1eee3f6d168bb2bd1204420d10a0a73d0abeab8cfffd675cf554ba4cf2c60d6cee006cbcecc15b5ce30327accf06f32cc4c73c7caf58248ca8a4f64ca769bb0ca5a87dec9ca4074c940902dc6597ed7c5981224c44f5540c3f79baac36b884bc240d00fc2146fd7c1e21f57c1a05e7ec183a263c1812462c08dd8bcc087182cc03186f9bf0e4edabf08475ebea9ca6abea92526be9b0d30bd2498abbc60b320bc276d6fbc20f7bdbbfaae96bb3e2c85b981cec8b8fa228ab673a5c7b63410b7b5933922b581ab2db4e9ced8b4cb9e62b292c988b2417777b229599bafdeb5a2ae192f35ad758fbcad524f0cad3c0a3b
  | 5, 5 => 0xffaad520feeb7f86fed5ddd5fdd639d5fcc537a9fb4ee90cfaa50d48f975f186f9269370f91740cef8dd4277f8ac716af840d258f69e72eff63d68d5f602ae39f5827525f5669328f4eff3a7f4bc1a41f485dc2af1d733dff161040ff062ded4ef380aeaee9b2eecee30414eed6e45f8ec7e67afec719199eb82f204e9fdb248e8004a91e6b34193e5f89bbbe4d42329e3c1d732e28d6eb0e26d432fe255572ee236a178e1042818dfdd0702df852577de47d385de2e4f85ddabad6adcce3172dcc22a69d9e85270d938bf4bd86beb13d7dfd7b4d67f6459d56418a1d5403d63d4f74782d4b6112dd3a27eccd37e4e8d
  | 6, 0 => 0x41fba8d241a6179f4149bbcb412fc6e540a3b386404a676a3ccc34383b801f0539c39dbf399ca66b393df5b337bbfe1836641dba358d480d3537f899352ee47534ff152133054d3b32ebfd3a327c7d04327939dc3110c61a2eddd8cb2e2278742dc3c7bc2d3836de2c3cc1332ae9efc32a00157629ce039629aa03b12962e93a286d092626a15690256e45e724ef504523b7f5d72329fa63226a8f4321232dd12100ebab1a404ce9195f743018e97c3c1886e88916d8fd2116bb6d7315d43e8b145db8a313e1957a124c7d47121598db0e08a3cd0afefb050af9e00c0af490d805cb228a05b71bd005304ddc03b7da4a0275ba3c0274e10c01fcf0900165ceae
  | 6, 1 => 0x7a1ea62279dce42379bff56a799e7086794d83857944351476e61d7176ade485761bee3671be076570235e056e66862c6dedb3126c6881536b5f37666b3e973e6a82152d69393e0e6921a5eb690b0e8268c5b770674d25b66685bbcb653667d864c593d561c1332d61bc536d5f542ded5f3e9b105ee01e1c5dcf7d955cb978645cb0fdbf5c2c0a365b9ff6d75a663c115636ac8654a275ab545cd50b54446cf553fa00c95363749c535cd48d523d81b051b16e5151973ac850825f8b4ecd458b4e47719d4b29f2c94a501a0d49ca3bc9499f19ae494068f647dcd74c473ecbde466690fd45ab9a48444e756c44460e5c44265af944099ede438ca306437d8b7f
  | 6, 2 => 0xbd4d74f1ba5ee3dab9c634cbb750cc4db70e598cb6ac893fb61bbbcbb4e69fc1b4d3ee5bb3df100eb341e3d2b2b79cd3b0b46aecaeea3562ad8e852dac092051aaf972f6a8c1066ea86a7c18a7305970a6e0c42ea6821376a6762fcaa5e25b97a4d17b18a3a83b7da3491945a323d1d6a0ffbe869f9677639f7059159e7bf3929dbc80f79dbadd429ad404d699fbb45f99574d219852f4fe9816f00697d04698974433399673bc87947c008092bc0a07928b072690b5a53b904810c08e72be008d6e38c78c7e9ded8af98e908a4c3b80894840bd88e99005863a0032860fb80c8538e25f8228175680cc67217f6599de7f43bf1d7f346c797e60a3d17bac8feb
  | 6, 3 => 0xee5bd914ee3f4a8eedbeacd8ed448ad2ed04c123eca0c8ddeb3fc7b9eb0c2bfdeaf3f0adeaadceb4ea7f9f28e8865fd0e7aeb8d4e72101e6e6a9fc4be68852d7e6804f56e66f4d47e61f56d9e5537acfe46d508ee40eb87ae3d02452e2065f60dff51e1cdf966d64de4e3a7fde3cdcf9dcbc956bdb4b5afbda226944d8677c85d857ce59d7f91da1d6f5bc3ed6396dbcd614e71ed5b63666d59c4180d51f45a8d35f95c3d2dc5e6dd210ff83d1191397d0da2292cf0e756bca77e055c9ca4074c96b8fbcc771c7d6c73718d2c72d62cfc691b7c3c5ba9f02c57e2f84c5351c19c497efddc1ca31ebc164af82c13e1e8cc0e48d2fc0ca2c5ebe2129a2be12207e
  | 6, 4 => 0xfffcab18fdf10938fad67edcf9419e08f908b37af68c5e80f62dadc8f47d156af4610fc5f3ab496ff353d5cff34c98b7f2f4b397f256cf10f2500e80f1fa7d4df18ea2a4f09884d1f072c0be
  | 7, 0 => 0xe335c3d3e054aec2cc9e836fc50133acc2be4c71b673a5c7938a298175f1a61066c80b75653667d836487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x801c40084008801226010020480200000000050432480000600802040620068804400c932080014071000080a200091804000203880082051001040e200821024000000000000030803140220020980400020188010060100210c020060100400c00088018005100300402002018040000104409800310000000001
  | 1 => 0x64908400c13008020062900104022004880c4004121080000400803404120040814400000284000c051002040e20040980400900088018a031001440a20068102401003248000000001a1402200420144008403880082201000180e200000802008521080192051003240e20064980400122108000001080314c4200
  | 2 => 0x8510000190200001044000060880000c51000001c200002044000064880000c410000108200840188018a4210032406200689084008502880202421002140e200429804005000880102011001040620040908400c50288018a071003240220062980400513008010a0310024006200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x12201070c1428400001030404000
  | 5, 0 => 0x386c00e000001a0064c172c00715284c9000a008901e3830d182c00a
  | 5, 1 => 0x506c72700013000428d974a911a242007200000c9f005cf000474000
  | 5, 2 => 0x1c3530032bc3ae00ad52d580000000ac42a4c3c0291e000080829000
  | 5, 3 => 0x36d142200700196605931040072d007cd942648dad1c6c3300a4c71a
  | 5, 4 => 0x2c8402b540130e767800840e870e0009c821c7981b5a00db800ddb35
  | 5, 5 => 0x38b8a0e24f87862aa4ab01c007040014a3d264800e0e19e1b005c02f
  | 5, 6 => 0x1cc004601140386b121a80804000405c04260020c036fc0307a00c87
  | 5, 7 => 0x54983ae2c2071e1c380001e3801e520021a0020b800000a9b1c5d105
  | 5, 8 => 0x491400080900031b600003e000070a7a0072926c23802e6559b
  | 5, 9 => 0x703804f3d3a6cc00087006c0258000bc6a108da00d61280386a01400
  | 5, 10 => 0x3600d9b7c0112d2540d3d6c09b2e386cf802a14f002c3950e00b4d80
  | 5, 11 => 0x1cbc71402686ab00a930036f8440a544d800000000005cd82
  | 6, 0 => 0x434c02700e4da11c010d86c3abd63664da1014ea9b0150753006469b
  | 6, 1 => 0x1c35080336a99b1adabd53238053420298da865cb6ae00019b238000
  | 6, 2 => 0xb601cd4366ea1bb74cd804f4e99b00869d66d5c00e336138036010d7
  | 6, 3 => 0x6cdaba73770c8d1c02b0e0086a80b201b21000068e008699b1a84000
  | 6, 4 => 0x1d4c7534236e00b34ed9b6c3400d00369d66d5cc991c36d0000d8c80
  | 6, 5 => 0xb4dae1bac6c05a4284058ae36d0d1a0001b6d5e9d942647211c6cd80
  | 6, 6 => 0x6d5e9d76d5cd993264757006eab6ae6c00e3202bd43602e5b003ab8e
  | 6, 7 => 0x7238000366c000420070db0d805c1a029a14e0001b6d5cdd33200758
  | 6, 8 => 0x6c01b1b55b574285b19ae38c8e1b4c019
  | 7, 0 => 0xe1c3870e1c3870e1c3870e
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 1 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_25 roots_25 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 78 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 78 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 304 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_304 : ∀ i, 304 ≤ i → i < 314 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 314 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 210 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 210 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 23 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 23 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (33, 1), (3, 2), (6, 2), (18, 2), (6, 4), (20, 4), (7, 5), (21, 5), (37, 5), (11, 9), (25, 9), (41, 9), (11, 10), (14, 10), (11, 43), (14, 12), (28, 12), (15, 13), (29, 13), (45, 13), (15, 47), (16, 24), (18, 26), (25, 24), (28, 24), (25, 57), (27, 26), (30, 26), (27, 59), (29, 61), (31, 63), (33, 32), (48, 32), (35, 34), (38, 34), (50, 34), (35, 43), (37, 36), (38, 36), (52, 36), (39, 47), (41, 40), (41, 43), (41, 57), (46, 42), (45, 44), (46, 44), (60, 44), (45, 47), (45, 61), (46, 47), (48, 56), (49, 57), (50, 58), (51, 59), (53, 61), (55, 63), (60, 56), (62, 58), (60, 61), (62, 63)]
def r1sG : List Nat := [16, 3, 17, 33, 3, 6, 18, 6, 20, 7, 21, 37, 11, 25, 41, 11, 14, 11, 14, 28, 15, 29, 45, 15, 16, 18, 25, 28, 25, 27, 30, 27, 29, 31, 33, 48, 35, 38, 50, 35, 37, 38, 52, 39, 41, 41, 41, 46, 45, 46, 60, 45, 45, 46, 48, 49, 50, 51, 53, 55, 60, 62, 60, 62]
def r2sG : List Nat := [0, 1, 1, 1, 2, 2, 2, 4, 4, 5, 5, 5, 9, 9, 9, 10, 10, 43, 12, 12, 13, 13, 13, 47, 24, 26, 24, 24, 57, 26, 26, 59, 61, 63, 32, 32, 34, 34, 34, 43, 36, 36, 36, 47, 40, 43, 57, 42, 44, 44, 44, 47, 61, 47, 56, 57, 58, 59, 61, 63, 56, 58, 61, 63]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [34218524540928]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 9
  | 4 => 65
  | 5 => 296
  | 6 => 765
  | 7 => 671
  | 8 => 180
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc3ca82bdbc55b694b3f3359eab5091909908f6d1920bb10c8fd88c4a045532b203529132
  | 4, 0 => 0xeff03852ec6073a9ebccaf32e96ac39fe9625d6fdab3b951da966a2fd4243794d02a83bbcf3f69aec3c9f42bba2da5f0b9626258b06a8b22ac1aeb8ea4971718a0a0c31f9def6dcb9d46dbe09cb095659b8977829360d215911a9cb08e81857688f4eba18861272a8014ea0c7b86db8a7ae21fce772ae22775c1b0096ea39c4e6cbdefa96be3b4f86bd3dde266c776b165498e9e64b5ca275cd9a48a5a9d98df53923805537f85245031b26b4f7c14024ba35f8749139eb041beb51b413779133edc5e0f3ad3718d3a576fd932e2a3b02d01df962a8022ba2351eec01f94f0761307881011d4022c0f95e3ed0dd5a2fe0bd9cee00b92bbe708989e2803303af1
  | 4, 1 => 0xfbdb2c12
  | 5, 0 => 0x34a92e81344c71193320958e33062ff132a6e5d73213216031bb1d403180b501314a4ad230f6613330ba930c2fef4f742d7fbbd42d4406dc2cec2e1f2c42296b2bb125b12a45c74b2a2c1ad229d36f8226f7783e2682760f2305aeee22b2fd2121d642f71fd9e0d71f67890e1e3c821e1b2404341aec10091929705018111c00177d5789172db03b15ffc7bb156c034415340f19147c5ae7147449d913d3c8fc138d4cd01306f97e124f6a3612475f161216649e0db1f2080b7f59f209edbf31096aab430911925d089f67ab07a789cc072a8c5906b84b8906471286060bdf050596b1b70548f9af050e7292045c64e20443d4cd0435be4100df2f2600dd56bc
  | 5, 1 => 0x6ff267bc6f2293f46ea05c346e3b7acb6cd6956a6be6c67e688e2aa366c012fe6557d5bd640d5eb162ed60c562599c4e6227b20c6111077f5ff7b0bb5f8d98b95f46b41a5f0e517f5f0da4aa5f049dd25d355fd55d12a8515d0b61085c8ee1495c18eb185b16d433584147c05747b65654a1be3652aa8cb65140a66d5123574b50e99b134c470ab94be8696f4bd5d4314b1831654ace9ffa4869faa147664095458093f044d88e6c428d70ee425c8ca841c308634193e1f5413945a141124df43fe518f83f2d3da53f1c426a3e0c32e53d786e6e3c3446893b7c0c4e3b09b4853a5ddc9e3930893838f6d84038a7c8f2389f62c2385431f537cb225035b35005
  | 5, 2 => 0xad685394abef4ae6ab5cc34eaae38c92a9e88c33a9da9e32a8fddfeda802df8ea5b623d9a58a6f80a30766f5a2dea315a2bc8a77a1df04c1a1a598a3a128d4019f6eb7be9eb919559d4e9e639aa852de99dedbdc9850a4039336b01790fbba6e8f5478f88ee29a848e8cf9248e1963628c2b8e318b9493338994752c87ef3f20879f59e086aff83186540af185c0467a8541caff8507c9a5846393928462901a834568df8266bbfc821fa90381d285b680abd0427e34f3187db40e207d457fd77c7e6dc87c3ee4e97ae103697a5e4e3079bd280d79090a1378ffc74e78821359771361d17697601d7660223b7591ad9475695a3a73eed472704496827043e9ad
  | 5, 3 => 0xde2c1ebcddbe8ac9dd7a2344dd3c8e85dbd67bbadba98ceddb42b743da068e5dd82fcf0fd7f438bad79e2c7dd6f25496d61e7acad5f2d10bd5999fdcd56e5696d36691a6d35defc4d2bfbab7d1d9331ad1d8ca14d13da679d12a85fbd07131f6d053a972cf9aa7e9cf51ef5fcec7ff34ce49037bce42552dce19dd0dca1f2521ca0c7240c89b0440c749bdfdc667e77ac609011ec451da17c3960528c36ce15bc2304ca3c1cfe266c18975b4beb3ceadbd26ccc8bc930851bc8fd770bb10e335ba5dc66bb8835a59b80df313b80d463eb7f1f964b7ba83cbb76ecbd8b7221012b5694b2bb4b05d31b4027e4cb3f2cf7ab346f793b201a04dae06b031ad924976
  | 5, 4 => 0xfef24c52fe7c7a75fe5e87dbfe2ae5f4fc825234fc2e83d4fbdb2c12faefe83bfaeb13f9fad9e4f9fa726438f6a8c20af6a1d728f6524f81f64ec057f5a84c1af294800df1fd339ef1505828efddc872ed739667ed517063ed2c731eecdfd1f0ec83e133eb6f1d50eb3cd360eb189b1ceac67cd5e7d32c8de438110ae4077ebee270a214e260cafee15e3b0ae0aaa7ffe09e53ffe09855c5e057a203df4de2ca
  | 6, 0 => 0x142f82d513bc49b2138edf6a1324e9aa1283af46125e6b0e122e277611f72f2611c0fa2b11bbcfad11636aaf10c67b07109255e10ffbfffe0fb279000fa681ea0f93841f0ebdbf120df0d4000d5ba9d30d27961e0bd7a10f0bd4dd490bd00da40b9ac7170b2435bd0b18bec90aefd4120a8245710a59cd5109c39d3309b9057a085b2f6008376d5a07d7416107c05fac07790ef0074af86607131c8e06c27f8c06abd12b0694e74a065f1565065981ba056f87a005643f8c053f3f980519e64004e9c28104c05e6b04ab5bb504a6507e03ed628403cc89100377f4e5033f839f0248f1620221804f0203467001e98c240125844b010382b3005a79fb004aa2e5
  | 6, 1 => 0x27313e0d266abb4f259b3a872599efcf259161b3255b801d252fd65e2509af0024ab5be923f540b023db5c4323b9f44923646c79230e1c6222f214b022b89492227c380222463cc921fcc00a21f9100221c1045c2116386d2115cf672090386e2090291d207aabcc20765c6320678b4e201f956d1fae37491fa465b81f3ac7be1f3562471ee6ac961ec89e6b1eb092581ea0bb421e61034f1e39b5061d8608ce1d62911b1d57e0ca1cfd4cb41cea98431c3aaf531bb66fb51b7ce4761b61823c1b60e7e51b2da16b1aee901c1a13433619ba138819af0e9619a461f2197c7ec919497793186bf1dd18166bfe17d8099317cab4f31782a78717499fe115460671
  | 6, 2 => 0x3c22b1933c1cd7433b9ed22b3b98e9f53b70ff5c3b6067563b3a508c3afa10bd393f19b0390ddc1b38aa9742381662d037fbea2337c8003637a5b4b4375d941c375c90a4375440eb372dc0be372b043d371031e0361a99c234cc86403422d947341add37341952af33cc11013344841132eafe2c32e1c76c323b1cd431bda0e331b725bf319dd0513155da7030f65d49300d0d3930003c852fdb59522e9a335a2e8ae81d2e5308c72e3d23e22e2499362d69240f2d4406dc2c7993d82c5259d62b83a60f2ae692402aaa5f5d2a9229d02a7fbc962a65f43629d3e4af29c3cbba299c3af1299160a7294ac0e228c2c7b728b8037928a88fd827d79718276cd462
  | 6, 3 => 0x5196e00e5142bba150bc4b2b50937b7950927a1b50696a09501a5c0f4fc622da4f8b90ab4f5042da4ee23af04ebcbc2b4ea46af34e012b044dd9275b4d9b8d2e4d67eb474d4d036d4d2576db4cefb5474bfb43b24b6c53aa4b1831654a3f336149eadce049b5ccda494ca7d349322f264914b3a84822d9a44815f2b947f5c41a47731445474cbe464715665e46fe1f1246e0968e46817aae465debca45e5c75d45dedc7b4598089a44fd82e444fb087c44e15025442ee5ee43e77a1043b52d4e42ff345e4273376942410deb414e62d6412f9906410c72f240d0e0fb40be460c4083c5113f5ade393f1ef84d3edef2423e19fdd73dcfe9173d6c78043d680c0e
  | 6, 4 => 0x64a908976491a75c6471146c63fd30b063b9603a63b14f2c63a53d2e63834ae5633768826310ce4f630ad4ff62ca522362c266536291505c6277f5656259174361c9c07c6191cc5161846469615369f1607748d56059d6d86046648f5f7f8f745eb6d8485e6019a95d6acc105ceef75b5ca584035c2afb9458eeb7e2589e937857eb2826572542e156e48f1f566791ac5631096f56216af956034d9f55f550dc55dacfe655b4fa37558da682558417d95565c5d754d3b70a54ce84d15485ff02545a0f11544b77e554400159540bc1fe53d4deda53996a355372c3945362cc50533f1dc152cdc40e52641fef525f2d125242b7f55235265d5209c0ad5200dd86
  | 6, 5 => 0x7863c76977d23a9e7739696d772dd38d7729fd87770c4ba37689dbf576775d3f7629233f7601c38d75c7ec5f7576c4be74cd040d74aec778748056ca73cc60fd7310a59972bb70f0723df0fa71f018e871d88cc37113484a6f7f86fb6f70fd356f2a7e546f0d2f326e78edf46d7987716d51870c6cfa83506cd77ccf6c45e8d16c2f3fb86bf5a8a36b9f22c26b8350da6b7e97616b2dc90a6a0d4c9969f7601069d4d87b69bfac186986ffe9696fb4f469216d2968e978fe68ccf70b68a261ce68938c716827da4e67b58285679c31de676102216721ac5866c2059e66ba5cdc669eb7e4666ab58e660e84f565f3c5ef65dd04976576465c655492f9653e0006
  | 6, 6 => 0x8a5f3b8c8a2efe778965050f88e9a3fc88e6082c88d39f5d886d8e8b8833dd938825b57d881c3b6d87a987bd879137488759851c87243aca87014aa686e6ffce867bf6978654edbd860a990085c88b45855684ac84f0555884b1ef2d84a9eae584a5f0ed84588b9d843edf248424868583e633d483abe2d4838e157382e5003082c36d4e81e51e22815026b3813969b280d738ac80d5aebb80b5cbfe80a44ecc804374357ff7985f7fdb783e7f2c54c77e79ce057e70de987de188a27dd3d2397d523e387d13a4637cd3ffa27c93be3f7c2933727b7f2ebe7aee2b047aa52d247a32d55b79692025795e1f51794ca21f791f370179122a8578ebc78878e7c8c6
  | 6, 7 => 0xa28f600aa24d6b79a24c6801a23e12cda1e90243a15b4286a14831a6a0d2b467a0605c9ea05093e39fbc5d9d9f2d51099efdaaf79efc18c69e998c929e4017369db8a1379d5cea1a9cdec7509cdc29ae9c81fb169c42de4e9b65437a9b256ec29af5becc9af4bb549a7e6c4f9a1fe8ff9a0c14869975501998f8e7369864b0f0984d02c996f2e1fa96c0b39c96053d6d955acb8894bd6872948138049353322192b4cca6926f0a7b923c703f91c2fe5d91c1fae5919991fb9174222990fd7efa90a9c7c290764af490672e7e8f221e4b8e9e091c8e0a44a58dd2507a8d8096b18d298b578cdc7ad78cc5fe2b8cb573c18c099bda8bf091c28ba5e4ab8af75c71
  | 6, 8 => 0xb6935a92b5fd1851b561fa69b4835206b4372b56b427f48ab208f96ab1d1053fb19e350cb196a1a1b19519a1b16f1e19b0f27356b0eac9bab0d29440b0325dc9af91cd6faf34b60eaef61136aee11f11aeca9e0caeb17065aea6682eae83b96dae7f0b1aae7d8f50ae4b56d2ad9aafb6ad163386ac726528ac62b7e8ac48665bab55f06bab452738aad95e35aab162c1aa7b6b0faa142f27a9da09f5a9931d0da98398f3a98378a0a9806ab0a95952d7a92df0d0a8bb9907a88d2864a7834e4fa6aab6f8a694927ea68aa93ea684bba9a6486b35a5e37db2a5b69739a58d2648a58931c7a4c44fbaa4b959faa45c2e37a42448e3a31f3f82a2f94360a2f83fe8
  | 6, 9 => 0xd1a3c14fd10f8b09cfe8d595cfd728e6ceb01786cd71f86bccf9c739ccd97be5cc82852acc67248fcbfb7665cbbb731bcba49ca0cb883d2dcabf669fca9f1ee7ca1e08bcc9469b35c92b0076c907ab6ac87f288fc840022ec83ccca1c7f6f96fc7d413f9c7c04ba4c7807c51c6dcd138c6c914e3c69b9134c67f7c4ec656bd1ac6517a3bc5d46570c55e398dc4ceb2e7c4469fa9c3b3bbd6c32bd9c5c2d3f7d5c2c44a00c1eeee88c1e14cdec1277be2c0a2805ebfada45bbf819bd5bf6730c4bf27cfa1bee530e9be5f9947bd9148f0bd78801ebc8fd770bb23cbd1ba346190b9a78e7fb98347cab92068fcb9072cf4b7f4bb73b7c8b3c3b738abd0b6c7071b
  | 6, 10 => 0xe86b5e54e7d13f67e7bcb135e73aa9d4e6d0d6c9e698e29ee64c5ffee5efc86de50535b1e4a5863fe3be9b6ae3bdee95e3bcdd5ee3b49396e3505b23e32ea00be2e94ffee20557a9e1e94590e1ac9a50e15da6cde05ad9f2e034fb66e01a248adff0ebcbdfbf2b58dee5282ade1f9fd7de1a911bdde588e7dd68c445dd3a3411dc082f8bdb689384db10a4afda87261cda7ce038d8b7842bd839bbe0d80c3c4cd74f4fabd72c4473d6e84322d6dc5f33d5d3a136d59a91c6d4fd4bcdd4f1281bd47ed052d4711282d46c415ed45173e6d3f90f5dd3c67b26d3a098e5d39f956dd3984e24d38d21f9d358a304d3532312d325338bd31bce65d2aedd00d27ea2ba
  | 6, 11 => 0xff9c21f2ff0e981bfe53b86cfdb5bde6fd8ae1defd43b584fd3ce54dfcfd43d6fccf4ec9fc9809e7fc219bb1fc15f6a3fb59ebc2fb3378dbfa99c8a1fa3a040bf9d255fbf93a4b62f907846af8f2f638f8cfc7b4f87c9fadf879b99ff867a129f837a3f0f7fbba5af7137a53f6a0fc5ef5e29066f4c774d3f4be49f6f4bb86b7f3c473fff30b5ae4f2cf6355f2076571f1530b6ef150698df12054baf11c0a14f0eb3b4cf087c7d6f086c45ef06a108af069971af03f6c40efc30b01ef145de2ee70be08ec1e9ab0ebfc1841eb8a7f8aeb6853caeb34f7baeb33f442eb131c5bea8e5a49e9edc92ee9382024e8a3e9dee8866a0a
  | 7, 0 => 0x19996e07196939d2191c880718667dc917bc2de21711194c170095b516b5a5a316734848167244d01619d68b15b8d2ee158e7f8e154ef378147670b213e23a6c138eec7e12cef26b126785641213917a1205328f11f47fb21182c6e910d6ef021077765710562e961048e8a5101cfc110fdf85b10f5e8c8c0f0a2ca10edf48620ed51c0e0eabbbcd0e2944270e22363c0d99ede70d4e55230c93bc140a9cd30509f0a3aa09e52035097f425508d4d07008c04d1d08a714d308376d5a0706a01306d1977a0675b12305e90f6305d05fe5056af0ba0567fa5105205a4f050cdc2204bf18d304baaeb0037430a902db81780184498d00d21ef400ac236c002f78a9
  | 7, 1 => 0x309aac203020be7a2fb2e2e22efe1d172efc30ab2e32843f2e1add622d9059d12d1928f62cfd4cb22cf366bf2cc6b4a22c7739642b7e36a02b5e9cb32a71ab6e2a410c032a0d5f7a29c42b6f29beb53027ad751a277a89f32773e486268316fa2645c12525cb5ca82582fe522554a61f2510a6892405376e23ac62b123595f87233614b02303807922d553772267088321f7943821ce3d8e2161cccc214525f5213b829920e576831ff483da1fd17d591fa9b9161f9548cc1f904b671f48f8591f2940421ef8920b1ea8a4be1e7c9ddf1e6d19541e2b67a91e2935d41e1b2e8b1de93ccb1dd645d51d64beba1cfa6f981c01b2da1ac542801a0a201f19af0e96
  | 7, 2 => 0x49678662487750b54778ffe1469f3873452c5e94450fbe9044d75786445493364421a80f436ce94c4347ad1e42e4851042486037422a1c6e41e403b9417c5d42417ae7e74171117d41588a4440f9245d408d4406405380cd3fd129013f7c71933f1dbdaf3ebf5c103e7a10553d6c78043d65748f3d249fa53d1ee7143ca5055e3c9a6a3f3c8a93293b5ba0033b3a508c3b1437703aca73853aa5591d3a8e31643a69b24c3a5309ac3a5021ae39f9813639f75a8339f7320a39f5ae2a39cfc3b7394b5a2338efe43d38d83e7537c6110237c36f5d3701a1ab3655c9c43612463f35ccf2f83532e67c34779434343baa9e33e28b9232fba0bd32a1d48932617ec1
  | 7, 3 => 0x63e8e7d0633a3ab162d8cb5d628d6eec6221041661db2acb61d151f7619b70616125e0e060fdff7e60a07002603530f4601407685ff4981b5fded30d5ef7b5895eef7e535ee258b25ebc28465e053f7f5d8ff6bf5d67ce165bb9c0fe5b11e29c5ad7cc6a5a79a54a5a4adbb15a2e99a55997d10e595aae7d589ceb6e5842b2e6581d665c581245365710d06856b21c84569ced4156003ab7557f5c91557b7a6a54f26f8a54ac8cf354a144df540471a953fd63be533d603a51ccfdab5185f6b551053c37506f73194f5a6fd74ed927454ea88e0a4ea2bd074e7a72fa4e1dc9614df6e5204cacc4fc4c840b414c3ce0ae4bc43ce54ae809a44ac954934a3c31bd
  | 7, 4 => 0x7d619e897d4167587cf5c9777c85f1297c810c2f7c49f1907bd6da417b8f5f297b5ee8917b5146497b2c7ce27a0eec3279c81d307887c635783a6353780f8a7d76f1f9cd75c101bc759b853774f244e374707fb473c4a7cd739c80e872d87a3472a64171721cf68871f599e571012653703bd372701c39856e7c52026e77cd116e72679a6df716036dddc0956c8189526c6cfb206c40ebc86c3bd3fd6beb02eb6bce93ff6bbf84746bbb187e6ae458686ada239e6ac4e77d6aa51a336a9e878f6a90f38069e51b9968b9841c67a8f73067367fba6724a55566bfacda6613d4f365dc2b35655cec2c652b831b64ca6e75649a59a26493563e648f1a2b6406952b
  | 7, 5 => 0x9400e2b093662adc9360340393247f639323bdfe9242a353921ac02a91e71e3c919e49ef9111ab4290fa7d80908b6829900c104f8faea48c8e97e38c8e49b0f18e1bf7958e1bc87c8bc72c6c8b90331e8afcac6f8ae45b378adbd77e8ad5ef488ac154b68a2fc0b88a19179f89a5d5a7880549f0875368238738119c868c39b5862eae4f862acd24860c2be685721f6a85579f1584dd6f978440af1f83dd9dd683d6900c83b15ea0838cae8a8369a809832086d28309165483000c1682cac7cb82c16af28232e664821eccbf816d22cc8121406980d5aebb80c6784c803b48608033629c7f5b88137f4a128c7f3d56057f348d087ecafe3c7d6f894a7d646dd9
  | 7, 6 => 0xae7415a5ae44786dad9d1efcad4fc582ad49c89fac87e103abf41c8cab6b6daeab6a6e98ab42051eaab8de38a9cebbc5a9949eaaa946f7e0a7df1306a6bd7744a5ef34eaa5e37db2a5435d03a517d539a4cfdf58a4caabd5a49c6fdfa454cffda4261954a41ed3eea3971464a2d48ef2a29fd1a3a28fc8d4a27c2314a228b70ba1b636a09ff9507e9fcf7f6e9fa66f5c9f65ca979f03282d9efdaaf79ee7c6f89df9c17e9debb0569d3e30579cebfdea9cc727419bd351e99b5a8a139b3849059b1f37449ad10a5e9abdd78999b73e8299b00c5c9889ad269858bd1b9851b8fb9733f93196de716196b01998966c1998963b246595aabc2194cd45fc9430c686
  | 7, 7 => 0xc5317dd1c50fba8ac4bf2608c47ed87dc4337fcdc3ebcccbc3e97801c3413aeac2ca47c2c2c898d9c1ff042ac197ce49c172e78ac1438dfbc1159216c1091769c1002656bfebd318bfea19b4bf1f539ebebc8c4ebe620e8cbd1728f0bccd274fbcac340ebc836479bc3bcf88bc3788a3bc148222bbb787a8bb6c450bbb0dc1a4b9fe8933b9b16abcb87a7005b80431b8b7df6721b7a8ead6b763de43b675ad37b5ed3c51b530cb42b52bb7ccb4d28f2cb4b63368b4122ae2b3aebd22b369edcbb34c3be7b2e24281b2d4e321b2cca7dab25a5011b24bb139b2232babb188cfc2b0c0470eb09ea48db01e0bfbaf96dc2baf82e6f1af2d9b4caefb6134ae8e3c58
  | 7, 8 => 0xe12b8cdfe0f7b8efdfbfedb9df38302cde8c5845de3eec65dda401bbdd4edd63dd4749f8dd0f55cddc9fdce0dc9b7211dc03037edb8f26fcdb1636c6dae2e9feda3461c4d99c40dfd91eb794d9046a3fd8f04b44d8230d7fd81dd0d5d80be5c6d7d0be0ed734ab98d6968a6fd661401dd591f310d543c564d4f171c4d47d3279d46c415ed3a8e0f7d37be477d300a3e0d2f9945cd242f8e3d1e84d7ad19abbccd10c6ae7d0766f05cff2d151cf7ef188cf73c5f6ce8368cace7c6083cdaa44eccd3f927ecd2585ccccc52a17cc676737cc2a050dcc1104f5cb000b6dca4c8fcfc92eff1fc907ab6ac89b3aa8c82a4e78c82744dbc722d832c677004bc5bcbcdd
  | 7, 9 => 0xf870fe03f811981cf7d3daa6f7ca2db7f7c52febf7c43d1bf7813a1af76964bef5e7bc4bf5c06748f5471d38f4dba8cdf4ca2b9bf4b303e2f477dc2af4695104f42fd0e6f3f65f4df3bd791df399338af38469adf3087430f25c44d5f22dfdf2f2076571f1eae380f1e2e744f1d27860f182260bf17b1820f1260796f1195156f105a64cf0b9eb6fee2ae944edde2550edd691e5ed2ab9feed06602fecd82439ec99ef6dec65cc70ec2cbd00ec192f01ebd5c2afeb10434ceabefb5eea8b3a97ea2a795ee95574d5e941f147e8eda6b4e8c0dc35e8b2556ce8864967e865be06e6eba6c8e5d30d51e40d1f0ae3c33e93e3a563cae3330c01e2ca9982e1f1d1f9
  | 7, 10 => 0xff4a5af6ff13e819ff12a3a2fed22cecfe6aa313fe559d87fe1e2464fdee75b8fdba94a3fd676c26fd630203fd1a758dfcd7b509fcbd4b15fc7569ebfc096624fb964055fb138c2ffa6020ddfa5d4e62f9f5fb7ff9ee6814f9d13934f9b87062f98630cef942902df8f4ab41f8cfc7b4f8bd7003f8aedb32f896582a
  | 8, 0 => 0x6e85fdac6d686cfc6c96dad26c3774eb6bf2d3266afb3f026855adb567e355ec6608c41365a802da63e033f76285b169615096cd613185056013f4555f9333e953fc1e26538ed0be52b2351450c14ee04def43ed4b97d5bd48a30f4847f737614514c0b443a4ce57436cd639409f8ab4408d44063fe16c1f3d32d0403cc117773c153f903a9cdd1a3889bf723849566835db2393352ef43834bd92e333641e9c30a9414830472c372ffd696128a5bcb42595651924c639ab24c4815c241a19e72019f95b1f6e2174196939d21844b0bd181674c7164e93da15303b88106602d20f88aeee0ee3b4580ed48efb0db3a33c0d4c5b2b06940e5503e572760211e874
  | 8, 1 => 0xbe620e8cbd880469b9a45e1db981579cb8b93da7b34b2de9b3439a7eb297c297b14a7c74b0bd8805b0b06ff8b0049811afabcd08ae1f5e05ae08364cadcd0e94ad7136f2ad066350ab4015eaaa7ba693a8aceb64a5ef21d7a10a5eb99e60f45a9de491ff977f3c5695f9626494dbd1b490dec3a2907613238ea1b5b78e3118c78d8425078d452c7b8d29a2818a7a9a9d88c8f86088c3fb85861b4d85861a5c81857f37778513d73f84fccbd183c2ed8d836cb1a682843189824f20f681f06d12816c4ed8801c3ae37d57e2b57c3a52057a98c06579ff8fe9794a64cd78e4f5a27834b39876374ac7752fd48171cfa26f7134998b70dd06eb70227bd66ea16f05
  | 8, 2 => 0xfffdfc59ff0a3806fee73185fe3ef46efda9c5a0fd76da79fbcfa734fb7f4ed8fab21684f9a8b337f8ec2452f8d1a3fdf87f3071f8037aa5f63e7977f46969daf10c8520f0715766f06fce5fee9a4055e7ea849ce6527f1ce3963e6de2a22ed1e157c57de010dfbadf5c7d15de0af868db5c5c89dab6ff36da39b1c2d982c8fbd7809a13d5f72ec6d41a74ead35f5289d271ba71cbbcb7cecad7f953ca2c216cca261786c9ad816cc82a4e78c77e7691c77768a6c2d474bfc21cc1efc2157f87c0cf08e9c026c9e4bf3e41cdbebd2cbb
  | 9, 0 => 0xf61649e1f56a71faee12c54dc708d5a6bc1d1430b40748eeb158ad0fb03b1c5fa42346309393fe438302b3d64e31041e46d957713e51fe3b3ba45360358f846f26bd9f66242a74e0196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff55ff00ffff00ff00aa00ff000000ff00ff00ff00ffff00ff05ff00ff05fafac8c8fafac8c8ff00ff00ff00ff00faffc8c8faffc8c8aaaaaaaa00000000
  | 0, 1 => 0xfafafafafafafafaffffffff00000000aaaaaaaaaaaaaaaa00ff00aa00ff00aa00ff00fa00ff00faff00ff55ff00ff55ffffc8c8ffffc8c8af00af0005000500
  | 0, 2 => 0xfaff0000faff0000c8c8c8c8c8c8c8c8ff00cc00ff00cc00fafafac8fafafac8ffffffaaffffffaaffff0000ffff000000ff33ff00ff33ffffffccccffffcccc
  | 0, 3 => 0xcccccccccccccccc05fa05fa05fa05faffffaaaaffff00000505373705053737ff00ee00ff00ee00aaaaafaf00000505ffffffc8ffffffc8ff00ee00ff00cc00
  | 0, 4 => 0xfafaeaeafafac8c850505050fafafafaff00aa00ff000000afafafaf0505050555555555ffffffffffffaaaaffffaaaafffffa00fffffa00fffffafafffffafa
  | 0, 5 => 0xff00fe00ff00fe000000050500000505ff00ff33ff00ff33ffffeaeaffffc8c8ff00ff00ff00cc00000000ff000000ffff00fa00ff00fa00fffffffafffffffa
  | 0, 6 => 0xffffffaaffffff00ffffff00ffffff0055555050fffffafafffaccc8fffaccc8fa00fa00fa00fa000000555500005555ff00aa00ff00aa00000055550000ffff
  | 0, 7 => 0xf0f0f0f0f0f0f0f00000ffff0000ffffff05ff05ff05ff050500050005000500fffaffc8fffaffc8fa00c800fa00c80000ff00cc00ff00ccfa05fa05fa05fa05
  | 0, 8 => 0xff22aa00ff22aafafafbfbfafafbfb0505070705050707ffffcdcdffffcdcd0000333300003333aaaaffff000055550505050505050505ff00ff0000ff00ff
  | 0, 9 => 0xff008800ff00885555555555555555ff00ff00ff00fa00cccccccccdcdcdcdffff0500ffff0500aa55aa55aa55aa55fafaf8f8fafaf8f8ffffffccffffffcc
  | 0, 10 => 0xffffffff05050505ffffcccc0000333300000000ffffffffff00cc44ff00cc44aaafaaaf00050005fffafffafffafffacdcccdcccdcccdccfffffffffafafafa
  | 0, 11 => 0xfafafafa0000000005ff05ff05ff05ffafaaafaa0500050000ff55ff00fffffff0fff0faf0fff0faff00ff0005000500cdcdcdcdcdcdcdcdfafafafafafac8c8
  | 0, 12 => 0x323200003232fffffefefffffefeff00dd55ff00dd55aaaaaaaa05050505ffaaffaaffaaffaaffffeeeeffffccccffffccccfafac8c8aaaa9999aaaa9999
  | 0, 13 => 0xffaaffaaff00ff0055505550fffafffa00000000fafafafafffff8f8fffff8f8ff00ff00ff00fffffffffefe0000000000ff55ff00ff55ffcccccdcdcccccdcd
  | 0, 14 => 0xffff0505ffff0505fffffffffafac8c8ff00cc33ff00cc330005000500050005fafafaf8fafafaf8fffffafa00000000ffffffffffffccccffffffff00550055
  | 0, 15 => 0xffffaaaa00000000ff00ff00ff000000fafffafffafffaff00fa00fa00fa00faffffffffff00ff0000ff00ff00ffffff0505040405050404ff50ff50fffafffa
  | 1, 0 => 0xafaaafaa00000000aa00aa00aa00aa00ffffffff00005555ffffeeeeffffeeee00ff05ff00ff05ffcccdcccdcccdcccdfffafffa0000000000ff00ff00ff0000
  | 1, 1 => 0xfffffffffffffafaafaaafaaafaaafaaaaaa8888aaaa8888f0f0f3f3f0f0f0f0fafafafaf0f0f0f0faf0faf0faf0faf0ffffffaa0000000000000000aaffaaff
  | 1, 2 => 0xfffff0f0f3f0f0f0f3f00055005500550055f0f0f3f3f0f0f3f3ff00ff00fffafffaf0f0f2f2f0f0f2f2ffffffff5555555500000000aaaaaaaa
  | 1, 3 => 0xffff00aaffff00aaaaffaaff00ff00ffaaaaaaaaaaaa8888f0f0f0f0f0f0f3f3ffffffff00ff00ffffffffff05000500ff00ff0000000000ffaaeeaa00000000
  | 1, 4 => 0x3333ff00ff00ff00ff55ff00ff22ff00ff22ffffaa00ffffaa0000000000ffffaaaa000000330000003300000000ffaaffaaff00ff33ff00ff00
  | 1, 5 => 0xffffffffaaaaaaaaaaaaaaaaaaaaffffffffeeee00000000ffffffff55554444ffff0033ffff0033ffff2222ffff2222f0faf0faf0faf0faffffcccc00000000
  | 1, 6 => 0xfafaf0fafafaf0faaaafaaafaaafaaafaaffaaffaaffaaff00ff00ff00ff00ccaaaabbbb00000000ffffffff550055000000005500000055ffff5500ffff5500
  | 1, 7 => 0xffffffff00ff00ccffaaffaa00000000aaaabbbbaaaabbbb0000222200002222ffff00ffffff00ff5555555555554444aaffaaff00550055aaaaaa88aaaaaa88
  | 1, 8 => 0xfffffafa000011110000111100ff00ff00ff00aaffff3300ffff3300ffffffff00050005aaaaaaaaaaffaaffffffaa88ffffaa8800ff00ee00ff00ee
  | 1, 9 => 0xff00ff11ff00ff11ffffffff00000505aaaaaaaaaaaaaa88ff00ff00ff00ff33050f050f050f050ffffffffffa00fa0000000000ffffeeee0000000000ff00ff
  | 1, 10 => 0x5050505ffffffffffff0000fafffaff0000000055505550555055505555444455554444ffffff00ffff00000055005500ff00fffffffaf0fffffaf0
  | 1, 11 => 0x333300000000ffffeeaaffffeeaafafafafafa00fa00ff00ff33000000000f050f050f050f05fffffffffffafffaffffffffffffff00ff008800ff008800
  | 1, 12 => 0xfafafafafafa0000aaaaaaaaaaaabbbb0000330000003300ffffffff000000555555550055555500ff00ff00fa00fa00ffff3333ffff0000ffffffff00003333
  | 1, 13 => 0xffffffee00000000f0f0f1f1f0f0f1f100000000fffafffafafafa00fafafa00ffffffff55555500f0f0f0f3f0f0f0f3ffff0000ffffff00faf0c8c0faf0c8c0
  | 1, 14 => 0x5500550055005500ffaaeeaaffaaeeaaffffffffff00cc00ffaaffaaffaa0000ff00ff00ff00aa00faaafaaafa00fa00ffffffff0000111100000000ffffffaa
  | 1, 15 => 0xaaffaaff00000000ffffffffffffeeeeffffffffffffffaa00aa00aa00aa00aa00000000000000ffffff0055ffff0055ffffffeeffffffee00000000ff00ff00
  | 2, 0 => 0xffaaffaaffaaaaaaffff00ff0000000000000000ffffccccffaacc88ffaacc880000000000005555ffffffffffffaaaa00ff00ff00000000ffffffffffaaffaa
  | 2, 1 => 0xffffffffff00aa00ffffffccffffccccffaaff88ffaaff88ffffffcc00000000ffffffccff00ff00ffff00ffffff000000000000ffffff00aaaa00aaaaaa00aa
  | 2, 2 => 0xffffaaaaff00aa00ffff0000ffff00ffffffeeccffffeeccffffccccff00cc00ffffffffffffffcc0000000000550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc000c3018001660a01800c120800181c06003018000c60100014c080300180802003
  | 4, 0, 0 => 0x906c06004080081e1a40803c000c40803c000b40c80806004080281e00409060060040105c2c0040700c1a0c409054280040801c1e00409808060040900c001140700c1a0b40803c0006407028060d4
  | 4, 0, 1 => 0x10040042640e894060041100c00054080740424410008062341000c000540e80c00054110540600407010060d4100540600411008001c410808060040e8540600410008001c40907c001e40e808001c4
  | 4, 0, 2 => 0x90bc060040100c002e4090b4060041600806004090ac0600409054062340100c002a4100a40600409008461c409000380541400806004090544e004080101e00409054001c408088042441004004244
  | 4, 0, 3 => 0x90ec740041b008062341b00c000540900c00394090e03e0041b808060041b0540600409058100041b008001c4080081e354090d0660040100c00324110c4060040100c003040b858000540900c46054
  | 4, 0, 4 => 0x9008001c4
  | 5, 0, 0 => 0x7008060d192838203f0691d41c221880c1aa100103c002a5080480446002840240200115400120a80c00810090084800522048040020a888040f01801440101483c00a360103c00435080087e4206a8402415001054803f0f8347ca121e87c003c5
  | 5, 0, 1 => 0x48060002a040242f07801420120108c82a100900082055090a43e0020a840040f000b9424020793000a10090b41e005258083e0020a83824341983541c3f0f9287ca12011240043508048560f002920240201801424020787c6aa10090541e235
  | 5, 0, 2 => 0x280480403002838241501939490120a83c00a0e1b054060d5080081e001828407e0d0001941c101f8349ea020f890003e5090081e000e283824022707141c360103438a122683c3e005080481e2302a848520f0f88d4041f120347ca000900806234
  | 5, 0, 3 => 0x1b040040300295c2402018354ac12010fc1aa360100c1a5550107c46411f287c0041028f941c102a0fc1aa120103c3e5350907c484102a838400201801420020780064a10110c41e0050801c7e0d002848a4330f801424022880082a120a83c06005
  | 5, 0, 4 => 0x116400411f2838243b1d035424022c89082a120103c062350903c060002a8481e1f1202141c12019380aa0e1b00c1a0551b008060d00284024022c001424310f80082a0e0900c1a39507048701f06a84804030010541e1f118147ca120111800435
  | 5, 0, 5 => 0x80fc1a0c2aa880045f01835424520f800bca120383c3e00507048040d0e2848041f2e9054200a1f83400a10090081e24508048040f1328481e1f000194240f0f800b8a121683c004350105c1e1f00283820022d8354245a0787c00a10050fc1a555
  | 5, 0, 6 => 0xd8040300204024152480141c120a80c00a120f8901a0551b040040020a838260201835424630100c00a62090080600530848040f0028382403068454203f0680018a1009148660050704804000e283824021f98146e100103c00a36080541e005
  | 5, 0, 7 => 0x9008be0d0e28481e1f0002d41c10328fc1aa20080086600509008b22406a84024020a0014241f120000aa120503c3e005090081e1f3228081e1f120f946c100103c46a360803c000550103c3e261f283824150a035420120780072a121a0081e005
  | 5, 0, 8 => 0x9148040300283832020183542402079a000a120a97c060d507040140f06a9882415078014240207800cea120f88c82055090081e1f0d28481e1f00031424022c89000a6609008060050e8081e0021a948661f000f942012248000aa0e0900c00055
  | 5, 0, 9 => 0x91ac1e1f0029a8240201835424022c88c82a122c800820551b0081e03002848042701801444020780086a13080081e005070d80403272840240f0004541c100783416a120787c006950900806000e29102402078014241f0400082a200103c00435
  | 5, 0, 10 => 0x7088040d0e28384202018354e0121f87c94a0e080fc1a06508048300f0028384002068714246f0100c00a0e0907c1a1e5090081e1f37284804030010d4240201834daa0e0906c060d5258081e1f002848be030681541c100783418a6c0800892005
  | 5, 0, 11 => 0x101c8040306a880040306955424150780086a20090083e2450903c3e2402a838441501835440120107c4ca120787c4c055080740403002848040f2880143a120107c48a120107c4c415070802a0306a9c424020180141c10038fc1aa0e080fc9c0c5
  | 5, 0, 12 => 0x9148661f11a8081e59000f946c100112400a0e1b0080600507048ea3f06a848040f2c891424020010486a120203c3e00508048360f002840440201801424330f800e8a0e1000c1a05510008060d00288824020f89142012011cc00a200800806005
  | 5, 0, 13 => 0x100402a0f002848b41f00105424780787c4ca0e090541a1c510840040f0028487602018014241f1202082a120103c3e5d5080742a0f0029dc24020f891424020a80c00a760900806005090081e2321a8481e000290d41c10050fc1aa0e1100c1a055
  | 5, 0, 14 => 0x80741e0002a8d8045f0183542402018000aa120787c007a50804804003ca840240200071420220a83c00a120100c66005000740403002048040d0e15541c280100c1aa1009008484150b83c3e0002a8403a020010541c102d8340aa0e080101e0d5
  | 5, 0, 15 => 0x903c3e004028384029018354207f050fc1aa10110080041510040040f11a84024150180144010078000aa120a80c1a555000800403002048fc1f0010541c12068700aa1201034001c510040040020a848fa1f001f1420120109c00a7b0900806005
  | 5, 1, 0 => 0x70485a0306a8083e24208f94240306814aaa0e050fc1a43507048560306aa1024020180142012200fc1aa120787c00835080744a0f002840440f00015424150183400a0e0816c1a0c5090081e8200284902020183541c020183454a001100806004
  | 5, 1, 1 => 0x7040143f4328483e2404001424250f80082a120100c7400514040040f0028481e1f0400143a020780c00a0e080487e4a50900c1a0002aa14200a1f8354241f120201aa0e090bc060d508048040311a840fe3f0683141c02018345ca100900c00055
  | 5, 1, 2 => 0x90081e5911a848041f439054240f2c8000aa200103c0600508048042406a83840020193940012010003880e1f83418435
  | 6, 0, 0 => 0x90fc3e0d02a218a0120787c000563d848803f0f83581c100906c1e0d6070404402018358240207834865560703c3e00028f981c121987c1a74610848040f0f801820120797c1a056090081e1f12001824290797c3e0d607040043f430c9824521987c1a556080744a3f06801820221f83400056
  | 6, 0, 1 => 0x9148661f068018ae120107c1a41607040443f4681581c02079641a3e607074043f0690d81c3608008920d6070485a151f83581c12012301a43607048040d2090d81c8b0f8340a3e607048080f0f83581c12012281a43608048040f0010d824020787c003c6448487e1f06815820120103c1a6d6
  | 6, 0, 2 => 0x924c1e1f069b581c12012481a4363b0382402018358ae120787c1a056488d820021f835824021f8348690609008fc0f0f80181c12078340a43647848040f0f8018240207834004360718824151f83581c120107d1c4160e848041f0010581c122d87c1a05608048de020780181c120103c06006
  | 6, 0, 3 => 0x70407e0d0283181c12012581a436070487602018358e0121f87d0c9560704024154a035840120107c00416070482a3f2710d824020787c464162b848041f0010581c360a8fc1a4360903c3e002081581c1201054060d60712044151f8358e012010fc3e4e6290081e1f000f983a120787c00056
  | 6, 0, 4 => 0x90087e4e219558ae120103cb20d61b0087e0d2195581c22012501a4363f848143f0f83581c12358fc3e0d60117c3e0d208f9844120107c00416070802015078358e210090081e00610048040f0f88d81c122d07c1a41609009160d0010d840120787c0005607048c63f4310d81c21080081e0d6
  | 6, 0, 5 => 0x90081e5900105934120103c3e0d60797c3e0d028f983a121283c3e006110481e1f000158246b4c8fc3e0d6080087e0d1515581c170787c1a05600048040f0f89150a10110087e0d60804930021f83581c122d87c1a0c607040241b1f93982012012501a55600048040f0f899424020787c00976
  | 6, 0, 6 => 0x10040040f0695586c021f834004360704804030681581c104f8087e0d60103c3e0d1f1b581c120787c1a7a6070402402069e5824020787d3c006070487e0d1c90d81c10090081a1c6070487e1f2525581c10110541e0d60704024151fa7581c120100c660d60704024024e035936120787c00056
  | 6, 0, 7 => 0x7048fc1f069058de020787c003e609a2420021f83582012010fc1aa16080087e0d000a981c20080081a41607048fa1f069f1824020797c060d63d83824020183584072080081e0d60704024a01f83581c10092501a056070487e4e0290d82012012501a006070d87e0d0290d824021f8009c436
  | 6, 0, 8 => 0x428487e1f0681581c1009054060d6070494a3f0690d81ca4010fc1a43607080200f0681582012168fc1a55610040040f0680181c84090547e8d608088043f06a8d8fe121f87c1a0c63b848041f0010581c22168fc1a436070482a3f06a8982012158fc1a556080482a3f0688d8000e10008060d5
  | 6, 0, 9 => 0x70d820024583581c101103c1a05607040243f4e815824630107c0041600048040f0010d42012158fc1a00607048040f4103581c36080081e00600038440201835424021283c3e00642848143f0f835820120a8fc008d6070481e1f06a0180012290cc3e00507040440206905824020787c00956
  | 6, 0, 10 => 0x9840fe021f83581c10550087e0d60704024025483581c12050fc3e86607210240201835824630787c000563f8487e1f069a595012010fc1aa7639048041f06905820120100c1a5560918c1e330f80181c120787c1a836070494c3f0f835850120103c3e0062b84024020690582012168fc1a006
  | 6, 0, 11 => 0x48848043f2710d81c100900c1a056090081e1f001798243d0107c004160804804030680195810090087e4e638048043f0f83581c84090fd1a056390481e1f06815820121f83446056070487e1f271e982012010541e0060704044151f9398243f0f8340aa360704156021f8358447f010fc1a436
  | 6, 0, 12 => 0x70487e0d0890d964121f87c9c056010fc3e0d1f285840121483c3e00607040043f06ac581c120aa501a436388d950021f835890120a8fc1a556090087e1f21035820121f8011a0560704160021f93995e12010fc00436070402a3f068c981c120103c3eae6070482a3f0690d95a12010fc1a436
  | 6, 0, 13 => 0x90081e1f5a801820021f8346455607040243f06ad1820120103c66006000403a020780142022188fc1a55607040443f068e581c120100c740d6070a020020783582402079641a556070487e1f2720181c13010fc1a436080087e0d000c181c120f80082056090081e1f000a982012010fd660d6
  | 6, 0, 14 => 0x7080040f0183581c10090087eba6090087e1f2722182402079641a0063d840240207801824021f87d720d600038240206871424024a034865561b040040f2f83581c10110087eb8608048040f0001581c10110fc9c05609008520f0f80181c125b87c1a056240482a3f0680181c120103c3eb66
  | 6, 0, 15 => 0x9009280d0010d81c12290cc3e4e6090081e1f000b9820120a83c1a55600048fc0f0f801424520107c00416070487a1f068f1824020787c0074607048043f5eaf181c101f8340a3262b8083e0d208f980020080081e005080087e0d000c9976120103c3e00608088623f0680181c12079641a056
  | 6, 1, 0 => 0x903c3e00029f181c20080a41e0d6070403a151f83581c120103c9c43607009521f068f981c360103c1a436070402415069058247d0787c00056091481e330f80191212188fc3e0d607049403f0690d97e10090087e0d607049280d0290d824be010fc1a43607040143f068c981c120116400416
  | 6, 1, 1 => 0x80482a0f0680182012408081e0d607040040f068a981c10090088c0d607040043f468c9824520103c3e2363d849323f0690d81c10090081a4560004044020780147e1f0688c0a3e6091481e1f000158000e09054060d50704044311fa3581c44090081a41607088043f4310d81c220103c060d6
  | 6, 1, 2 => 0x80481e0d02955824290787c1a5560704804490690d81c10090ac1e0d6090fc3e0d00171800100900806005090b47e0d0010d8245f0f834820560004804030695550810090081e00607040243f06b0181c4809008060d608048040d2095590a120103c3e0d6090b47e0d21955820120a8fc1a906
  | 6, 1, 3 => 0x7040240d20815820120aa2c1a00607048521f0690582012010340041607040040f068b981c120103c980d60103c661f000f981c120103c3ec26090081e1f000c181c10090b41e0d639048520f0f83581c4b0107c1a416090fc3e0d0001981c10608087e0d6090083e0d209b581c840906c7e8d6
  | 6, 1, 4 => 0x70487e1f06b15820120a8fc9c5561b0402a3f069558240f0f8340a6d648848043f0690d8246f0107c0041607310043f0690d8000e0900c1a0555604024021f83581c10090bc1e0d6000480403068014040f0f8000a3e6072a8043f0690d81c100e8fc1a05661848040f0f8358e010090087e0d6
  | 6, 1, 5 => 0x11048620f0f80181c1009009284e60704c20631fa1981c3608009280d607040243f4325581c36010fc9c436091007e1f06b218246f078cc3e006080487e0d02a41824071f87c1a006090081e1f06b1d81c12010fd1ac66080481e0d00015824290787c1a00607040443f068458f6020787c003e6
  | 6, 1, 6 => 0x484a0f0f80141c20080081e4e6090087eb30690d8ae122d07c1a41600048040f2c80141c120103c1a1c6080482a3f0013982012010fc1ac961b840043f0680186c100a8fc1a00607040043f270a981c122683c3e0d609008be5906905824020787c0032609008620f0f8018246f0787c00056
  | 6, 1, 7 => 0x90087e1f06a2181c10050087e0d60704024021fb3581c10110087ebd607040440a1f83591236080087e0d6080487e0d1c95581c10093307e0d607048040f0f89181c120d8fc1a43608049160d0001582402200fc3e0d607040240206b2d994120103c3e006070403a251f835902020787c1a3e6
  | 6, 1, 8 => 0x90287e1f069558e2a8090ac7e0d60004024150780159c120103c3e0d60704804510690581c120a83c060d62803824020183581c10090b47e4e6070d8202d1f83581c48090541e0d6080487e4e029558041f069047c556070d820021fa7590a12188fc3e0d61b0407e0d0295581c10090ac7e4e6
  | 6, 1, 9 => 0x70d908021fa358e0021f87c1a3e60707c1a41028f982012010fc00b861b040043f0688d8ae120103c3e0d6080487e00270158041f06800823e61b0407e0d0001581c100103c1a326090083e240690581c10110c41e0d60704024cf1f83581e1f068147c556080487e0d000e581c120116c3e0d6
  | 6, 1, 10 => 0x1f87c1a051f241820120103c0600607048a4330f80181e1f068000a3e6090c47e1f06a8d81c12011181a436090081e03069558240a1f87c1a006090081e1f0034581c1009008064e624040240207801820223f8547e0d6070d820020183581cd008009140d607048040f0fa3982452408cc3e0d6
  | 6, 1, 11 => 0x2b848040f0f80195a10090547e0d6090083e240010592210090547e4e60004024020010541c120103c004360704024022c03581c121887c1a416070fc3e864a8f98243f0f8340aa1607040043f0683181c120100c1a416090081e1f0032186c10010fc008d607040443f0683181c12010fc3e4a6
  | 6, 1, 12 => 0x7348043f0690d81c122d03c3e0d638048c63f0fa1981c022c834823e60004024020788d400100903c0005500048520f0f80146e120103c3e006090fc3e0d06155820124c8fc1ac86090083e00208f181c120780c1a056090081e030680181c120122c1a4365784024151f801800000900806004
  | 6, 1, 13 => 0x804930151f8358c4120a8fc1a0060704044311f93987e1f270147c55608088fe3f068158ae120f83482056090fc3e0d0003183a021f834004364d848040f0f8019161f068000a3e607040443f069a581c220a8fc1a4360704c20151f83581c121683c1a436070083e0d658f981c48090547e4e6
  | 6, 1, 14 => 0x7048c63f0f92987e1f001380a3e607040623f068c995e10090fc00056380487e1f2701581c10110087ed3656840243f0681581c122907c1a5e6110087e0d2195582610010fc1a5560704804942710d92210090fc9c056070d804940690d86c120107c00416080487e0d089558243f0f834d2556
  | 6, 1, 15 => 0x2b848045906905844021f8340043609840043f068018a010090081e0063b848040f0f801824522f8cc3e0d6093541e1f0681581c10090541e4e6070d8201507835820121f83400116090fc3e0d001a586c120103c3e23642848043f0f835820125f0547e0d61b0481e1f0001581c120103c3ed46
  | 6, 2, 0 => 0x90083e002081581c10113607e0d6098417c021f83581c1009148660d64d048041f0690581c10090b47e0d607088043f5e90d800020f800823e5091ac7e1f06801800120107c48415090081e1f0035d824021987c00416090081e5f0690d9ac123f03c3e006070887e0d0290d81c13080fc1a056
  | 6, 2, 1 => 0x7184240207835800020787c463e52b8402402078358000f0f8000a3e51004804330f80182402078cc3e23607088043f4690d86c100103c1a5564c8fc3e0d1f32181c10090b5280d60903c661f000158f6120107c00416070485a3f2710d81c36168fc1a4366c848040f0f80181c20080081e006
  | 6, 2, 2 => 0x8049b8021f83581c100903c1a39600038240201939420120103c004160704868020783582012010fd7a006070483e0d6d8158000e1b008060d5070413e3f068158f6120787c00056070402415248359b4120103c3e0060903c3e9e0001581c36080081a416090081e1f1181581c1231808060d6
  | 6, 2, 3 => 0x6b0481e1f0001581c120503c3e0d607040242b1fa75824810107c1a416090f4040f0f80192210090547e0d607040240f2701581c121483c3e4e61b040043f06a4181c360803c1a05600048620f0f8015ac120107c0041600048040f0180146c100103c1a0065f840243f068e5820125f0fc1a056
  | 6, 2, 4 => 0x907c1a41029558a0020787c003e6070481e1f0682d86c100122c1a006070802002198358000e080287e0d50704024020a03580012200fc3e0d5092041e1f0681595e3f0f8000a3e60704024020180181c10010fc1a306070d820151f939820120c0fc1a006090081edd0f8019223f0f9380a3e6
  | 6, 2, 5 => 0x9009c40f0f80181c120787c1a0c648840243f0681581c6609008060d607041c2021f83581c10092a41a05607148661f068f9840100103cbe0d656840241b1f835824151f83486556080485adc1f83586c10010fc9c55609848040f0f8019c012010fc1adf60704024490681581cde080547e0d6
  | 6, 2, 6 => 0x7048040f34035824151f83400436070d8203f27015824520103c3e0061b040043f0013981c021f834862a607048040f0699d9c812010fc3e0d6090081e1f001f18e0121f87c1a0562b8081e1f068f9824023e83c3e00607040243f270e581c10010fc9ce360907c1a002081581c36080fc1a396
  | 6, 2, 7 => 0x7040240f0684581c120787c1a6960704804030687181c12168fc1ae560703c3e4e028f981c44090081e0d609008b20d2095597c3f0f8340a3e607080040f0690d8000e080fc1a0c508048363f0695581c1229008060d600038243f0f9294040f0f800823e6090081e1f1210581c120103cb2006
  | 6, 2, 8 => 0x70d8040f01835820120117c060d6070485a3f0690d824022c834004160903c3eb50001582012010fc00d3607088040f0690d81c13080081e0d608048c6020780181c10090087ee6607048043f4e90d820120d8fc1a006090fc1a05219558c410090081e00607048563f0690d800120107c480d5
  | 6, 2, 9 => 0x48041f1200141c4b0103c3e0d6090087e0d1190d976120787c00056090fc1a000290d81c1009055160d60704024024603581c1216a501a436070483e0d6581581c6c08008920d6070487e1f0681981c123583c3e0d6000d820020780141c10090541e00607048b20d2081581c120103c064e6
  | 6, 2, 10 => 0x8088fe311f8359223f0f8340a3e6488d820021f93981c100900800416090087e004690d81ca90f8340a3e6070402402490358201d0a8fc1a0065904024021f9398240207b9c3e0065f840243f0681581c120100c1a43609370043f0690d81c12038fc3e0d6070487e1f27031824021faf400436
  | 6, 2, 11 => 0x90fc3e0d3d1558e2a8090547e0d6080882a3f069559d612010fc3e4e607040240f0001581c121483c3e00607040240275035824020797cb20d6083a4043f0695595e36080087e006000402402248014000e0900806005070402402740358207f010fc1a326070dc20021f83586cad080087e0d6
  | 6, 2, 12 => 0x318081e1f000f98243f0f834007a6080882a3f0680181c12358fc3e4e633040240207801800120107c464150704044024a035800120f8008205507088043f2710d81c13080087e4e6090081eec0f8018ae122d03c3e0d607040248b0681581c10090fc9c116070487e1f271a582452010cc3e006
  | 6, 2, 13 => 0x7048040f288358243f0f835005567784024021f83581c1009009dc0d608048a4020780181ce1010fc1a43607040243f068e581c021f83464436080747e0d00015800120787c4605538838240201835820120a83cbe0d607088623f0690d81c13080c47e0d6090b5b83f0690d824020787c1aed6
  | 6, 2, 14 => 0x7884024021f83581c120a83c1a43607040442d1f83581c36080081e4e6000480459001054e2a8090fc1a056080887e0d0295581c12050fc3e0d607040442b1f835824020787c480d638048040f0f83590a10010fc1a3261b0417c021f83591210110087e0d60704044151fa35824021f87c1af06
  | 6, 2, 15 => 0xa0120107c0041600048045f0183541c020f800823e60704044f31f83581c120107c48416070402402398358d410090081e0d608048045f0690581c2008008060d6590087e1f270f981c10092947e0d6090fc3e0d002018240207bc83e006
  | 7, 0, 0 => 0x318087e1f068f8aae0e090081edd0f835c00024587c1a001f33581c120787c1a057070d8243f0f9380ae000718c7e1f430f98000e090947e1f06b038043f0f8352a3e71b048043f0f8009ce0e080487e0d00015c1c121e8081e1f06b83824021f87c9ce370000020120103c00a0007048620f0f8359ac0e090083e0d20b8001c120103c060d6
  | 7, 0, 1 => 0x718c7e1f068147ce0e093d0043f0f835cc6021f87c1a001f39401c020787c1a3e7002442012010fc9cc700918c043f0f835cf60e090087e0d21b848043f0f9380a5576b038247e1f87c9ce0e090087e0d0290dc00021f87c9c3e2ab00020223f8087e0d6578387e1f068147ce00070487e1f0683180057090083e0d20b048048b0f83400057
  | 7, 0, 2 => 0x7048c63f0fa192ae0e080482a3f0690dcc6be010fc3e0d1f38006c120103c3e006070487e1f273dc0ae12010fc3e0027015c000e1f87c9c051f3000043f0f8009c3e60704024f6010fc1ae005784024021f80181c10540487e0d02bbd41c10090547e0d70704c24020787c1aed907048043f0f939c00121f87c1a2302b0015a10090087e0d6
  | 7, 0, 3 => 0x73e42012010fc1ae0e090087e1f06b21c043f0f8347c557c38001c12188fc3e4e6070d820021f8349ce0e090081e1f069f1c007f090fc3e0d02b03824021f87c1ad170003844021f83486c000704c20021f83581c12011f41e1f06b8382463188fc3e0d70704804e20787c1ae7b070487e1f27015c000e080487e0d08b0001c121f87c1a696
  | 7, 0, 4 => 0x111fc24311f87c1ae0e42048043f0690dc2452408081e1f06b8382022010547e0d707040243f06815f8e00000081e1f000f952236090087e1f27384804991f87c1ac8707048043f0f835f6e0e7d048043f0f835dac0e090fc3e4e02b8002402078cc3e00608048043f0690caae0e0103c3e0d208f9c1c3f0f8340a3e2ab8001c12358fc3e0d6
  | 7, 0, 5 => 0x70481e1f5a8340ae0e08048043f06b4dc1c100918c040f06b848047e1f87c1a557001ec24020787c00c0e09148040f0f801c1c3f0f83400051f3ba424021f87c1a5577e83824021f87c1aeaf1b048043f0f801cfe12010fc3e0d1939fc2402188fc3e0d7070487e1f270152ae0e09009323f0690dc1c37090087e1f06b80024020787c00056
  | 7, 0, 6 => 0x244043f0f9387cc006b048040f0f80181cbb0903c3e0d02b848047e1f87c1a00708048de021f83400e003d84024991f83581c13090087e1f273838247e1f87c1a977000382022010fd0cc710704024151f835c000e08048040f2733f81c10090087e0d7000386c100103c1ac0e080487e0d0290dc0010092f8043f06b04024021f83400437
  | 7, 0, 7 => 0x7048043f06a3486e00090fc3eff0681581c10110087e0d02b9c42012010fc1a55707048040f7387c1ae57090081e1f06905d5e12010fc3e0002b874243f0f834000573d838247e1f87c1ae00578087e1f000f99c00e090087e0d21b8382612188fc3e0d707048043f5e83486e0e090087e1f06a01d2212010fc3e4e02b8487e1f06814aac87
  | 7, 0, 8 => 0x90087e1f068012eed9070d820021f835c009108048043f06b000240f0f8340a55607048a4021987c1ae7107040243f06815ce210090087e0d0038386c120103c3e4e74d8487e1f06814aae22090fc3e0d02955d0a12010fc3e0d1938d824be010fc3e0d7578386c10010fc1ae0007040240224835800120107c1a412ab1ec1c10110087e0d7
  | 7, 0, 9 => 0xe8484a3f0f83400e22090fc3e0d00015c1c6608048040f06b800e012010fc3e0d6070fc3e0d02bf07ce0e090fc3eb527015c000e0907c1a4102b4001c121f87c1a057070402463010fc9ce0007049141f0681581c120103dd81f06b80024020f83400416070d82063010fc1ae0e090fc3e0d02a5dc1c22093cc7e1f06b83820121f8340a397
  | 7, 0, 10 => 0x38243f0fa192ac125f0087e1f06815c1cbb090fc3e4e02b8382402078cc3e4e73d838243f0f8340ae005f0087e1f068f9800121f87c1a05483038c6020787c1a3e7000481e1f068000ac004d8487e1f06c05824021f87d3c0d0038001c120a8fc1a43607048043f0fa1864e9b090fc3e0d00015c24520103cbe1f06b8001c36080087e4e6
  | 7, 0, 11 => 0x488d824021f87c1ae00070480459069058000e08048363f06b00024021f83486556070d820021f834aaf0207048623f0f835c1c48090087e0d21b9bc043f0f834003e7001ed323f0f8347cc0e08048043f06b21c1c120103c3e4e02b848043f0f8352a5570704024520103c1ae00070081e1f270f98e21054048043f06b8001c121f87d6afc6
  | 7, 0, 12 => 0x704c6c10010fc1ae0e090fc3e0d02831c00121f87c9c052ab1401c120107c1a4170804804151f834aae00070487e0d0290d824be010fc3e0d4ab83820121f8340b01700048043f0680086c12318fc3e0d02955c1c36080087e0d00384804251f87c1a00700049161f068000ac0e090fc3e0d02a55c000e090083e0d65b048043f0f83400957
  | 7, 0, 13 => 0x704024021f8360ae0e1b04150021f835c1c63010fc3e4e1f3800243f0f8009c05648848043f0f8340ae10090082a3f06801c0091010fc3e0d1f30382012820087e0d70704804a90f8340ae0e08048040f0690dc1c120103c3e0d1e3848c63f0f8340005728038240f0f8340ae0e090087e1f5aa55c1c12010fc3e0d81b83842120103c3e0d7
  | 7, 0, 14 => 0x7148040f0f8347ce0000048041f00105440120103c3e0d2ab848043f0fad41a55707048d63f0f8352ee000704024024583581c12010fc3eae06b83824023f03c3e0d74783824020787c1ae12010fc3e0d15155c000e08048040f00303a0c121f87c1a0574288824021f87c1ae7b0704024151f835c24020787c1a412ab848c6be1f87c1a057
  | 7, 0, 15 => 0x38243f0f834f4c000704044151f835800124c8fc3e0d6431ec2012010fc1a55700039a410010fc1ac1344848043f0f835c24021f87c1a0015383840120107c1a41707040242d010fc1ae5707048041f06905c1c120787c1a4102b880e4120103c3e0d7070087e1f068f990e120103c3e0d00105c2012010fc1a052ab8487e1f06814aaf87
  | 7, 1, 0 => 0x3d83820121f8340ae7b08048043f06801c1c22090083e0d20b9c41c10090081e0d708048043f068000ae00091f87e1f0695581c200903c3e0d02b88024020787c1a00711048043f0f83546e12010fc3eb506801c1c6208048043f06b800201d010fc1a0060000024020787c46abb090087e1f06955c007f090c47e1f06b00000120787c00055
  | 7, 1, 1 => 0x7048040f2c83482e0e1b048048b0f835c1c220903c3e0d02b800e2a8090087e0d60004044021f834aac0e08048043f2710ddac0e091ac7e1f06baec24021f87c1a007070d820021f83486e0e4204024151f835d08ad08048043f06b83825073f0fc3e0d7070d824020787c00e0e1f87c1a05808f9c1c4808088043f06b83824020787c1a977
  | 7, 1, 2 => 0x38040f0f8007cc0e090081e330f801c0010090081e5f06b2102012010fc1a5570003820221f8340ac0008088043f068018267f090087e1f06b8015e121f87c0005607048047e1f87c9ce0e08048043f06a9dc1c12010fc1a4e21b838243f0f8361005700038243f0f83500c00488487e1f27015800123f0fc3e0d00326c1c120787c1a057
  | 7, 1, 3 => 0x704024151f8351ae0e0808804311f835c1c84080487e0d02b8087e1f068147c5570003824521987c1ac8408048043f06801d3612010fc3e0d64383824020787c1a957072c024021f87c9ce000704044021fa3581c120122c3e0d02b8001c024587c1a3e6090087e1f0695612e0e3b848041f06905c0050090081e1f00303824020787c00057
  | 7, 1, 4 => 0x11048623f0f834aae0e090087e1f2725dc1c28090081e1f06b83824021f87d840d7090087e1f0680060e002b848040f0f835a040e093cc7e1f06b83a14121f87c1a05707048c6020f83482e0007049e63f0f8358000e090081e0d21b1c41c10090087e4e73d8087e1f068f8aae71070d820021f835c1c12010fc3e0d58b8382022010fc1a327
  | 7, 1, 5 => 0x497c3f0f8340ac36090081e5f0f835d360e090fc3e4e02b83844121f87c9c05707048c60f0f8340ae00090081e1f0010581d0c08048043f06b8087e1f068000a3e7072102012010fd1ae0e8584024021f835c24021f87c1a322ab84804311f87c1a5570007424020787c00c0e0918c1e330f835c1c10090087e0d6fb8382012010fc1aa27
  | 7, 1, 6 => 0x5783824021f83486e7b07048623f0f835c1c10093d82a3f06b838243f0f8340a3270008024020787c00c12010fc3e0d000c9c1c120103c3e0d2f3838243d0107c1a41709008623f0f83400e12378fc3e0d00015c4412188fc3e0d0038382012868087e0d700038240f0f9380ac0e08048041507835cf60e1f87c1a051f39ec043f0f834003e7
  | 7, 1, 7 => 0x3803824021f87c1ae00080482a3f06955824020797c3e0d02b83824020787c1a2a707048043f0f9392ae000103cbe1f068f980022090081e1f0030382012010fc1afc70712020120a8fc1ae120103cbe330f835c0012128fc3e0d00303840121483c3e0d738048043f0f8352ae0e090b4043f0690dc1c10090fc1a8d02b838240a1f87c1a327
  | 7, 1, 8 => 0x704024024a03486e4808048043f06955c0010090547e0d0030001c10010fc1a2a60003824a90f8340ac0e08048040f06815c1d0e08048043f06b83824021483c3e0d7000382012012501ac0007048043f2710d81c120103c3eb506b8001c36010fc1a436070402402078cc1ae0e08048043f06af1dea0e08048043f06b8382463010fc1a437
  | 7, 1, 9 => 0x7074243f0f8340ae0e090081e1f068b9c000e091f81e1f06b03824520107c1a41707048043f0690caae0e090081e1f069d1c0085090087e1f06b0382012010547e4e70003840100103c1ac12010fc3e0d2ab21c1cbb090081e1f06b83824631f87c9c05709148040f0f834aae0e08048de021f835c0091090fc3e0d02b1ec1c10090081e0d7
  | 7, 1, 10 => 0x70487e1f0681590e0007040242d1f835824021f87c1a006438001c10110081e0d6000382012010fd3ac0e091481e1f06815c0010090fc1a052ab03908100906c7e0d7000382012158fc1ac12290081e1f06801c1c120787c1a053e38389010090fc1a05707048fa0f0f8340ae12010fc3e0d00345c1c122903c661f06b9202012010fc1a007
  | 7, 1, 11 => 0x390812010fd1ac0e090087e1f5a939c1c8408048040f06b9ec24991f87c1ac870704024021f83472e0008048043f0688d80010090fc1a0002b0382012010fc1ac671b848043f0f83400e00090087e1f06a8d81c12010fc3e4e1538382012168fc1a43700048c6020787c00c9b090087e1f06955c1c130918c7e1f43383824021f83400437
  | 7, 1, 12 => 0x448d824021f87c1ae0e0103c661f068f9c0010090087e0046b1ec1c10090087e4e73d8386c10010fc1ae0e54048043f0690dc24024c8fc3e0d4bb83824021f83486df70707424251f87c1ae9b090087e1f06801c1c10090087e4e02b8001c1009008060d60704024021f939eee710804804991f835c1c20090081e1f273838043f0f835f83e7
  | 7, 1, 13 => 0x70404463010fc1aed6091f87e1f06955c1c6f010fc3e0d1f3838243f0f8340a8073d838040f0f8347ce0007048041f001058000e091f87e1f2733581c121f87c1a7a7002c824021f87c9cc0e0103c3e0d028f9c6c121f87c1a052ab8397612010fc3e4e707048c67e1f87c1ae0e09028043f0f835db20e091f87e1f06b8384412050fc3e0d7
  | 7, 1, 14 => 0x8783824311f87c1ae0e68048048a0f835c000e0922c3e0d02b36424021f87c1a5570704024151f8349ce0e090087e1f06a55c6c12010fc3e0d11b8001c120787c00056000382022010fc9cc36090fc3e0d00015c000e240482a3f06b03824020787c1a3270704804310787c1ae710704024021fa75c1c22090c41e1f06b9c41c10090ac7e0d7
  | 7, 1, 15 => 0x72102012010fc9ce7b090fc3e0d02955c1c3642040043f06b83824021f87c1b10707048043f0690d78eca07048040f0f835c1c12010fc3e0d06383844121f87c1a0c70003820021f83464cd6070487e1f06a01c000e08088623f06b0382012010fc1b01707048043f0690dcae001f87c1a051f1558000e090081e5906b358247e1f87c1a007
  | 7, 2, 0 => 0x888382012010fc1aed6090fc3e0d02955c1c021f87c9c051f39ec243f0f83400057070087e1f273dc7ce00070402415078358243f0fa781a0002b848043f0f83446057000087e1f0688c7cc0009148040f0f8018003f0f83400051f303824631f87c1a05700048623f0f834aacd9070487e1f06815db212010fc3e0d0038001c12012501a436
  | 7, 2, 1 => 0x38242d1f83486c0e09008623f0f939c1c4808048040f06b8384412188fc3e4e700048045f0f83482c7f090087e1f06815dac0e093cc7e1f06b888fe121f87c1a0570704c2022010fc1ae0e08048043f06ae1c1c10090fc1a4e02b80024311f87c1a0063d838043f0f9387ced93d849323f0f835c1c22090fc3e0d34b848c6021f87c1aa17
  | 7, 2, 2 => 0x1c120100c1aa5707048040f0f835c1c12188fc3e0d1939c41c12010fc1a43700038201d010fc1ac0007040240206905800120797c3e0d02b4001c10090087e0d7000382012012281ac13090087e1f06955c1c120103c3e0d6438386c10010fc1a8d70704024020780c1ae0008048040f0695581c12358087e1f06bb58243f0f83400057
  | 7, 2, 3 => 0x2c824021f87c1ac0e08048c6151f835c0012378081e1f00303826121f87c1a05709848043f0f83400e0e010fc3e0d808f9c1c120103c3e0020b8002012010fc1a906000382012078340ac0007048520f0f83582012010fc1a5582b80020120103c1a00607048041f0690478e0e090087e0d4310dc00120103c3e0d36b2bc1c10090547e0d7
  | 7, 2, 4 => 0x8048c6021f834aaf020704044021f835c001009009160d0030382112090087e0d7000382012318fd0cc0e1b048041f06905c1c130818c043f06b8382012010fc1a9578783824021f87c1ae36090081e1f06955e040e091f87e1f06b83840120103c3e0070003820120a8fc9cc00070d820151f835826125f0087e1f06ba6c1c120103c3e0d7
  | 7, 2, 5 => 0x3104024021f83400e120103c661f06955c1c12010fc3e4e6438d824021f87c1a907070d8240f0f8340ae36090081e1f06801c1c12290081e1f2738002012010fc9c556070fc3e0d270147ce001b040043f0695581c10090547e0d2ababc1c10090fc1a0570704044021f83486e0e2404024021f939c1c9f090fc3e0d02b8487e1f5a8340a557
  | 7, 2, 6 => 0x4024021f8009cc0e090081e1f06b5dc0036080087e0d00303824021987c1a4170704024151f83400e120103c3e0d02955dac0e091f81e1f06b8382012318fc1a0570003820121f83472c000103c3e0d1f1558243f0fad41a0002b8382507010fc3e0d708048c6021f83400e5007040240207835c1c77090081e1f06baec243f0f8340a557
  | 7, 2, 7 => 0x5d8487e1f068000ae120103c661f06801c1c12012283e0d65bb641c120103c3e0d70704024021f939a6e8507048043f0f835e040e090fc3e0d02b83a2610090087e0d707048041f069040ae100918d7c021f835c1c12010fc3e0d1838001c10090fc9c05600038041f069047cd00070087e1f068f9c000e012283e0d1f30001c36080fc1a056
  | 7, 2, 8 => 0x3820a4010fc1ac00090087e1f06a85824021f87c1a05483848040f0f834000570745024021f87c1ae00010fc3e0d1f2418000e0787c1a051f30d824024587c1a0070708024021987c1ae9b07048043f0f939c00020787c1a001f3048040f2f87c1a41700038240a1f87c1ac0e0903c661f06815c1c12010547e0d21b9ec1c120107c1a417
  | 7, 2, 9 => 0xe8a848043f0f835c40120103cbe1f06b83820a8090547e0d7388382022010fc1aee00704024021f835c1c12378fc3e0d02b83820120103c1a4170704024021faf41ae7b070481e1f06815c6c12010fc3e4e2ab83820121f8340a55759048043f0f939eeeda07048040f0f835c1c12010fc3e864ab84024021f834aaf87
  | 8, 0, 0 => 0x1c10090fc1a056000002012010fc1a0060003824021f87c1ac870003824520103c3e0d7000002012010fc1a556000389010090087e0d7000383a12010fc3e0d7000382463010fc3e4e700038243f0f8350c057000001c10090547e0d6000012212010fc3e0d60003804991f87c1a3e70704c4412010fc3e0d86b1ec1c12010fc3e0d86b03824021f87c1a058000382012010fc1a8d7
  | 8, 0, 1 => 0x43f0f834003e6003641c12010fc3e0d7001ec24021f87c1a557000394812010fc3e0d700048043f0f8340a557003581c123f0fc3e0d700000043f0f8347c556000001c120122c3e0d6000386c121f87c1a057000001c120103c3e006000d824021f87c1a007000d824021f87c1a557810384412010fc3e0d80704c2463010fc3e0d80026c1c12010fc3e0d700038243f0f8340b017
  | 8, 0, 2 => 0x70d824021f87c1a4e80003824991f87c1a057000382612010fc3e0d7000001c10090081e0d60003824021f87c1af870000024020797c3e0d6003581c121f87c1a0570035824021f87c1a00700088fe12010fc3e0d7000001c12188fc3e0d6000382012010fc1a4e70035824021f87c1a557001ec1c121f87c1a057001ec24021f87c1a00700048043f0f83400057000001c3f0f8340a3e6
  | 8, 0, 3 => 0x3824020787c1a057000001c020787c1a3e60003976121f87c1a057000382402078cc3e0d70708824021f87c1a058004081c12010fc3e0d7000001c10090087e4e6000001c36080087e0d600038243f0fad41a057000382012318087e0d73d83824021f87c1ac88000384412010fc3e867000386c120103c3e0d707048043f0f8349c05800038043f0f8349c3e7002bc1c10090087e0d7
  | 8, 0, 4 => 0x70d824021f87c1a558800382463010fc3e0d85783824021f87c1a058002bc1c021f87c1a3e700000243f0f8340a556000382463010fc3e867003581c120103c3e0d7000386c12010fc3e4e7000382012010fc1a007070d82463010fc3e0d86c8386c12010fc3e0d800038246f010fc3e0d7001ec1c120103c3e0d7000382012010fc1a557578386c12010fc3e0d83d8384412010fc3e0d8
  | 8, 0, 5 => 0x38043f0f8347c5570704c6c12010fc3e0d86cb581c12010fc3e0d800000fe12010fc3e0d6001ec1c12010fc3e4e7070d824021f87c1a0083d8382463010fc3e0d80003824021f87c9c0570003824021f87c9cf776c9ec1c12010fc3e0d8000001c021f87c9c3e60003820a8090087e0d707048c6021f87c1a0580000024021f87c1a23600038c6021f87c1a3e700000243f0f83400056
  | 8, 0, 6 => 0x3824021f87c1a977000382012010fc1a8670000024020787c1a556001c41c10090087e0d70008824021f87c1a55700038243f0f8349c0570007424021f87c1a00700039a412010fc3e0d70003824023f0fc3e0d7000382012010fc1a43707048043f0f8340005800038043f0f834003e7003581c12010fc3e4e707048c6021f87c1a95807048043f0f8340a5586b0382463010fc3e0d8
  | 8, 0, 7 => 0x3824021f87c1a957813581c12010fc3e0d80708824021f87c1a328070882402188fc3e0d8001ec24024c8fc3e0d70000024021f87c1a906000001c120787c1a0560000024020787c1a0060026c1c121f87c1a0570003824021f87c1af770003844121f87c1a0570008824021f87c1a00707048043f0f8340afc8000001c120107c1a416004001c12010fc3e0d7000001c12012283e0d6
  | 8, 0, 8 => 0x48043f0f834aaf8700048c6be010fc3e0d7000001c121f87c9c0560000024021f87c004e6000382012010547e0d700038043f0f8350c3e70003824631f87c1a05700048c6021f87c1a007001401c120103c3e0d70000024021f87c9c556000001c12010fc1a436002bc1c121f87c1a0570035824024c8fc3e0d700048c6021f87c1a5570000024024587c1a006000001c12318fc3e866
  | 8, 0, 9 => 0x1c10110087e0d6000015e12010fc3e006000012212010fc3e4e6000001c123f0fc3e0d60003844120103c3e0d7000397612010fc3e0d707048043f0f8340b018001ec1c10090087e0d7000382012010fc1a05700038243f0f834000570003840120103c3e0d70003824021f87d6a0d70000000120103c3e0050003824021f87c1a2a70003824020787c1a41700038243f0f8340a557
  | 8, 0, 10 => 0x48de021f87c1a00700000f6124c8fc3e0d63d83824021f87c1a058000001c120103c3e4e6001ec1c021f87c1a3e70000024be010fc3e0d6000384412010fc3e4e70003824630103c3e0d7801ec1c12010fc3e0d800038043f0f8340a3e7070882463010fc3e0d800038243f0f8340afc7000382012012647e0d76b03824023f0fc3e0d8000390810090087e0d73d8386c12010fc3e0d8
  | 8, 0, 11 => 0x6b03824021f87c1a9780003824021f87c1a327000382402188fc3e0d7000384412188fc3e0d7
  | 9, 0, 0 => 0x704804991f87c1aed607048043f0f835cf60e090087e1f06b83824021f87c1a05700038043f0f8347cc0e1b048043f0f835c000e08048043f06b03824021f87c1a86707048043f0f83400e0e090087e1f06955c000e090087e1f2730382463010fc3e0d75783824021f87c1ae0007048040f0f83581c22090087e1f06b83824021f87c1a4e7
  | 9, 0, 1 => 0x70487e1f0681580012010fc3e0d00300024021f87c1a556
  | 10, 0, 0 => 0x1c12010fc3e0d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03ff223fcfff2b20fc00ddc03000d4d0fc00ffc03000ffff03ff003fcfff000fea68eb3fcbfb7b6f03ff003fcfff000ffe68efbffbfb7f70e99799400404808
  | 0, 1 => 0xfebfffb7fcffffbefffffffc004048080e997997b4f2fe1e0fc00ddc03000f5f0fc00ffc03000ffff03ff223fcfff0a0ffe68efbffbfb7f70019700000404000
  | 0, 2 => 0xffc4044bff282545aa228ab2e09792b2f0268003fcbfb000febffeb3fcfff7b6fffffddfffffff5fffc4044bff2825450fd97ffc03404fffffe68efbffbfb7f7
  | 0, 3 => 0xab228af2e29792f20e800fb400000fbeffdd7ddfff686d4d0159714c03404849f03ff003fcfff0000e99799400404808fffffefbfffff7f7f03ff003fcfff000
  | 0, 4 => 0xfebfffb7fcffffbef0268623fcbfb7b6f01d7003fc6860000fd979dc03404849f166866bffbfb7f7ffdd7ddffffaff5ffffff44bfffff545ffffffffffffffff
  | 0, 5 => 0xf03ff003fcfff0000000000000000000f03ff107fcfff808fffffffffffffffff03ff003fcfff00000000bb400000abaf03ff003fcfff000ffffffffffffffff
  | 0, 6 => 0xfffffddffffffd4dfffff44bfffff545f166866bffbfb7f7fea68eb3fcbfb7b6f03ff003fcfff00000228220000500a0f01d7003fcfaf00000228220009792b2
  | 0, 7 => 0xfc3f8f2348fd0fa0003bfbb400d7dabaf17ff04bfffff0410000000000000000febffeb3fcfff7b6f0268003fcbfb0000fc00ef8030007f7f17ff04bfffff041
  | 0, 8 => 0xfd97ddc03404f5ffebfffb7fcffffbe0140704c03004049ffe68efbffbfb7f700197104004048080ebbfbb4004548a80140004803000041f03ff000034047f7
  | 0, 9 => 0xfc00cd803000757f16686684b0d01e1f03ff003fcfff000ab228af2e39792f3ffc4044bff2825450159766bb7f2f1e1febf8fb3fcffbfb6fffffefbfffff7f7
  | 0, 10 => 0xfffffffc03404849ffe68ef80000000000000003ffbfb7f7f0268223fcbfb0a00fd979dc03404849febfffb7fcffffbeab228af2e29792f2fffffffffcffffbe
  | 0, 11 => 0xfebfffb4004048080fc00ffc03000fff0e997994004048080fe28ffc03979fffffff8fff4bfd0ffff03ff00000404000ab628afae39792f3febfffb7fcffffbe
  | 0, 12 => 0x19710400404808fffffffffffffffff0268223fcbfb0a00e99799403404849febff997fcfffe1effffffffffffffffffe68efbfcbfb7b60e800893b4b2b616
  | 0, 13 => 0xfebff997fcfff808f0268623fcbfb7b600000003fcbfb7b6ffff8ffbffffbff7f03ff003fcfff2b2fffffffc004048080fe28ffc03050fffab228af2e29792f2
  | 0, 14 => 0xffc4044bff282545fffffffffcffffbef0268107fcbfb8080140004803000041febfffb3fcffffb6fffffffc00404808fffffffffffffffffffffffc034049e9
  | 0, 15 => 0xffdd7ddc00404808f03ff003fc686000ffffffffffffffff0e800fb400000fbefffffffffcfff8080fc00ffc03979fff0140004803000041f03ff623fcfff7b6
  | 1, 0 => 0xe9979940040480800197003b4f2f000fffffffc004548a8ffffffffffffffff0fc00ffc03000fffab628afae39792f3febfffb4004048080fc00ffc03000d4d
  | 1, 1 => 0xffffffffffffffff0e997997b4f2fe1e0e800893b4b2b616fc3fff2748fd4fa8febfffb748fd4fa8fc3fff23fcffffa0fffffddc0040480800000003b7b2b7f7
  | 1, 2 => 0x9792b2fc3fff2348fd4fa001400668030001e1fc3fff2748fd4fa8f03ff003fcfff7b6fc3fff2748fd4fa8fffffffc4b4d49e900000003b4b2b616
  | 1, 3 => 0xffc40ddfff282f5f0fd97ffc03404fff0e997997b4f2fe1efc3f8f2348fd0fa0fffffffc03404ffffffffffc00404808f03ff00000404000febff99400404808
  | 1, 4 => 0xf03ff003fcfff0a0f03ff107fcfff808ffdd744bfffaf54500000003ffbab757000001040000080800000003fcbfb616f03ff107fcfff808
  | 1, 5 => 0xffffffffb4f2fe1e0e997997b4f7febefffffffc00404808fffffffc4b4d49e9ffc4054fff282d4dffdd754fff686d4dfebf8fb748fd0fbeffe68ef800000000
  | 1, 6 => 0xfebf8fb7fcfd2fbe0fd979dfb7f2fe5f0fd97fffb7f2ffff0fc00ffc03000fff0e99799400404808fffffffc484d480800000220000000a0ffe6844bff2d2545
  | 1, 7 => 0xfffffffc03404ffffebff994004048080e997997b4f2fe1e0019710400404808ffc40fffff282ffff16686684b0d01e10fd97ffc034049e90e997893b4f2f616
  | 1, 8 => 0x3ffbfb7f700000000000000000fc00ffc03000f5fffdd744bff686545fffffffc034048490e997997b7f2ffffffdd7cdbfffaf7570fc00ffc03000fff
  | 1, 9 => 0xf03ff003fcfff000fffffffc004048080e997997b4f2fe1ef03ff003fcfff00003c000dc0300005ffffffffffcfff80800000003ffbfb7f700000000030007f7
  | 1, 10 => 0x3000041ffffffffff686d4dfffffffc00404808f0268620480d01a0f16686684b0d01e1fffff44bff68654501400668030007f7ffffff6bffffffe5
  | 1, 11 => 0x19710400404808fffffddfffffff5ffebfffb7fcfff808f03ff1040040480801407048b702f041fffffffffcffffbefffffffffffffd4df0040003fcbab000
  | 1, 12 => 0xfebfffb7fc686d0c0e997997b4f2fe1e0019700000404000fffffffc004048a8f16684484b0d0141f03ff003fcfff000ffdd754fff686d4dfffffffc00404808
  | 1, 13 => 0xfffffffc00404808fc3f8f2348fd0fa000000003fcbfb7b6febff403fcfff504fffffffc4b4d4949fc3f8f2748fd0fa8ffc4044bffbfb545fc268e23fcbfb7a0
  | 1, 14 => 0xf0268000480d0000febff997fcfffe1efffffffffcfff808febff997fc686c0cf03ff003fcfaf000febff997fcfff808fffffffc0040480800000003ffbfb757
  | 1, 15 => 0xfd97ffc00404808ffffffffffffffffffffffffffffff5f0e80099400000e1e00000000000002b2ffc4066bff2825e5ffffffffffffffff00000003fcbfb000
  | 2, 0 => 0xfebff997fcfafe1effc40ffc0000080800000003ffbfb7f7fea68893fcbfb61600000000000500a0fffffffffffaff5f0fc00ffc00000808fffffffffcfffe1e
  | 2, 1 => 0xfffffffffcfaf808fffffefbfffff7f7febff893fcfff616fffffef800404000fffffefbfcfff000ffc40fffff282d4d00000003ffbfb5450e800997b4202e1e
  | 2, 2 => 0xffdd7ddffcfaf808ffc4044bff2827f7fffffefbfffff7f7ffe68efbfcbfb000ffffffffffffffff00000000030001e1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffff00000000000000000000077c00000ffffffff8fffffff071ceb8688390820000fffff883fffff000ceb8688390820000ceb8688390820000
  | 0, 1 => 0xcebf6f8390fe7f8effffffff90820000ceb8688390f27e0e0000000000000e0e0000070000000f8efffffffffffff1f1fff86883ff820000fff8f883ff838000
  | 0, 2 => 0xce904003900000008a28288280820000fff8e883ff838000cebf688390fe7000fffff883fffffe0effd04003ff0000000007177c007c7ffffff8e8f3ff838070
  | 0, 3 => 0xab28a8f2e2838070314097006f018f8efff86883ff8200003147977c6f7dfffffff8e883fff3f000ceb8f8ff90838071fffff883fffff000fff8e883ff838000
  | 0, 4 => 0xceb868839082000000070700007c7f8efff86883ff820000fff8f8ffff8380713147977c6f7dfffffff86883fff27e0effff6883fffe7000ffff6f83fffe7f8e
  | 0, 5 => 0xffffe883fffff0000000907c00018071ffffff8fffffff8ffff86883ff820000fffff883ff8380000000077c00000fffffff6883fffe7000ffffff83ffffff8e
  | 0, 6 => 0xfffff883fffff000fffff883fffff000314707006f7c7f8efff8e883ff838000cebf688390fe70000007977c000d81f1fff86883fff270000007977c007dffff
  | 0, 7 => 0xcc3f0f0300fc0f80002fbffc00fffffffffff8fffffff071314090006f018000fffff883fffff000ceb86883908200000000007000000070cebf68ff90fe7071
  | 0, 8 => 0x707e0ecebf7f8f90fe7f8f3140907c6f01f07ffff8f8ffff8380710007170c007c7f8fcebfffff908f81f13140907c6f018071fffff88390820fff
  | 0, 9 => 0x3147977c6f0d81f1fffff883fffe7000ab28a8f2ef838071ffd0d003ff018000ceb86fff90f271f1cebf6f8390fe0f80fffff8f3fffff070
  | 0, 10 => 0xffffffffff838071fff8e8f390fe7f8f000000006f7dfffffff8e8f3ff838070ceb868ff90820071ffffff83ffffff8ebb68b8f2ef838070ffffffff90fe7f8e
  | 0, 11 => 0xcebf6f83908200003140977c6f018ffffff8f883ff8380000007977c007dffffcc3f0f0300fc0f8efffff883ff838000bb68b8feef838071cebf6f8390820000
  | 0, 12 => 0x70700007c7f8effffeff3fffffffeffffffffff8f81f1ceb86883ff838071fffff883fffffe0efff8e8f3ff838070fff8e8f390820000cebf7f8f908e0181
  | 0, 13 => 0xfffff883fffff000314797006f7dff8e00000000007c7f8effff6f83fffe0f80fffff883ffffffffffffeff3908200000007977c000d8fffab28b8fee2838071
  | 0, 14 => 0xffd0d07fff018071ffffffff90820000fff8ef8fff838f8f0000007c00000071cebf6f8390fe7f80ffff6f8390820000ffffffffff838070ffffffff908201f1
  | 0, 15 => 0xfff8688390820000fffff883ff820000cebf6fff90fe7fff0000070000000f8efffffffffffff0000000077c007dffff314080706f018070ffffff83ffffff8e
  | 1, 0 => 0xfff8f88390820000ceb8688390f27000ffffffff908f81f1fff8e8f3fff3fe7e0000977c00018fffab28a8fee2838071ffffff83908200000000077c00000000
  | 1, 1 => 0xfffffffffffe7f8efff8f883fff3fe0eceb8688390820000cc3f1f0f00fc0f80cebf6f8390fe0f80cebf6f8390fe7f80fffff883908200000000000000707fff
  | 1, 2 => 0x7dffffcc3f1f0300fc7f800000077c000001f1cc3f1f0f00fc7f8ffffff883ffffff8ecc3f0f0300fc7f8effffffffff8f81f10000000000707e0e
  | 1, 3 => 0xffd04003ff000e0eceb86fff90820fffceb8688390820000cc3f0f0300fc7f8fffffffff90820fffffffffffff838000fffff88390820000fff8e88390820000
  | 1, 4 => 0x7c7f8ffffff883fffff1f1fffff883fffffe0efff86883fff27000000000006f707e0e0000070c00000f8f000000006f7dfe0effffff8ffffff000
  | 1, 5 => 0xffffffff90f27e0eceb8688390fffffffff8e8f390820000ffffffffff838070ffd0470fff000f8fffd04003ff707e0ecc3f0f0300fc0f8efff8e8f390820000
  | 1, 6 => 0xcebf4f0390fc0f8eceb868ff90f27e7fceb86fff90f27fff0000077c00000070cebf7f8f90820000ffffffffff8f80000000077c000001f1ffd7d003ff0d8000
  | 1, 7 => 0xffffffff90820070fffff88390820000cebf7f8f90fe7f8f0000000000707e0effd0477fff000fff3147977c6f018070ceb86fff908201f1ceb8688390f27000
  | 1, 8 => 0x6f7c7f8e0007170c000c01810000077c00000e0effd75003ff7c7000ffffffff90820071ceb8688390f27ffffff86883fff270000000007000000e7e
  | 1, 9 => 0xffffff8ffffff181ffffffff90838071ceb8688390f27000fffff883ffffff8f3140907c6f01807fffffffff90fe7000000000006f71fe7e0000000000000fff
  | 1, 10 => 0x6f018071ffffffffff820000cebf6fff90820000314797006f0d8180314080706f018070fffff883ff8200000000077c00000fffffff6f83fffe7f80
  | 1, 11 => 0x7170c00000000fff8e883fff3fe0ecebf6f8390fe7000ffffff8f9082000033c0f0fcff03f071ffffffffffffff8efffffffffffff000fff86883ff820000
  | 1, 12 => 0xcebf6f8390820000ceb8688390fe7f8f00071000007c7000ffffffff908201f1314790006f0d8000fffff88390fe7000ffd7570fff000000ffffffff90fe7f8f
  | 1, 13 => 0xfffff8f390820000cc3f1f0f00fc0f81000000006f7dff8ecebf688390fe7000ffffffffff8f8000cc3f0f0f00fc0f8fffd04003ff7df000ceb8688390820000
  | 1, 14 => 0x314790006f0d8000fff8e883fff3fe0effffffffff838000fffff883ff820000fffff883fff27000cebf688390fe7000ffffffff908e0181000000006f7dfe0e
  | 1, 15 => 0xceb86fff90820000fffffffffff3fe7efffffffffffffe0e0000000000000e0e0000000000000fffffd0477fff0001f1fffff8f3fffffe7e000000006f7df000
  | 2, 0 => 0xfffff883fff27e0effd0477f90000000000000006f018070fff8e883ff83800000000000000d81f1fffffffffff27e0e0000077c00000000fffffffffffffe0e
  | 2, 1 => 0xfffffffffff27000fffff8f3ff838070fffff883fffff000fffff8f390820000fffff8f3fffff000ffd0477fff000000000000006f7df000ce90400390000e0e
  | 2, 2 => 0xfff86883fff27000ffd04003ff000ffffff8e8f3fff3f070fff8e8f3ff838000fffffffffffff07000000000000001f1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 278 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 278 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 278 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 278 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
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
  | 4 => 42
  | 5 => 316
  | 6 => 1700
  | 7 => 2970
  | 8 => 793
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf83041bbf4682be3eb137a86e13a155ed82fcf0fd44a5371d1f8b1a7bdf6adbeb156995ba03086dd9e693fe19dd57b6a94b444e48c9f36678af75c71868f495682334ff36c67a25968cba96e6651e6aa636683d062da2e9a5f46b41a5ebbe9965e28251f5d6d69015b398b234cf1e01c42a6f7a94285f9a83f93b2963effee1f3d92987539dbb1a62f2800272dc9a91c2d7f0ada177d578913aa8bc5114f80520647128605c7be38
  | 5, 0 => 0x37115c6536c52adb36974930364ed476354e351734839ada337887ba3134b463311105d430d1d61330ce431e309b5ffb300d0d392f613fb62ea1d4af2bbb84f42ac6d0ee2aa6704c2a6969002a68bc2b29c1b5cc291ae86b291a3b9627e38677276cd462273a0f4626912eb12603840424de99662496b4fe2402f08723ef40e4238758c4233035c4223120392135b6fa212f9013203828fb1f49e36e1edeb40e1e2b67a91d62911b1d0647a81bbcc0801b7ce4761b71f72a199f60901970ba3e195e22e118bd92c516bd73f916988407119df914114f80520e2d92aa0d33b3110b40852b0ac26118089824ec07ede7d1078d5cd7034c978f0184498d002a6528
  | 5, 1 => 0x6f4da7186e1aed746ce624a66b1c175c6a4cc6326a16127669366ab76921ef1a6851dff668406519673c92be66ba5cdc660e84f565f6056364f17df2649a59a26406952b62e7911862af57aa61a067a261552f8b6142763d61399959608c85a56059d6d85ee258b25c5530665bbd010e5a4cdc2d558417d9557fabe3545f7913545d12bd54496f70543a516853651e74509b01af502713244f7533f14ebcbc2b4dba270e4ba9d3944a73714a47c94823476d470e45b965b14591828843a531364362a10542048821417725413ed9dafb3eaed9303e736ecd3ad034673abe15b93a507fd939b59e823921da0b390b934838390831381474ee37e5c9c5374a9737
  | 5, 2 => 0xa4c44fbaa4aeb94ba469c17ea44bdafba40bf7f69e4c005c9d1455139c2ee56f977cf56f973d47b195ab2521950a93e3932cc53391e3fcfc91c2fefb919f4f72915186e2913ff1ef905e502f8f930c978ef611028ed7254d8eac6f068e6fdf398e3cf3728e0a44a58dd2507a8d911b8b8ccf9dc88c017a328af75c718a3778e18918b6f988e6082c88309e8387e6173a87dc6d6e87b2778c875252c386396ede8566bbfc83f8351f836470a88317dc3580543d557e65057a7d06ae6f7cd3ffa27c54ab547bc737b97b264bbb7afd8d1d7a962995798824f9779320107761b22d771abbd676dda49176b7dacf750842b171d88cc370d85af970d7ae247085f455
  | 5, 3 => 0xd5d3a136d548d6b2d4b5123bd47d1e10d4548642d3fa561dd3d0478dd1c6783fd1a22a07d1705546d098f615d075adfbcf90d5c2ced49a48ce40d5d1cc67248fcc1f9897c91c9958c8e5046ec6818797c58a53d8c37ecd38c34a6b25c2b6a6aec1f1a9cac151818ac0ca2bdabd926a35bd91136bbc9e144cba650b4eb9bb732fb933e4c5b808aec1b7d5fff4b6fbb40fb5a82bdcb58eebfdb5621899b30d5ea1b2a38923b279f307b0f27356b0d74992af636c3caf122630ae83b96dae7e61b9ade7100bad652a72ad302bf7ad17c040acb9528bab6ad1f6aab162c1aa350fdda95a2540a8914eb2a7f383c7a740522ca7401610a704a46ea58d2648a561a5de
  | 5, 4 => 0xff4e9fe2fcb1d155fb57f0e1fb093fc3fa7df377f97546a2f93a4b62f8fead79f86ae902f83fe737f80c9120f79d40ecf60e39d2f5a0deccf4ed53b2f3c23d8df346ac89f3284484f31c6849f27dd5fbefc91739ef6d8c30ef3552c2ed406238ed1280bdec66a8d6eb748b4deb7042d9eb6853cae86fe34ee6b1fab9e5a2ce0de50efc29e3f14a37e336279fe2f48f75e28ba990e2745f56e1f1f01adfd52e83dfa4cefedebc43e7de27c305ddac39aadd8421d8dc082f8bdbf6e5b6dbdc3bbadb98c91bdb8bd6bbdb4d990bda3461c4da2282e6da149a15d9f370ecd9671bb6d92bd3d5d7809a13d678a7ccd64ba1b2
  | 6, 0 => 0xb2f3c590a86ad900a5babc50a4f56fb09f0276d09dd6d7c09aa98b509a7e2cd097199c6094bd16208a714d30870ea180843140f083f6f580822e6db07bd502f07939771076383fb072b697a071305470638b9620635a3f9062a40c70604c1e905e90f6305846a1905680f5f056271170555683a055422e2051d648404e5652304e26dec04caf409049f1dec04865c3c046b69f404617658040bb95c03f9122b03ddfe9703bf920d03a6c292034d3a44034c3bf702e69d1e02ca9bfe01ea019001e342d901b7e04c01b6f85a01b6bcb5019726980188a9370184498d0158cd35014ef8ac01399ad30116516e00e4444d00de675c00aab1ed005a40b3003beac4
  | 6, 1 => 0x12bbd28b12b9010f12ae907912acad2e121acc021213917a11fb3f6c11f3ac0111e3fa9e11bc82c9119c98311188c6f61165f47f1147d41a10f5027f108f6b55108e86dd108db58810525ed7103a466110266b6f0fe0070e0fcc43410f7a93880f7a172e0f67088f0f55348d0f46a7b50f299ab60f14b91e0efd143c0ee3b4580edf48620ed48efb0ed212710ed0512a0ebb30a80ea911fa0e95d63f0e9033ba0e64600a0e2146200e0e22970e0668830da39ff50d99ede70d2a11440d0155ae0cf68f890ccf6f880cce18be0cc9a6dc0cc6f21b0cac54ec0c87c0740c7d20170c678a730c046c520bdb199f0bd0c6060b99274b0b9431190b72d2ac0b35ab44
  | 6, 2 => 0x1d29af0e1cfa6f981cd98c751cd2033d1c47f3c11c472d971bee92fa1bc8578a1b8cfd751b30be7f1b170ef41af6ae9a1add2a551ab8e8c31a62dfe9191e4d7b18e3578118b71c4c1864919718599eab182209c11818eaa7181674c717cf0d4a17ace86d1743b8d7173f9e60173218d917083717170095b516f35f3e16e8856016c131ab169e5462167244d01654c0e9163361301629bf1e15ec3cf415e0cb1c15e09072157a56901544b0291515303f1506f49714fd66d814e5287a14dae8f214c7592b14c2368e149a682c1492d873147670b21412ed801400e60813f811b913e23a6c13df6d2113cd4e7313c6238713810b82137f290913325f1012f10136
  | 6, 3 => 0x24bfe20824bfbde42451f5f2240631d923f9aaf923f7a03023f2178e23ba236323ac62b123463fa7232fca612315f751230e3c5522dff10322d3772e226164142238e004220e161921f866a121f7bf1221bc92a721bc6ac8218486422118e80f20df2f5a20c76e9020b31a9d209774272091c528208a8efc2085ec57207d13982019f95b20061bfa200548ed1fe5efbd1fbbaa661fb2b34e1f9923451f8b04051f6e21741f4e54b31f48f8591f347fb91ecddb151ecb0c701e7b8ba41e7770981e6f09891e511a711e4c53511e3282e01e2b67a91e21b26d1e143d0f1df863071dee53501d7f1af71d7ddb241d6d3e3e1d590d2c1d3900271d3877c91d3757b0
  | 6, 4 => 0x2ee1d4512e9e3e482dda5e722dc0fb5b2db3b9962d7973fa2d747f982d64c8582d4f9f332d498a222d46a9492cfd9c002cf97cf32ce926752cc342782cc1272b2ca93c002c5d0df12c2744672c176a912bee90922bedc5d12ba9cc6c2ba9a29f2ad5ce6e2ac8dc0e2aba11f82ab3b9702a8a9e5e2a5031602a410c0329cea7ef29bf5fc429aed9ef299a4bbd29880ad6295255dc29519f68294fb2492930763f292cc1cc2912689228dc32ef28cfbd0727e84d5627d65a7527566be42737ad49273165da26fa6dff26e6075e267af52c2645c12526426132263d399a260aa6232603096f260205f725d7571625cf1d4525c4933025ac554b258a2f8d24f23a50
  | 6, 5 => 0x38d83e7538b23307387e96e63879e99c38689ec2385021d537eaa57a37cd833837ace8a1379dccb6379a7acf3789387737471223372c85ef370a4b1a36f3bbca36e2b38836ae5e3936ab2038366ed381365f91123630ab9635ef000c35e6951d35dd39db35dbc65a35d5824c35bb008d3577cc5e3564692034dfd36034cec1af34c9ef2b34bd92e334a74be0345c6a2f3444d3193425dfa833d936f53382f1cf33641e9c3345727e333c23d83327cafe32f68c2932d17cb132aac44d32732cf232297d883204226431b164a931a563bc317dda41312c749b30f1f86a30aa02893082ae97305b385330472c3730402ca72fecbedd2f6ba9cb2f2409c92ee51320
  | 6, 6 => 0x417ae7e7414f9dd3414338c4412eaa924104452f40e983d840d5580740b810cd405380cd405276423feea2b03fda6fd23fd129013fa469c13f7a954a3f6f23093f25fd303f1dbdaf3f1679343f019ea43ef7405e3edb22833ea1677e3e7258153e5182d33e4b68773e45f8c93e37c2733de5e9e63de0be6f3dc6802e3d9877a03d5352743d34e6883d17628e3cc117773cac4a073c88d8b03c852d8e3c7d678b3c383c7e3c2b615a3c1740f43c153f903be654c73bace65f3b930ffa3b8676633b7389753ada9e7c3a4e38d63a4ce2a03a2f06393a29295e39fcd40939f9813639dd622b39a69867398c1de739690f92395bcf113950c99d39452d3438e0e409
  | 6, 7 => 0x4b15c6144acff1434a7df2184a5d34a94a4645164a42abde49e6e6de49bf59e049a55cdb49a4ba1c49904491498f6aff494fc696493b0ef748b9ec8148b24bf548b0a8d548946d194886573f487750b54867ff9c482f172347f9153947af81c047a7ee5547930dce4786444f477cec8a4778ffe14749967347300cf9470731194702515c46fc166e46da463f46894df54676332646175dfc45f71b6645cd5e5e4502909f44c2aa65446c903844177aaf440a98c243b2be1043a4ce57439a831a436dc28a43611f16435bfeec433e0174433d5f6742eabca742e97f4e42dbc05c42ad46bd4283b1dc426a2d434261cb4642464ff04231626b4205e9b541badab9
  | 6, 8 => 0x55f0f39b55db3c8355cff02955b27b9755975e2d558a8b2f558a15f8557f5c91557ca07554cd815954c40cbf5444bb7d541d378554110ef45400955453a295a45392e9cf536b140b534657845337044d53218092532074235306af2e52fd643d52dc833052d9e090526d72c15253893a523c859b5211391c5141d69c5136441650ccfdc450c31e4750c14ee0507b23b2502a847d4fa59a924fa507b44f51e2694ed09ba44e8ba5354e838fd64e7957324e4f9ba04e4c7e254e27ce1d4e1fbf9e4e1e41914e1b53a84ddd43d74ddbb81f4dc83d8e4d7af3f24cfc392b4cd9de1d4c8c61b24c5f700b4c34c6854bd5c4b54bcb27e54bc43ce54bb2b6074b97d5bd
  | 6, 9 => 0x5eda08bc5eaa2cba5e9075435e67b0f35e327e2e5de9ed735dd8d2825db2aad05dab634b5d86a6475d72c1c85d6a97fd5d22154e5d1ee6595cf85b635cd60ca95cc3b2e25cbad9665cb19d475ca81e755c98b1175c5334925c2fbb295c2714ef5c26ebfc5c1c26f65be057965bd732825b5b0ef55b213e485af05dc15ace4d535a8d08025a3b2faa5a2f605b5a2cc3f45a246df459ee1b0259e42893594637ec591896ac590fe8bb58c9c0a758be5f105887dab0587edd365858c4ba5846b6e6581b4d5857faa9e057d52a3f5797b04b57825c0f5777c5b35752800d5738c896571004465708c1085702d8765700fc2c56e42ae656609b145656c10d562ef99a
  | 6, 10 => 0x69b531a069904ec96932657b68c30b8a68adbf91686f55bb6867589a6855adb567fa981867eea25d67ea1ea167e355ec67d39423676894d7673c4275670452c566b39dfa666677fc66503a256640782b6620040a65fa794c65bc2cf265b98f7e654ee76564f0dab064ca6e7564ba1bf664a8e53064a033556456b926641ec4fb6406952b63e8e7d063aae13f6379ff8a6335cebb62d8cb5d62af57aa6259b5246201786961fd2ff561f07440619bc0ad60e3b7f760dafe6760c813ff608c85a56059dc2c6025372e5ff8a3685fcd17bb5f85e0a35f6b4d295f608f655f57ea625f5604a15f4f659c5f3c4d2a5f1388da5f114b5f5f08e9625efcd06a5ee258b2
  | 6, 11 => 0x737f084673514ca97340b947733ff5da733ebe7172ef6dca72e87a6872d4aa7572c9fbd872ba933f72941df3726d3b177261413c723347577231a94b71bacc9871b0c53d716e258c712177a0710ae09370ec093570e6492570b82d1070787e867072dab87058a86a703bd372701c398570123227700233be6fec3b9a6fca92256fb11a796effd26d6ee393556ee2ba186eb6a9866e71bbce6e2557896e1bb9616db187f76d84a07e6d686cfc6d526bf96d4352b96d11c6576d027e9a6cd9ad486ca694126c570cf16c2dcbe86be4edea6ba166426b8b6e1e6b800cbc6b3dcf196b3c71466af5b13a6ab3f5d96aaefc7d6aa5cf6a6a8280f06a5730476a197311
  | 6, 12 => 0x7cc5d64a7ca8b2f47c810c2f7c2cfebf7c114a797c07624b7bfcbc477bea7d587bd1104c7ba6f9ad7ba3ee867b86d1db7b8126d87b0a6b717b00666c7abef8c57aba94c57ab6d2f37a98c0657a6c593b79e3759f79d984ab79cc5d2779b8ede979b4647779a66e5379898038793ee0b078fa52ae78d940a378b94480787570fd7864f5c0785c72d47854bdbf784425bd783292dc78182eab7802e90a77fa924477c6e5bb77c5ef7c77591c3976cb8c10765bb0d675bfb4c875547ea275445a527540895774fef6d274edc82b74eb51bb749aff6674912ee0745a2f9c744719df74297a2b741723db73f4a55773f229c373eb6ac073d77abd73c4a7cd73bf5a69
  | 6, 13 => 0x86749dc6865f6d1f865c4fbc862eae4f85b7a7b2857f9743856a29a68554957884fccbd184dd6f9784a2adb3846f07678459466c8430736e8417459a840b237d84040323840040db83c0a02d83baae33835468f48310b59f828431898263d31282435b528242046d820a2d7681f06d1281aacd8b818b6c6f817ace0a8149907581326c23811d801e811c7ca680fdd74280ef87de80c1283c808bdca88071b9b6805b5aca8051ff5b804e0b27803617708003b4907fac3dbf7fa291497f8a3f897f830c0b7f5b88137f2cd48f7f2512087f20a8887ea896857e8c72427e1a49f37de55f207ddeda027dda44bb7dbd6a677d8ed8217d78fa387d4bdf427d249d9d
  | 6, 14 => 0x8f88c0ec8f6b72138f36c5688f35e3838f346e288f1ba4238f089a6f8ef73dba8ec9ab678e93cb418e92c9a58e6fcc3c8e569a878e23cd778e0d070e8df410d58dec974a8db1feaf8db074208d8aaf428d5fad778d4a06098d377eff8d37595a8d2ec4ce8ce8b30b8cd743f08cac42258c78e2518bd248e88baf79c38ba214ec8b611ab98b125ae08afcac6f8ae107708a7a9a9d8a0d39ba89fb1b0c89f5a01189ea70d589a2d0d3890406c688f3d6cd88c4acd088b18bde88aa6e8f888f613c885edf5e8848989b88272ad88818d4e9880c8fed87e3895587b307778762ce6d875227168732f4b8872e69ef8722cf1887181f8f86ed85ca86b50b2786879c8a
  | 6, 15 => 0x9a7c2e009a3f82ec9a3e833b99a0d086998af452997dc3269952c15b9948dc3a98dad3819882dad49880017c98513b4b97d39bb697a78488978bf734977cf56f9733f931971d041e96a82b469696a468963801099633917e961f1f50961d9be1960fa24b95e7bf2295d7418895805ebf954d8a9d952462af94f0f33694eb43d994d4d55b94ce87db94abc92694a1b2b6947a9cab9404219193904fb29302cef292e375e49272be069224c1c99214301f920a653191f8c7a591db2e509188c9ee914d4cbe91421d82912854cf91000db690fa7d8090eff8fb90b42a94909bc373909947df908b2731907f395c90071ee28fe687188fe5dc8d8fe3a2af8fa8c12a
  | 6, 16 => 0xa46b4488a440a0faa4350491a4261954a4129baca3f07180a3dd424ea39c7e66a39ac362a39a1810a382764ba369c0f9a338e2d2a3296678a323bf6aa31bbbe2a2f5ec03a2d390f5a2460a0fa195773aa17cce74a0f5a947a0d7918aa0c9a41ba045d3e7a04390449fadfae79fa728b29f4f59149f32f5e59ee922899ee6bc229ec898fc9ea1c5659e58dd7c9e31851a9df9c17e9df0ae919dccd3d09d96a5fa9d951fcf9d8266819d6fee259d56a06c9d29a0069d13f6189cf72c619ce8f44d9cdd57e49cdc645a9cd859ef9c489fe39c3b921d9c2c82089c12144c9bcf863a9bcc30249b97c1d09b5a8a139b57cdf79b54ff029b40499b9acaf6509a816cdd
  | 6, 17 => 0xad24364cace4bcf1acdf8047ac9bdef3ac926d80ac9052dfac768e9eac41a57eac269518ac251fbdac2015b7ac1f1e5dac134322abcab6b7ab4f2838ab42051eab4015eaab39e7c1aafdb8a3aad71589aac837a9aab769bfaa93b566aa7b60d7aa4d98b0aa47e740aa4237ecaa2b3da2aa0574d6a981d411a96993e6a95f378da9590c3fa946ffa9a9181eeba8fbd5eba8de6e08a8cd28afa87aa6aea82150c8a816afdaa7bb43cea7b6b997a79a5a4ba797712da791b8fba74f3d34a74da7cda732349da7284d17a71f6132a66e3288a633976aa62b2298a5fbdabfa5ee2cd2a5e48862a54c7dd6a4e416e4a4e0dc78a4cfdf58a499164fa4730a0aa46ba2c5
  | 6, 18 => 0xb5ed3c51b5dcec5bb5d5ad61b5d21663b59c98b5b5969f09b58e2053b57e8d09b5733ed9b55f449bb5330ab6b5271f98b5005be9b4de2b96b4bde79ab45fa07fb42c3106b3b5da7bb385203fb34b2de9b3439a7eb32c56e8b2cbbc3db297c297b28cc6cfb253dfe3b248a06cb22337b7b21fe456b2108cd5b1ec5cfdb1c01b6cb1be546fb1a26e11b17dab5ab17bf377b15d2183b15ac357b14b02d5b1497049b0dd6cf5b092519eb09234deb0769eacafd7e638afae5cd6af99ab21af988064af96dc2baf636c3caf1153c7af09ed92aecbdfe5aea1620aae72b6e1ae1f5e05ae10c4eeadcf72ebadcd0e94adb1fab6ada41fd1ad73aa6ead6c12e1ad619da2
  | 6, 19 => 0xc0577498c0299467bfc2f9a8bf8eb4d8bf3e41cdbed5c3eebed58030bed51719bebd2cbbbeb206c7bea8962ebe8fd7edbe03d6ccbe03a0b9bdf559b3bdd5bfc6bdaabdfbbd86a8a7bd1033debc5adf8fbc4652cdbc35d843bc1e6fa4bc17a22abbda1401bbb34c4bbb9ae24abb83ddb3bb7baa34bb75e9cebb24d7a6bb1f87d4bb0128d4bafe2cfabae0f06fbac44273ba170c41ba04a7adb98dca4eb987c539b97f780bb9604063b94cf4ddb936b6c1b8d3a024b8c390f2b8a11cf6b80cd6cdb7c9b9bab7b18327b7a8ead6b78ee549b77e1741b77d6a6cb7271f09b7234c1cb71f580fb6e6a108b6e0657ab6db23feb6799811b676a5d1b642ab69b5fb4b5b
  | 6, 20 => 0xca3a9270ca2c216cc9f20b90c9d32ee8c9cb5468c9bddb17c98bdb0dc9398b9cc9015a71c8c52a4cc8baa8bdc8ac3f86c87dbdc0c871cbcac8416a76c816aa7dc7d0834ac7c87273c727eecbc71340c5c6d02563c6ac92f2c6934f90c6776925c62d2cddc60655a9c602210dc5fed3c6c5fd5e6bc5f4e022c5f3e994c5bcbcddc52b8c4ac4df2114c4c0c4b5c4ab800ec4a9b5c5c483c407c3ee10c7c3cf6b33c3955aa3c2eb7fcac2d474bfc2a4d4e0c2a07a2ac29ccb59c2954aeec264a448c24daaecc21cc1efc21aeb36c1f5cfddc1ce8be2c17f1c08c15c545ac14b8e68c126196ec1159216c0d80fabc0c9de89c09a2647c0920075c0632eebc05da565
  | 6, 21 => 0xd38d2c31d2f9945cd2e21d82d2a973e1d2a175fbd296f5d8d25a08e9d254e188d23dbd25d1f59e14d1cedd2bd1ac8316d1a77a05d1934c55d18ec551d12d0995d0da0d13d0cb1596d09ccd96d057efc7cfd802e1cfc60fffcf9142a8cf7ef188cf74a64bcf4bcb17cf395201cf09a9d9ceb7aaf1cea4f6face931fa6ce8f34fcce8bd382ce68efb8ce043f9fcde62272cde47287cdc49be6cda360bacd917726cd830333cd57318ecd568073cd550b18cd150e54ccd4aa62cccb3becccba9725cc75070bcc3bf535cc377d3ecc16fa15cc0c98ffcbf09015cbcb90afcb88e17ecaf11debcaec5f4acad7f953cac73e84ca9df167ca63510eca535851ca4b3ded
  | 6, 22 => 0xdd4edd63dd2ca790dd0f55cddd04c381dcf91cccdca3b192dc9b7211dc91e444dc83212ddc48aa36dbeacfcddbde6be1dbabf604db7e6b0edb5e72d1db32e41edb1636c6dae60b48dac6715bdaaabed5da3461c4da29fe69da10f872d9e209c1d9747e34d948d1e8d92689d8d9155f8cd8ddfc74d8c58dc0d8b632b0d87b6051d7c99493d7a54b16d7809a13d757587dd755ec5bd72bc128d71dbcacd71972c1d71732f6d6c69354d6a377c4d68f5816d687c322d6747561d634f9aed61de5b2d6156617d5f5ba4dd5e3802fd5d3ba0cd5c10a0fd5bed031d593ce66d58831fdd545b498d4c0cb5ed4bcee65d49d25a4d42de652d3f9e721d3e83490d3bd32c5
  | 6, 23 => 0xe5302c24e52a8696e51701ade5161fbde510c230e4ea0bece4e82a74e4c4500be4bdc899e4a7da90e4a1b680e484543de477a166e4479936e3fc0285e3cbdc13e3a0f7d4e3963e6de38cecb1e37311c2e371d37ce3421635e3311f07e318cc3be2a22ed1e269ca86e25be8c8e229e74ce1ea449ae1a75da6e18f7683e168a51fe1678dbde134430ce132e2bce12b8cdfe0dc54c5e0d9b34ee0a07e95e08bcb3fe05070bbe04be83ae01c2afae0064a1ddffc2994dfd4466bdf929de6df3a5559df1ab78adee335bededdbc76decd5235deb403c1de6edfa3de3cd787de142aa0dddec6c7ddb87facdda23ffddd967fe2dd893ef7dd82b20add70ba2bdd70743b
  | 6, 24 => 0xf22af455f1ecd2b4f1e42e04f1d9e1c2f1b338d7f168aad2f108dd09f0f2ff20f0d8e625f05a3792f0438793efb05026ef893b9eef20fe95eea7515aeea6ff2eee684263ee5f85e2ee4b806dedfb2747edb020ebeda838dfed8905afed4e0f17ed1deec3ed19a5a6ed0439c9ed0229e1ecde9e8aecb73138ec8e4b48ec5b8f4febdefaa8ebc24527eb9bf5f3eb7aaceeeb473d75eb1ab12feaeb6526ead0e6eaea05bfe9e96cdafae941f147e9141054e8f6e964e8c5c85be8800c6be7ec5340e7ea849ce7cd09dde7a96a02e76e5ca0e769929de7649b40e707d935e6a37a9ae67a4d04e6527f1ce603a49ee5fb7e1fe5be4b0de5a8788de5a1c5eae542e374
  | 6, 25 => 0xfa8549eefa1b8718fa11a52af9f5fb7ff9da9718f9a8b337f9a4c951f982a102f97fb0b7f94acfaef942902df9267122f92665b1f8fb8b5ff8de1e95f8972a93f86e1223f8509d5cf8313022f80590edf7da3d25f7cfebc7f7cd934cf76bcf64f7685789f75720f9f750f39df74e24ebf730891af7092a55f6de7590f6d80aedf6d11c85f68ce74bf6821643f67d1b63f641a9c1f636fa38f6078fc6f6058f12f5b7e278f5b1493ef57a6526f56a71faf559881ff5453e0df536ed15f51ee33bf51c133cf51564adf4b242f8f45f524af43feb2ff3ebbe9ef3cb8dd3f3b44ff6f3a6c6d1f33524f1f332ae99f2d57ebff2c2cd28f29eea22f26f60eef23f617b
  | 6, 26 => 0xfff239c3ffd3bccdff33cbb9feaecda6fea9addffea83884fe9162b6fe3a7eccfe1062b2fe0eabd9fdee713efdbb670cfd8ea6e5fd80d16afd76da79fd0f8f25fcfe799efcfb9ad1fcf8d5d0fcc34916fca61bcefc6d314afc67e560fc54c593fc3c3965fc314e4cfbf58d97fbecacadfbc9e19cfba4b556fb964055fb961191fb7f4ed8fb747051facc57abfaad2b10
  | 7, 0 => 0x5583487054e73270544cdf605406a46053850ae0533590b052487fe0512b2b404fa6d9d04ec2fca04e6013d04bfe6560494925f04715e16046f3483043d613c040a2ce20406a80e0402805803faeced03e863b503afd08103ad58cf03a822f403867875034f15060335143e031a954903145e7d02f9ec8602f5fddb02e576fb02c57eb202c2c05c02bb630f02aba4e80295a90b02828f6e027dd2a40265ec620263fddc025b30ce02590893024211510229742c0229321f020a349501e806dd01be086c01608235015f4010015ce9a9014904fe0104b42a00fd20bf00bcc889009c4647009a26d6008808280059d3fb005148d800252651001c45a10001bf79
  | 7, 1 => 0xa148f340a01adfb0a0147c609ff5a9a09e350fe09d6962609c8d28f09baeccb09b53bf209b0b54009980d6609925640093426e0092d9a5f090b4afe090b2c3008e7c17a08cacfa108c78f8508c6990308c4ca8c089d45b6089aa0f8088ec9d5087d456408788030086af81e08456411083591010825ce0e081475360810a57708028ac807ece02907e435f007de268907dd5f770779d67f0756b2e10749dc20073325e007040e3606ee887a06e0c14b06a471e506a317310688c19b06858b010682030e0680e71e0672c3e80631fbd40620bd3c05ecc2ee05eb878605e0f05005d9b31a05d7f35005d62b2705b329cf05a9a69e057fb0bc057823330573298d
  | 7, 2 => 0xf27162b0f10c86d0eed89e40ed48efb0ed1d2df0ec4bc360eb3ce750e888f2a0e7ac7480e6bfd880e5f28150dfa82c30df69f850def0c1a0dea41370de59b810de050250dccdd400d9034df0d7fcf030d7874cc0d4c96070d4b6ee40d48f5a40d4334330d4180e80d152e4a0d0b05da0d0ad67c0cfdf2310cf7c80e0cbb9b490ca5de4b0c9328990c76b2fc0c7515ce0c5be1980c521a4a0c49c6420c24d1e40c1de1fe0c1b94cd0bb4968f0bb355150bb25d320bab8a350b9e8c080b9b75450b97e4e20b7770420b5b74f70b4595710b1c948a0b077d2e0a9709060a6420920a61674a0a5db90d0a5c8d270a3643350a2c4ac90a2c0fb60a22302e0a17f457
  | 7, 3 => 0x1530eee71525de6914c71e6b14a9875614a31b91149a4ea1140640e71405c61e13c8287413c54b9e13ac2e7a138d3d94136abd3a13643d0d1357233a13436006132b161a131b184412e4a74a12b75a7112914b6f126264f2125dd5f61255565b12492a311231c29f1229b7271221b45911cb073411b565ba11a1a99b118defe21159d12b11595aa81157f0891149f2221100bba210d0e51c10bc215b10ad2744109959ad108dfb00108893bb107f4f4a106e7cb210525ed71045aef0103915951037ef7310293962101cf3101008be920ff5943c0fcf05c80fc2a4cb0fb89c5c0fa701a80fa403fd0f9f8c4e0f9d10be0f9c95f80f8f22d10f8d3dae0f7d0cdf
  | 7, 4 => 0x19f3679d19ed676819e9b36919e2304119d6e25419d6702619d3606619763e0f19729319196c97d4196926bf1968ee0f195e4838190748be18fae06a18f4e10a18f4153718b4e50418b26e2218917f9418889a7a185e1bcc185ae1601844b0bd182077a4181c66fd181b6ec81804d3f117f7ae1017ebe64817e5a7ad17e17fa417cbc60d17bee38a17be5b5217bc20f017b09b2617a485a0178f9dc817749fbd1772d462176707ad171ccc751710490916f738fb16e93f861682538b1674e95d1669e48c165734761656f99b1638d5761605706515e3d4b915d61f6415b76b3315b46e78157bcb31156f272215613a2615554fd015522f7015441b091537fcd2
  | 7, 5 => 0x1fc1b3651fbbaa661fb302061fa3ca1c1f90ec081f2b4afe1f2372ba1f1d1a3c1f1742f61f042e841e9fd7d01e8ab49f1e85d81f1e82e74f1e73757f1e56cbc31e511a711df565bf1dda00381dc7c5df1dabda541d84f2641d4144f21d3526381d1f37111d1a31a91d1011b41cfe81b51cc8338b1cc084861cbc6c011cb8e6d31caf8fab1ca711891ca6a0f71ca1fc5c1c9436e11c9385c61c92106b1c54452b1c472d971c35b3981c1695531c166f5f1c11afb51c0377111bf4b44a1bb7adc21b9b06e31b96e8611b8f4bc21b77905d1b67bfdb1b5aa7ce1b30be7f1b2d95681af7262a1ae2adb71aaecfe71a76b50e1a74c2051a3f93451a181d6d1a0397ba
  | 7, 6 => 0x259aed97259918d025836aef25613c15253a20542510bf5f2505a2cd24c4815c24bff09524b5c5fe248544a524719a2f2452377b244f7a0a242a74e0241a19e7241418ae240a406323e95a4623dff6a623bebf2123b85cbf23b0b5072371f15e236e42002363757d232fdfb722fca48b22efd3cc22e36ade22cf3d0a22b0f35f221e599d22072a1f21f5914321f0ebfc21da66e821d3fb2b21701c6821677a512163001621451415212e8f012126b5152118d8ca20fb4f1320fa502420edd6ff20e47f5820e1a6c420c4448120b14afe20a37ff720a238c7208cb3242059852f2051b98a202d9691202b40b22011cf641ff093861fe54a321fcf4aa11fcef5c6
  | 7, 7 => 0x2a6a8d172a660cc12a5f79ad2a3b178b29ecb9ad297400f829676491295f7d652959a0af294cfc67293af780292cb8d4290de780290c466228eae0ff28e07b2128cc0ea028b7dffc28acf73c289b7f93289037b828827cdd287085772867abfb2858c61b28561965285080302846f408284583ac2842a3e82841347c2837ec82282ec36b28288f9f281da14c2802931327f3380327e45fd127dd881c27d27a5a27b55b2627a635ee2794709c27872db9273c4f3c2730f4cd2726a27326e898b526d54f2426c8b5c626bd9f6626bbad50269d04852692df36267f36832651f7802622528f26144d3625f197ff25eb7b9e25de550125c4c87525b8e72925ae7870
  | 7, 8 => 0x2fc216982fabd9a52fa9ba822f98e1292f8670182f729edd2f487d702f434f702f14e7322f114bbe2efde29b2efcf30c2ef501342ef0ffff2ededa662ec4d8d32e998cbc2e8a83252e7b2dbc2e7ade792e557c142e43c3c12e241e482e19d2062e170da32e0d38922e0a57882dd5e4112dca65fb2da9a42d2d9502332d93f6742d7eac952d7be8992d48cd4d2d2193672cf97cf32cd6ef4e2cc6f9c52cbfb75d2cb128462ca651be2ca5acfa2c7c6fca2c724fad2c6407552bf0406a2be0b6e52bc026802b86dbb52b7940bf2b6d142c2b3c2bd82b1b2a112aff1c0f2afe093c2aef28452ae6ef722ad101ba2aca669f2ac5b9242ac377a92abf74ef2a71985b
  | 7, 9 => 0x352d90be34f920f034f20efe34decb3d34d6594234d04f5c34cfa5e034c730bd34b3dda7348ee9a3346f1f5434678be93457b9423454e35b344dc78334142b2f340c055d33c1599033bbb402338de447337098c03359814033536a9733513a60333fecef32d4864e32d087a432c4c0d932c4a66332c2068732ac8e81328aacd0327f1b88325d097f324f85183247800a322c0baf3228ae6731f3ad7631c9450831b7265a3188d9d4316e3c87314fc4ae3107d3ae30f8b6b130e462f930cc7bd630c5a982309c69a130986860308f3f3f307c57413071a999306461c73062345c305bb5123044b91030388b12303247ff301c9a443004a3e92ff0c8502fd90f92
  | 7, 10 => 0x3b5b540a3b27d3a13b1fa0fa3b050e923aaf31163a9deb413a9cdd1a3a7a495e3a5372933a46f6ad3a4153e53a2e618239f21f0339e2597d39e0e8f139bb217a39b2b87239a731c5398c5e68398a7b2b397c9292397b55ce3967a2a2395f96ae393b8b15393a51e638e0868138db74c438a9e04d388ed17438867fdd3864c6d4384956683809d1e037fdc8ef37b752b637b2cada378e0f84376907f1372ce08637295893371be021371a9bf53715fedf36f914db36f1a5a336f03f6536d83bd636d40a5d36817d763666efa436607174362303d4361a875c36156f8735db239335d968a5358f846f3582312935620435354cd085353ffe89353dab28352ef438
  | 7, 11 => 0x4090bf744062333840300473401e87ad401ab5ae3fe1dd833fe11e263fc6f07c3fbcee743fb182263faa646c3f9fabee3f9cafd83f96f1e83f4ed1d33f33eb023f25e83c3ee60e733e94301c3e7f90f43e7f362e3e6bc00f3e66eb7f3e5e03e83e51fe3b3e209aba3e19f81b3e118bac3e098a5f3df6acf93de456ad3dccbcab3da547b63d92073c3d82fb2c3d6b71c53d4da06d3d4d12c53d43831d3d32d0403d2434913d1e57a03d1bf2473ceaa2313cbd1f853cb7623b3ca51e343c9a30f73c97ab363c7eb0e93c7bdb083c6977bf3c5d3ae03c5aaa9a3c56aaf93c3f2f343c339e8b3c0b8a543c05e1c63be696503bcdabd33ba453603b9dcfd13b90af65
  | 7, 12 => 0x469151e1468b2a3e46831588461b7ae3461510404606945f45f648fd45d73da145d2253d45bd00e645b5059c45a49808459eb65d4591ff1b458bc1a64569385945630b794561370c4559b20f453f38bf4516096f4514c0b444e9c20444e505a344e281d044c654b844b026eb447f5f9c4473f268446609b644462f21442d00d1441fad5c4405a4ab43f8662a43d387b543bdd24743b8558143b2a43843a4ce57436cd639435ab78b434d0023433fa33f431026914308932642f9159c42f8136942e8b0b942bd3b9a42ac881442a9b9ef426f3ed6425cbb3f4222f01b4208836b41eec1fc41a8351a4195587e40f03e2a40e6327b40e17c7f40a1669c409e8456
  | 7, 13 => 0x4c4435d34c36b62c4c35789e4c1ff7524bfbeabe4bf9df2a4bf87aaf4bf51ad84bef9b8c4b634be14b5a26174b5012d74b491e144b43997b4b3362094b3060ba4b0889f54afc9a304aee95694acd49174ac0c02e4abb17904ab175a44a974fec4a6005a64a50c2494a4cd7ba4a4cbebc4a14e8474a095cfe4a058ddf4a04c69849fc338849f1948249f0f5dd49ee7a49498f6aff498aeb904976abbf4975db0d49588c6b494f1930493b0ef74938d5194909972048e1cea448bcb60a48b5303e488db401488b4d574887d501486b9cc5486376754860daab47b5773047a7eb3a478a6e5d47623978473a6d9247398a304707311946d9577146a5aa934697f60b
  | 7, 14 => 0x5270ec6c526f455b5250435052464216520fb78f5209225152084b2c51e0511051a46b69515c7345512fe88d51128d9c50fcb6f250fc017750f4e59f50d5816650c1a5e050a7d0d150a6c5dd5076a0265040d64c503e59fb503e3f225037a9b250039fe04ffb3acc4fe7b7404fbcef414f961a4d4f64d4b54f033a754ed591294ec830d64ebdb7684ea882354e8225634e5aaf8b4e503f8a4e4076434e31041e4e2ff7f04e2e2ce84e10be834e0c143f4defa2b84def43ed4debd2f94dc26e9b4dc1872e4d7df7ce4d7c1ea04d5504014d4c66a74d10dd8a4d0e53624d0993b14cf6630a4cd683a94cc3be474cc2d6d04ca150a44ca0b7c64c73a7f84c58015c
  | 7, 15 => 0x5837cd81582e833e58224c15580cf40057e6abf05752e779574a3c075745e0fb57238dd857213a14571af9ba5718f8f75701a5dc56ebd86456cabbf056ae68fc56ac129e56a3343e56686ecd5638135156337c8455fc863155fc2fa755f8209255f262bd55e2aca655d9162255cf56fe5593c9de558e81ee5587a49d55686b305567461a555785125539a68b5521628e550243ad54c65b6454c16f6c54acffc254983620548fcd2254617bf9545710d5545424d3542a337e54226a76541a837d540efd8e53c56eb953c3f8a4537f76e653518bd752fc976052f3abb452f219fd52ceeebc52bc8da352b2351452a96c2e52996d67529841815294bc725271f78f
  | 7, 16 => 0x5da5e68a5d93c7dc5d7f3b025d4fcd3f5d4b27ea5d45a2725d42352f5d2703ab5d1815015d1733645d05a0265d00d2a15cf961705ceb768b5c8e9f345c8e153c5c70ee4c5c46243c5c4617e25c3394dc5be1456b5bdb091e5bd9c77f5bcd8fcd5bb6bcf65b8e44f75b6d297d5b212d615b1a06355b18ede05b0dcb595abb7be85ab8a9c85aafba365aacf0c25a9cf1fb5a910ab55a858d065a757c235a715b805a6bdfcf5a2cc3f45a2096f05a1b567d5a0603555a0118db59f3bc1659f11a1459c9a43c595f358159555e3159544cc15937a381590f36fe58f9f4ac58f7d5b558ec85ee58ae9f1958aa310c58a48b7e58849cff5874c9ef583e54f3583bc621
  | 7, 17 => 0x624d05e26245d479622e06896216a7f362125aeb6210567561c38c7c619b6294617079bf615fe206615f64c06157d15561318a426127374e610788a560ec0e9560d99d8460acc2c760abf96e60a2f9d26098323b605c2bfe60480c0b603fd01260399b3d603207d2602bde88601d50b96013f4555ff7d54a5fdec53c5fdd15045f8d0a7e5f8be16a5f862feb5f687c825f6459b65f4dc09b5f3c4a0f5f3975ba5f32a3b25f13a1b05f0fe0325f0948945f084a655f04a3105ec1425d5eb798db5eb355125eafa1875ea1e8b45e88f3ec5e7b8a525e7afffb5e656a0e5e37af565e2b0c335e1f89135dfc82eb5df835fb5df298bb5de6174d5de391b65dd2db92
  | 7, 18 => 0x67a5da8667986503677670876772202d6767de4a674592bb6742a7d36724e6de6722c0136702c65b66c4c6f166c18c7966bc066366ae5133668c78806680be2a6660800b6618ef0a660991406608c41365fe36fe65f1537665ed81a465e0a09965da3c0165d9faca65c14f52659ce0e765996483657bd76d6575a41665706683656cb210655c4e5a655258d6651d95c5650a3aca64ba2fd864b7656c64a08c946457a1db6452eb0d644cf8db64499c766417ee45640f8bdd63c6203c639dc48f63965c28635d9b2a633cbe4b632405df631c7274630a53c662e9c1c962bc2e5c62b0a60762adb27b6285b169628562b1627d29de62709a8d626f64636262777d
  | 7, 19 => 0x6da87dd16d5eb7c06d5dcf176d5278a46d31e8ae6cfd717f6cfba4ef6cd163926cca26066cbc204a6cb455396c96dad26c745d036c5c3b356c55ce416c4f32056c3062ac6c2caf216c1691c86c0ecbaf6bde355f6bcf10026bc7b2ce6bb6c94b6bb33d436bab9a0f6b79b4256b6f4ef26b391fdf6b3586e96ade2e8c6ad125e16ab557686aa33a2e6a698cb76a520fd56a4947f26a33b3ed6a161b426a0dea846a06ec3369dafde769b46fdc699fe53c699d81266991695b69904ec9698f8f77698f25f46986998d69800097691cc0ba68e92c4468e6a22a68c3f13e688936ef686734ab685f35526853fd766821124f680afefb67f8c41b67e36ec267d0bec5
  | 7, 20 => 0x72c1e66372ba3b1172a6bec272a389a7727e079d726727797252fca4724e750b723fe3b9723fb1a17228d28e71faf0d171fae6db71ebea7c71e37b3771d3a02871cfa26f71b483b471afb552715adeae71541dde71356bf470e8ab9670e73c2470dd06eb70cd5ae470cbec1270787e86707653cd7030f8c6700eb7ac700473e36fceca7b6fc727d96fc2e2136fb2fb396fa45a446f67bb426f508a4a6f33e8a56f2bae836f22f5106f1b4ff26f18702e6f1719c36f0b2f436eec8df16edf7c9c6eb6d5ab6eae97dc6e9f61156e9f0d0f6e85fdac6e83e6036e550da16e4b952a6e36e1126e2912af6e09f0ed6df2db7d6df1abd96dead8a26de554006dbdca85
  | 7, 21 => 0x78ec302a78ebe05e78d0df7878b94480789e7b0c788cb79c7887bc037881ab04786dfc59785ddb127840584378250791781938427806e96477f2f36777e56edc77ce007a77c666a777a8faba777e32b67773171377540ede77496a09771a8ec077026e9376fe0e0e76e3013076b21c7076a836f77691306e76883f0f768197287674b29c7668b51d765f42f576372949761ed8a5761777c47606448975f001ec75e68e4475cc0e2b759fc1c7758efba475619d9a75496f467537c401752f466b7510f5ce75019883741770e47412504373b11193739d6ef273964a897371dd96736c3eab7366785c735b37157334a5837333c13d7322a3cc72d4aa7572c7a5f2
  | 7, 22 => 0x7dd33d867db6efa27db5a8e77daf3cfa7d9280387d8920d07d6e9ad67d541a817d2dc3587d249d9d7d1763c57d147a627cf70da37cf150857ce6a8517cb6e8067cb5e48e7ca79f477ca340437c72f4d57c695bd87c68a27b7c3b9ef67c34289a7c26f8bd7c1ebfe47bea7d587bd9c1ce7bc2aa697bb974407bb8ecaa7baf134d7bac4d1a7b9c82b77b75fa407b564d3e7b2874407b103aa87b08be407af607237ae157c27acca4a27ac56af77abe265c7a9eb29b7a9173177a8fa28f7a32e6c47a1e93ab7a19931079ef6f1079ded46579d867e479d5350479cc443a79b5a231798dec2e79893ff4797ec6d1795d8d63795752d2794397297920251f79201753
  | 7, 23 => 0x83a0705783996f828394a9d48392ebcb8381d86c836ffd3d835f36d7832f88fb83079e278302b3d682f711c782e87a7982e10d7782dab29782d3f19e82c9e5be82c0ac9d82b0af5c828ebe06828acd558277192482686d6e820fdb2781f9a18281d5b2be81c812c2819b4b088155baf98147aab0811da4dd80f8cbb080e3c6c680a29051806cc81280438d0b80411c178019ed818001c55c7feb50507fe707dc7fe1132b7fda735e7f4abd9a7f42d0247f2ae24b7ef423fe7eeda02d7eed37017ee133647eb5102b7eb20dc27eada61a7e9f37be7e9e811e7e9acbe47e7c2fb57e62c7897e37c5be7e2e4f667e151cff7e00b2787dfc59867de629e77ddb18c1
  | 7, 24 => 0x88d4431e88c8180d88be59ce88ada85088a614e5888fa751888b0dc68856635b8816bea1880cdd5b87fa3cfe87f2185f87db306f87d3bfad87c474bf8778745f87693cd587601ee087597209874a584a8747535b8741bfe087413bc7870c485c86f92df186dad20986c32c0786ac63f886945ef88687ba56867fb449864345b3863b1f63861a5c818617afb18602dca985f0e40385e8258b85d690e285d3dc6285c3ded68594d0ea857f37778574e552856db0e9855f328085437c808529ebd2851b0f9a8518cbad84f3169584cdc56e84c8f40284c6478384abc72e8494ba2f846f0767844f1631843a120c841e33b9841b710b841371a88406f47e83b377ea
  | 7, 25 => 0x8e6302838e5cb29f8e5910f58e50c49a8e4b49138e46ca478e4637628e3ea3f78e3d634f8e0f90388dec0ba58dde6cd18dbfb3148d9af2608d92cc108d8425078d7aed198d7869e68d76345a8d3bd3218d145d498ccc91ff8cbb13f68c8960e38c89107e8c2f1b5c8c160a658be58ad68bd6858c8bbf8e4a8bb2b8e58b92ef8f8b6d2c9d8b6a2f168b6866ad8b5446478b4628978b4447808b16173c8aec56818ac55a808ac431318ac3852f8aa94f158a823bff8a7d11458a7a9db88a7a9a9d8a4f9bed8a18594a8a17a3cf89dd480289d0fe8389cec5d18998ffc9898d6e7f898b3e29896dabdf894636078944bb88891a677e88efdc9e88ea086b88e7509e
  | 7, 26 => 0x930ebcb392fc748892ea23de92db25c292ce46f592c0135a92acd3a9928a1cbf927b06c7926dc3e99268e819923924e7923619c092352ad9922628d29218c5af920b51979200fbc291f26bdb91cac90e91c152a491b813ea91aa7544919ed099915e5498915246649132c80391289658910d719d90f7e00c90dca57990bfb44290b665a8908ca3269084abc19078869d9073fc369044a7e790408598902befcb9026892b90211671900c738d8ff880668ff6a4168ff516208fccc2048fa1464a8f9f0b0e8f95f2698f909c258f7bf8f38f6eb9328f4ddcde8f088a868ef4b87a8ed6728c8ed0210c8ec451bd8ebec9e28ead3fb68eaa8e168ea204f78e902fad
  | 7, 27 => 0x97e44fd397cba8e397c4975d97c35c9297aa230d97941ecf9785ee349781008d977f3c56976c1c76974a5a399733ce05972d529c96d72ef996d0132196b804b3969a8a4c9663bef3965c95899659f5eb964ecda7964c72dd963193be96305e10960ecfe296066dfa95f24b8195e556da95cc8b0495c7433b95b0bda295a2f5c09594c00d9590b85b95723097954a07bc951f691794feee7c94e8795694e19c7794aecca494a0bc34949a11839493f2d8947cc7b29478e9069466b5f3945c20c6943f95f2941fa722941f45fe940b257293fff13f93da0a2093a98caf9393fe43935f4f1a9352aeb4934ff48a93479e159340ec7093384e8a932e323993241b2a
  | 7, 28 => 0x9d3c54e89d14bd429d020fbe9cee05e09ce83a339ce503cd9cc2af719cbdea8b9c926e6c9c7c6d9a9c4f282c9c4026039c3918189c0635639bf696969bea9eb89bd095b39bc967059ba8ca2e9b97daa69b6696f89b62d21f9b53791e9b2dce579b0e75849b07c7ac9b0132a19af1f8a09ad029ea9abdc1009aa7a1379a9d4eb79a8bf7aa9a5464e39a43ff869a3cf16c9a399e549a394b469a1c8ce899f4fa1499bb987e99baf76b99b2b20c99a4bb029990d194998e521e998dc66d995d02aa99542108995297fd99515bfe991a12f1990fc09798f5fe4c98e7d05098b61d569897bb25987780ca983d2b069836ef2698032c5597fd6b5a97e9fd5897e859e2
  | 7, 29 => 0xa26fa34ca258df4ea241a4fda23a6990a22151bea201a11ba1f4fb64a1c22db6a1bcf586a1908e8da18ed7a9a1798aeea14856ffa13e3f1ca11d5534a116a24ca10a5eb9a101dc92a0f982e0a0e8d574a0de5c31a0c38f0aa09f4f5ea093d74aa0855b69a0809e73a07e6740a06e7d5ea06bbb55a04daaf9a03d4760a03a73baa01338ac9fd92c0e9fd836f99fcdc33d9fc81bf19fc06a3d9fa3366c9f8e9bd39f67cab99f429f419f1c440a9ed42a8b9e9987a39e756f2f9e7211cb9e6f30de9e60f45a9e503ff39e4ff7719e33d4ec9e3064849e2dbe589e249b249e12fb039df4f9a79deb9d439de491ff9dccd3d09daa7bcd9da41f8a9d5ae6a79d4e037f
  | 7, 30 => 0xa7bcea0ea7ba6418a79c234da78a56b5a78974f5a76b4f4da7683111a765494ba737af33a7352dc1a73369e3a70efd7da6e55fc2a6c27134a6bf7766a6b4cb06a69d391fa697208ba6434759a63fddc9a63e017fa6375980a60e8feca5f87e3ba5ef21d7a5d302cca5cc6a95a596fabaa58b8199a58968f4a54ca654a54714f0a54349f0a53f8738a51841d6a50cf57ca4f18a74a4d4300ea4c79082a4b9a5c8a48acf09a46c69efa45e75ada4586718a43fb11da4234630a4033f63a4011212a3ecffaaa3ea8041a3de66afa39ac362a36095aea35ea4b2a34e1447a33be304a333f748a320cff4a304b735a2fae475a2f38e3ea2e8a51ca2b0c866a2a0d34b
  | 7, 31 => 0xad4fb26fad2af85cad209d4fad1d40b0acebc603ace3147aace115a1acb91e98acb391a9ac9733e5ac8550d0ac7da328ac637f17ac5f1aa1ac5bebacac52d070ac3db7aeabf9e0bdabb013c5ab9bd696ab8b1150ab6cc07cab641a42ab49c28aab460820ab377bdcab1d5ce9ab10afb7aaf7e2b6aad29c7aaab8425baaab18bdaa8ba3f5aa6547cdaa452991aa0163e3a99b873ca99951aaa99385afa9925c3da98ae791a9818b2da97834fda9391d28a9307effa927f774a9212de6a917ebcda8ed4db6a8e68456a8de6e08a8dc245ca8cd28afa8bd2881a89c906ba87f486ea86dbc2ca85e41a0a859893fa84135a5a82101fba7fb6463a7eb83f7a7dd0816
  | 7, 32 => 0xb2a00218b29fed24b29c2681b299699db297c297b28cc84eb27ba38cb2714546b22e5d43b1edf978b1ec5cfdb1e9f931b1a60c98b196ba77b1873939b16b1da2b15ac357b158ad0fb156003fb14a7c74b146c193b129e2dcb1200722b104e717b0e3b6cab0cd4dcbb0bd8805b075b182b044ba39b0443e12b03f37aab03b1c5fb0264eefb0049811aff43d18afd30abdafc692dbafbef88aafb5dacfafabb432afa76b89afa392a4af7e5c2daf78aea8af0d14e2af0aef8caf0a1d0eaf007b4baedbeef0aea16477ae65c038ae4f062dae4a426fae45eeb5ae448bcfae39d5bdae170e0fae08364cade7f4b2adcfb474adcd7a96ad81abe0ad6167e4ad5c62cb
  | 7, 33 => 0xb905c68eb8f8b8d4b8b4c543b8997bc3b877b3cfb862b3f4b85f3f6eb85692fbb8110090b804a938b802dc33b7e69520b7d88107b7d57de9b7c03409b7a54ad1b787d481b73f38ddb72f4b60b7109976b70e3c8bb6e903efb6d603d4b6cf96beb6b71fbab6a9ab77b66db2f5b664c18fb64c6ba7b61a2cefb61974efb6187b80b5e1844eb5df9bc7b5dd57e7b5aa4304b57ed0f4b57ac8adb556e661b533f09fb5216170b520c544b506dc05b4c9a2bbb492032db4881007b47e4a17b474ed5db464b532b4603763b442d94eb4339b5db41f3c63b408f737b40748eeb3e9ba42b3e25050b3c24a54b3a0dc92b34d471eb34b2de9b341a868b3129c5ab2a16f37
  | 7, 34 => 0xbeedd0cabedf812ebead66f1beaa6da0be952dc2be54e56bbe4929dbbe3c4fb4be390894be36b069be1fbf6bbe018efebdfad6fbbde508e2bd9d384abd910099bd8cffe8bd60ebc6bd5c6ceabd55ac4fbd3930fbbcf7eb2fbce8c5d2bccbccecbc962477bc8b9d4cbc4e049dbc3f83edbc1d1430bc08914dbbecc5edbbe6e79bbbdea910bbd221acbbc2fc4fbbb4f983bb9f5d81bb6282babb3f33fabb21f33dbb0d12b6bb047345bae2731cbad7163dbaa42b16ba97e60bba7ad46cba7a9addba5a3a37ba5115b5ba506113ba4dfb32ba3a7919ba0b67bab9f8020cb9f0fb2cb9d7cc39b9cec865b9ca7d3ab96f2564b94d0b18b941a5deb9244151b9238bb6
  | 7, 35 => 0xc4c8bfc2c4b27af7c4a909ccc492aefdc4815fa5c45b31e5c45b15b3c4237999c421d5b9c3f04a81c3e22da4c3d804b9c3a48965c37633d5c35a0575c354292ec344729ac33655bdc3291744c318a1f9c3011f51c2d317e5c2cd7e57c2a56e5cc29ccb98c22b236ac20f561cc2023a04c1fd94bec1d10fbdc1b1df49c1984679c186b0a2c16eae9ec12f7080c10d84cbc10c93d2c10adb92c10593c9c0cf08e9c0b58cbbc0ad9bb0c0aa5d7fc062bd7dc0290e88c0234e78c00c24dfc0074296c005c2cebff53263bfeb3779bfd73578bfb0bb14bf998af3bf8fc338bf8928b0bf851e63bf6f1fc0bf581b4abf3f3911bf3e41cdbf2940edbef59e9abeee1fcc
  | 7, 36 => 0xca08f644ca011952c9fd1b09c9f3d846c9c45eccc97dda6fc96fe6b4c96eb512c955416bc92b194cc928a34fc8e5c16bc8e2cba9c8c9026fc88bdcdec864a3d4c85246a6c8439af0c836f3c2c7ef4cbdc7e84179c7dd2e0fc7db80e1c7cf9c77c7b9162ac79e44c6c79b97c2c791c312c77e7691c77d9573c77496fac742e426c73f73a1c708d5a6c703eb0ec701f6d2c6faa50bc6f6232cc6f1b55ac69e7be3c6934f90c6568818c635945ec62aab9ec60dec1ac5f87b2fc5d82793c5ce3492c5a1bf72c55bdcc9c5502ebcc54be99dc5481b76c5338d44c532c1fdc52e1fb3c51224fec50d9204c504e21bc4f17c22c4e571b1c4ddd6f3c4d78a53c4cf5180
  | 7, 37 => 0xcf34dabccf249d9acf0b2d9ecebb68a3ce6a62a9ce62175bce5f7bbfce4910dace43ae61ce2e3032cdfbffc3cddfe8becdd100f8cdc8ba32cda89e8dcd93536fcd82584bcd681feacd65b544cd5027dccd4d4423cd3ae17acd2fe93fcd20b155cd197cd1cd0866afccfb2baeccf8af74ccd45b73ccbd92f6ccbbc728ccb5ff8bcc8b39f1cc67d89bcc5e9a47cc5c8ec8cc32a41fcc26775ccc0a27a4cc01df98cbf892dbcbbcb7cecbb2c260cbb0dfe0cb9f0c58cb5012d4cb4bff35cb488ab3cb44679ecb3a78bdcb11b533cb0e0e33caf1ca9bcae3ff00cae0f3d9cadcbb49cac74dd0cabe2c2bcaa8f2f0ca6dbb23ca6a6ab8ca4770c4ca3d6bbfca286de4
  | 7, 38 => 0xd41890d1d4138bfad40806fed3d3e2c2d3cbe778d3c82579d3c51035d3bf8548d3ac0cbad39eec29d369c6ffd35f5289d3491c82d34828d0d3425127d33b83f8d338bdb8d2ffe58bd2f50777d2e2b363d2dd1912d2d954e0d2d200f6d2d00989d2b65212d2b09aded2a7bf81d28d8dc2d271ba71d26b7512d25d8c25d23c8d64d23889ebd2098388d1c7e360d1b1b30ed1ac8316d1a48c12d1a0d865d17fd6a4d130e37ad1256833d11c0b79d10ff778d100f577d0eed897d0e1c93fd0b92cb0d0b2fbe9d098eb41d07fa50ed06f7176d05844a8d0523ab0d04a8bf1d03db7cad008a737cfffa44ecfe0b2a3cfb8d3e0cfa9f353cfa119d7cf8adf10cf46f96a
  | 7, 39 => 0xd9b5d8add9b44a16d99d2432d984ba31d982c8fbd96bf2c9d94644ced91c549ed9137c0cd9095fbbd8eb00bbd8df48fdd8d63aa6d8ca65f1d8c85780d8b0a6dad8ab9a40d8889027d871e3f2d867a425d8410c19d83420ded8316a54d81973e6d8114742d80abb2ad7f82372d7e773e2d7d7b214d7d25a00d7b7ad4dd7a0aa52d793416cd7899138d7809a13d779ba3cd774e66cd759f9b3d755da3cd74112a8d73f0427d70d9e6ad6d397e6d6a4d1c7d69fd3c0d696775cd6827ea1d64732f5d6135f59d5d51448d5cae496d5bf975bd5b41e40d5a576d8d59b5b0ed5443201d5220327d510f6f0d5081364d4f194c2d4a3bcb0d476c93dd44a35e9d41a74ea
  | 7, 40 => 0xe0750ed4e0528bf0e0500651e040dd5be010dfbae00de57fdfbfc015df99d6a4df7eb290df72f61cdf6ad04adf68f3efdf138139def54073deeaee19de9849e3de5b630ede50ece8de49688cde2e2f83de2a09ecde06b0baddf1f4bcdd4c907edd35998bdd2fa325dd2cc0f5dd2587bbdd09945fdcae8f9bdc9bdeaedc79da45dc79afd4dc15be7adc0b8b92dc054a56dbff3966dbe718f6dbc5bda8dbba7fffdba270bddb873ec1db5fb3abdb5cce65db5c5c89db4e2beedb4d990bdb3dab48db31ed0cdaf698d6daec7f16dae88803dad66d4bdac1377fdab41f72da9e200cda868036da803c01da753f05da61dd2cda39b1c2da08478bd9e72c21d9c9671e
  | 7, 41 => 0xe524c475e51e4760e511c6b2e50d18f3e50bc1f0e4b821f4e4a9c7bfe4966ad9e48f5f95e47b2b3be461410ce44a5e60e445ca2be4370962e415aa6de3de58c9e3963e6de38f2d78e38d9811e3866ba8e3518b52e348ce23e3412cc1e33cf692e32ad7e4e2deeb6ee2dcb27ae2c0314fe2bced21e2b50a36e2a22ed1e29557f5e28a04cae283c095e27b5cc0e2785dd5e27552aee26d9beee25bb276e24c8d19e1f88232e1f74cd8e1de2ce3e1d7e8aee1b9431ae1b2c559e194e607e1938d46e1785573e173acfee16bb0c1e1610877e1476a84e12ddecce112bdb2e0e89392e0e68156e0cc70e1e0c451b6e0b7f111e0b33524e0addcd6e08a5211e07f22d5
  | 7, 42 => 0xeb72283ceb6d571aeb69875beb406b8feb2fc48eeb093577eb00fb13eaec1db0eae1524eeadc87a5ead2b863ea9deb83ea94d34aea8e91ecea8c07c4ea6a2fdcea50b532ea33ef28e9f1eafae9cf9874e9b46a8ee9a4ea40e9430aa7e93d90ece935373ae8daf5d2e8b1166be89fb0f7e899e251e885de1ce86005fbe8538ae5e847af82e817d8d4e803d04be7e40de4e7deeac6e7d6a0e5e7bd6f55e7b52c4fe7a7b2fee79d5b38e7751ba4e7566ab9e7253829e71705cde70827ede6f18351e6e4ee01e6e489dbe6ba44dde6b9fac2e66b2de6e64eaf5de6343ff9e6341ff9e6318b73e5ae318ae5728106e57096d1e542f83be53958b2e52648e8e5260c39
  | 7, 43 => 0xf1d1c126f1cfaefdf1ce1097f1b9052ef1770418f143231bf1411580f1267429f11de759f1167821f0f2ff20f0ddb18af0d81ed1f0d31038f0c49457f0ba83bff0953d99f0933babf08f38a7f0296f4df025679cefcdf7b2efa703a7ef95be8def7db586ef57b8faef16e17cef0bac81eef07f60eeeb003aeed05226eec3e4faee985603ee91d2c2ee8c5e67ee6d2563ee5fd49aee3f6fdfee396f22ee343295ee1ac075ee12c54dee04b134edfe44b3eddecab8ed9ab98fed8d83bded64f41ded2e695fed105b43ecf958ccecd22522ecc388c2ec9aa4e8ec65e546ec519efdec1a7a9bebee4d1aebee1786ebdefaa8ebb44423eb9e1840eb8e72e5eb8c4128
  | 7, 44 => 0xf75095bbf721c153f720e0b3f714a501f6fb34a4f6f4507cf6d56233f6af65a7f68f2ba7f68e4a3df66671a5f65218f3f62716d1f6260755f61649e1f60f6f16f60e6587f5b7100ff5956cdaf57ec026f576a705f56a71faf56827ebf563e839f54a0a26f545a6acf524d273f4e61d0ef4e5306af4c9d0acf4a1f9dcf498ae1cf497a006f48e01d5f4898329f46969daf460b5d7f4211c37f41c0488f3d61ba2f3bd91f3f3b130e6f3b01c58f3aae1f6f3a8a818f39fce9cf391f779f37da64df3754450f3733036f37209e4f36b879ff346e419f32d76d3f2e61f92f2d2b8d4f2c6f385f2c10465f2a6c64cf280ddebf27ff80ff2666bcbf254b0c0f205c88b
  | 7, 45 => 0xfe35c021fe0dd74efdccdb51fdc2280efdbe1e52fdb34b4efdafbc34fda9c5a0fd5c799efd42905ffd3ce5b2fd3013c1fd0ebcbcfcea21d5fccdb787fcbec070fcb72a1cfcb0afc1fcafb956fc9ea2f5fc615586fc3eb1b8fc212756fc1493defbf76859fbd8e446fbc1bc8dfbbcb1d0fb8d1e6afb88fb78fb8694d5fb70adb3fb50f6a5fb504875fb2abd33fae88672fac39fa2fabd418afaa86ed7fa8c2d8bfa01bf3ef9f2d9eef9ac0c94f9a8b337f98a212ef989d721f96842f5f9502422f93a5051f9091736f8f99c2bf8dbc959f8864311f874971ff85feedbf84408b9f82e5cddf821a1bdf8037aa5f7f54a0af77a45c3f768559bf764c7eaf75b3d8e
  | 7, 46 => 0xffff8f86ffff82dbffff0634fffade40ffd54ae7ff9ff7b5ff86098aff794e6aff640b3dff635442ff4da10aff4c4dd0ff3837afff27bc33ff0402b5fee73185fed6b074fed585b7fea35548fe846103fe82066dfe7e7e7afe770e46fe69f639fe52e151fe3ef46e
  | 8, 0 => 0x12a036a6128177ed11c9fc59118cffeb117fcfcb1106cdc71101c9f510eee49c108a8de8108a262d0ff672820f1c517e0edcd7070ed133ec0ecd7e060eb2ba8a0e532e160db6ae630d359d660cda57470cd4669f0c9500f20c11c00d0c041eab0bf185b20b5e54bb0b203b970af1fed60a9f6c030a5133e10a4a180909d69a7109c8d28f09703723092808eb0907828d08cb2a3508719fb807f0d02407a3890607852a5a07540f080626d89105c078cc05a02dba0544cdf604be9b5d0451cc9a0426a5410406a80e03a5f4b30346c6ec0327c54502f5fddb02c7e1c6020fff7e01dd076b01c0cf2f01b8a8df019bcd0d01737d880132a60a011dc73700f26ece
  | 8, 1 => 0x21a9023c214b274120bd10b42085ba6f204508b5201138cd1fd5f0941ede1f2a1eb180c41e21c84f1dbf2e791da0f8bb1d42c60e1d3ebfa81d0c61251c91f0b51c8d2d2f1c7f660e1c3bd1d81c1160c61c02e4e51bd38e271b9b06e31b6588df1ae554351a51558f1a3039c41a2ecfee1a01f53119b15e6819959b0d19728323196926bf194eea6e194d07b41917953718ed5c0818b98c20189246be186b8f5c180f157b18097fbf1804d3f117c02815179ba5681773f9151703b38d16c885cc169f5cd9169ad4dc167ebc1d161ad833159b56a614c25be7147be17a147387c8140ddc3213b478a2134220d9133606d9131d3b5412d88d1712c7ac7e12b53745
  | 8, 2 => 0x387f886f376a4f69375c328c36fa74a8368f6cac35a8333935895b04352b3a5934bca48e33e83ed833c0c90033833edf3354954532db8bcc32c96d1e327c9e7a3265f79931c32ec331b30d7c315f0dca3116eaad30b17a1b3069bd2d300d39e92ff1212a2f1583e82ea7d59d2dbb214e2d6782ad2d2b64b72cc710002cbbaac62c9d909e2c8995d12b7a0cc62b384c952aa950482a9cb8fe2a8a9e5e2a5066c52a339e292990644b292c0d972900b4f7289aca2c2880e0ed280d857f280c081527d93e0027a4a97826dddbc726c74c062563fe192547379b248349f2244d7067240356ad23bebf2123937e8522f2b39022b3913a2238b79e21d460ea21b44742
  | 8, 3 => 0x4cfebf194cae6cf64c8d80f44c8364a34c6505a34c02950f4be20cd84bba97004b8b4c2a4b0d46544a93910d4a258bc549dfd61949c137dd4937a4af490e14d748be36e9482cc71147e56217479295b94749554c46d9577146cd9c50465f78f84621c4694541e848452bb7f644aae86244333198440fed9243cfd02243cc419643cb072843a4cbbe438a0115436b49e5435ab78b4323f83b41a8351a41a234a6417604ab411da5b740f62fdf40b9cff840826b97404e605b403004733ff1a89f3fd89f2f3fd242ec3f643da43f1911403eca17bc3e22f7d83d9cd9ed3d88f5423d7b1e3a3d41059b3c5cd0913c05e1c63bcc4b8e3bbd9fd83a4a87f9392a1219
  | 8, 4 => 0x60f5b64260c081b760bf4dc960965ffb6091d258608a602b604bbc7e60364b426014a9d05f6ce3e65eec2d245ebd6c475e6214035e471a635e0ed8325dfdbd4f5c6c86d75c5597f65c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac5b1760205a910ab55a44828158bcfd2358871ddb58652e3d57c4634856cdce4e56a65876567ab1f4567057c4563d6c9d563a3637560409b255fdc57d55e7a0d65516b86d5514da2a53e9ff78532569085310cae852e2f8d752d41b94526f455b5264f30152377d0751bbbb7551a2f1b551529dc45123e0195111b38450c1bb7d50ba5f8b509f8ca35015e3964f85907a4f1c75a54f01e97c4ed13bb34e2e245a4d2f3c8a
  | 8, 5 => 0x78ba6f2e779b444e7774f1d5773a3b4c76e1ad9c76cf8eee76b73a47768e63657673e45e7663a7c675d4877f75a33707751d0c7d74e1c74f749a204b747725a7742c1b037414985b73f742fa739f2b3972f58c2c7278be2071e3fb2171cce63971801e4470821968700149d46f36b6b86d42739e6ce0bd3b6cd46e566cb455396c8cdfa26bf5ec266bee9c076be3cd786ad542766a75398c6a314b076a20792e69904ec9690b8184690b0d3968f8c50e686021f667e36ec267a3692b679b211f6724e6de6722ad00670bfc61664b1a336640f86d64f1090064bb1a68644d152063e020e463ce0236621b7fc562125aeb620d6f8d61b3740a619f6a45611f6657
  | 8, 6 => 0x8cb80d3c8ca877188c5ba5cf8c53b6888c27a7848c0b847c8b9a7c8c8b3625d88b1d15ca8a713de38a3f96dd8969c355895dd9a18899f1fd881c49d6877f470c8726336286bb27768646d6de85db428985cf5b4385b3ccb185a3bc0f85823cea852f6aa28507f4ca84d0ab2d8436264384135e9583e8819a83b31a7d83490ab08319913681d2870381a2fbbd8169110281477311813745fe8130b34b8124f5e7810644fc80d29a398077f71980067e947f82a65d7f2d59fd7f1e4fa97ed5e67c7e2a903d7dd7bdf57dd6920f7db0481d7c1b05047b84bff87b7c8fb07b4367897ac3e1087ac297f57a5ac6337a076bf279fc07f67985c097795af53878d7caf1
  | 8, 7 => 0xa039bc459ee8568d9df24a1a9deb9d439ddb52d89dd97e959d717a869d3b975e9cf9c3bc9cee05e09ca6bdbc9c6b500d9c4dfd449c31e4e49c26fc249c0a3ca09bea8a5f9bca85189b4c7f429b0e75849b0132a19a8d182a9a80d3c499d4553f99661cd8991cda3d9914f27f98fd6fd798a7fe43989ed4679839f57d97de4ccf979476b897941ecf9790a9e0977c745d97181da996f519d996608734964fc4fc95cb9afe956af0e495546bd094ea21509492ddb2948431fc93494f8993080b4c9301e1e192bd4609928a0576923c767591ffdd07917f8e9791505196913e368f9097011990943691903af60b8f95124e8f66a91b8f0950aa8f0252678ed4acb6
  | 8, 8 => 0xb7f96484b6b375dab682980eb535655eb51da5ecb3ef6d88b3c7f7b0b25ec8e9b1f1f8aeb1838f47b158ad0fb0316723afe37ca7af8e44b8ae6ff2a8ada97aa9ad1f9a1cacd99b96aba98afbab2b8525aa7319c3aa70fe3daa6baa8ba96bd003a9536d8da92e1f67a906a98fa8fdcabba8fc3611a8dc75baa86c13e6a7e190d1a7787976a6ea9da8a64e8b36a5dd0329a5c5513da54e664ba549f6c7a54349f0a5312b42a52b97c7a4c9dd97a4c92733a45e67e1a451de4ea42a80b8a3dc3944a3d3d878a3bebdf8a3ac4ce7a37ea8d1a323bf6aa304b735a26835d3a258df4ea203df1fa1f4e361a1cf80fca184c90da0bdc985a08ce91fa05927dda04f7c21
  | 8, 9 => 0xcaccec61cacb121cca965058ca94fea2ca93785dca8c625dca5896e9ca1e5d15c98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c8e27018c87c4895c840604cc7fd48dcc77d5d96c73f73a1c66c1ee5c6579413c5ca4838c5825014c5742e9cc5547d17c52d073fc4cca2acc3e57ed0c3753fb4c33bcbb0c3101f35c242cba7c18ac36bc169a7a0c165d7e1c08ae272c088584ac02126d4bfeb7902bfb0bb14bf942fc8bf75efa6bead66f1be769f18be3ac516bdb79b24bd95ab3dbd4e9e51bcc844cbbc64b401bb67486ebb5f66ffbab4727aba7a062eba53eca2ba11faf3b9fd1a70b9daa94fb98f1528b93140c9b8db3bf4b806c79fb800f691
  | 8, 10 => 0xdffd34dddfcb65f5deae0fc1ddf5fcc6ddda770fddce86eeddae2572dc851221dbff73e2dbe0235adb747efcdb4ac3addae1e332dabcacbbda70651bda3ecbd9da1ba67fda067d68da025fd3d99ad6ebd916e5cfd7c3a15ed7c1c93cd7a6873cd753c3f4d6d37c15d69e5019d696775cd68458aed676da41d6494dafd6363344d5fbd361d5e9694bd58f793dd544585fd4d1d63dd4034cd6d3f12e28d3ba0645d3ac0cbad358ca24d304bc80d2c7c583d2b37aa2d23eabb7d175aa0ed14ce07ad118e234d111535ad0c9d227d0bc3a17d0ab1f49d0657b73cf54f589ceca0d03ce26f5aace16f6e3cdef810bcddc3d11cd79adfbcb78c448cb694c08cb41d630
  | 8, 11 => 0xf5b49804f4ed8e48f4da989ff4c886ecf4643038f3c7c4c5f36e4cfcf2bcd50cf28c5bebf2894adcf1dccc71f1af9c79f08e7f4af071128bf029aa86efb5a3deef2e9b0feecba126ee82c328ee3f6fdfee18b783edacebaced71f1d3ed6973f8ed03ec8bece124ddec663512ec4ae460ec01c0ebebf3dd49ebeba476eb8687baeb7d2b56eb6b0ca8eb5881baeb406b8feace13c6eac36ef1ea5d0618ea2c2158e9b88a37e9877a69e95ac8b5e8dba282e8a9e5dbe892c0b4e78c552be72b167be6c3db03e68136c5e64eaf5de620c3aae5856fa9e5685c65e5563db7e50d18f3e3a3bb46e3412cc1e337d007e286305de27df1c3e2182b15e183f5d5e07b3ab3
  | 8, 12 => 0xff89d50dff652815ff257e59ff123350feceb7ccfe5a0e72fe3e3619fe09dc14fdf7bd66fdf4a2a0fd1304b1fc4e4806fc453af5fc2019cdfbd97b37fb3c38d9fb1f7172fabb6945f9f9b931f9d0f0ddf98cef47f7a272fef6b22f67f6b00b97f6a010b9
  | 9, 0 => 0xfe971ab2f9554771f92dd199eab44034e5f2c308d43a869fc68acfd0c43bc065c0a94172c02871deba47a138b749d50aa0e187959437159c8ff96af68f8b65ae77cbd18269904ec962a89ff75d017f5144efaef6448b58423ef2c9303d084ce71957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1b020a00600000000000001800c018a80181f650805909400000828001c6000000081430805826c0828020000058205003026c13020a00800dd15500301003aa6c082802004001a350414000000082182409c836441401001386c08280200151000588140264a00a018a8060056081414c04982c102802014001a150814026e0820b200800dc10500029001b84c8828020035100058414006ca00a018a806c836041401000b84082c80201401803140a4032e1028001c804d936041401002908028062a01b54d810500400
  | 1 => 0xa01c404c15214031500c008002c629818010005841300001020b200604002054c400c08004aa002018100000000c11040000040a0a4020030540314c0d326282c60a018011435041300eca100b2128069d104164010013a20a00052000001a150813026e93220a00801d510500029000006a1282098076041059004004aa000b082800414000a039003b28002c20a00000000000000500000000000080000081038806000d12820a007648005881400001028001c6040040016204c09024c08280200000c835041300
  | 2 => 0x1b220a006000016081008c08820d20007200000582040e3020008260a00600d926041401000006a9a82098000100500c5303800342081c801486011531500c00a428062981905884350040000000000142080000081400808000000000000a549810500400001306a0826000045054204c0982c018a05201a70414000e4002083480014800000000032041000609a820980079000584140080034208148000065500008c0d8aca182052018000005881201ec9000b1028060036041008c000020990801802649810500400
  | 3 => 0x8e88280014800004000a038c0c00000a0609024550005841400002000101c6060016081048c080000000000010004c15081302ce8824aa008019c1050940100000001aa01101700c5058c1403e4182a018a8060036041028c000062a0005181800d820500302001b04a8826000035016104c000062a0001181800953200e3004e0820b20080000460d5104c013820a0005200000d8104123008e93220a008000036540314c0c00c418a801818004135500300001028620060441620d54010023a20a0007200001803140a303
  | 4 => 0x1c2080032416314c0c008098a8018180000000c01020018a64824606dc65441029000002aa0001181801000080a303001b22a980601002601610500000ca20a40980c74d9105004004e8828001c800002040c400c0baa4c08280200000c532500303001926a01460000068d4104c01ba2082c80200374414000a4006aa000b0828019c104c94010000040898801816704143500400003106a88260041620c1401000002a02c409810000000000003000006a1024020032540314c0c0000102091008018c20500302
  | 5 => 0x8a8044060010500028c00002081c091800019531508303002320b1826060000041320800008c80407181800000081220300000a61024040025494104c0000000aa07100001190080a303000b28001c600000000020440400c421a011800001a520c530300082a41826000031402028c0c006282c64981800c53240a303002324a0046000000000018410000009a2610100000304c020000000000242020040500038c0c00001a820900000c5450c130300328628146060000816314c0c000018a8010180141058c5303
  | 6 => 0x8a10240400000c940080c000702809180000410280e300000000001c2100046481400c08004c82c6298180000314022030018a648046060060115314c0c000000405101800c1058c53030018a050246060010416400c00000501c091800000032012200000000020a2020046402038c0000000180910100188454c530300000800044060000000000000000000407101000594000a300000b20a0146000006841038c0000ac08286980000592000e300002320b0826000000016204808006a98a401818009545041300
  | 7 => 0x6a014400000008104880800001900710000000204022020031060a006060050540314c0c006a82c2098000158104c930000000070244000031509420c0c00000000708080000430122020018a0b2006060000100038808000d2000718000099105003000000000182204004000a038c000000018801010019430412303003106082460000104c9400c00006c8820918000149520c5303000004a81c40000000542048080000228609000001a4000e3030018a8a102606000000000001c000020060100000002044c202
  | 8 => 0x31262a006060010509400c00000010286900800000501220200328628046060046541314c0c000018007100001884340230300004070246000026041400c00008a02c2098000119250023030023220a006000010495400c000000014091000000032002200000004081c40400001000388000000200051018009810402300000004a98040400624c5048c0c008c282629818000035002200000008001c4060000000430404006c88205180000812000e300000002a80440600620c1400c000062a2a011818000040080203
  | 9 => 0x18a6aa0060600620c1048c0c004c02c209800011935441300000004aa0040400000c13008080000082071000004143500300002900b18a6060031416304c0c004c88207180000000080e203000000501c4000031548304c0c000501c09181800002040c20200000070244040000016104800000009801101000020280e30000000a018a40600454c5008c0c00800040718000194104123000018262804606000000021441000c498a05181800000000c102000000001c204000014c40080800629aa40981801181040a300
  | 10 => 0xb2004040065081048c00000000046082000c50501230300202800146060026416304c00000000407100000000340c202000820101c6000040500038c000000182641000000035412202001aa62a00606000011403880800000180110100000324c0200000008a1824040002816314c0c000d08205180000000580c2020008205024600000001631480c000020001101000001500e20200000800184040062141314c0c000d18a091818000035481201000342082460000304c5200c0c00ca98a401818000000812202
  | 11 => 0x22aa418a60600604c5028c0c00c098a8018180000204c12010022a8a18a6060006900028c000084a1007180000c1520c5303000000b0984040006900028c0c000020a4090080000000c5108002304081c600000000002842000628040918180181314123030000080a0040400650c1028c00000022820901000813148030300000a620240400620d5400c0000001908010000000104122000022a0b18a60600620c5008c0c00a0a9062981800c9520c5303000008a8044040000002018808008c082071800000003806202
  | 12 => 0x20020400650c1028c0c004c88205180000d9254413000018a6aa106060065441028c000000100801018000005012203001024001c60600620d5400c0c00001906010000114250413000031262804606000010d430808004a82c20980000c53040a3030018a60a006060026441048c00000d12820980000000081220000000648244000026416434c0000ca102091818018830402300001b22080460000314c1048c0c00001aa80100001183040a3000001c0a0246060026416304c0c000d290609800008125041300
  | 13 => 0x1302081c600000000000002400ca18a40981800150500a300001000b10260000204d5400c08000029820901000000590c202000140a0246000045514028c000020804051800011905881300000b2400146000010481400c00004c82c869818008143500302003106282460600620c1008c0c008c182051818019531500303000006001440000000c1400800000d29060981801180540a30000000a0212406000080a038c0c000010240101800002544020200000608244000030515314c0c000101c0918180000324c8200
  | 14 => 0x82a084040045148304c00000d2908698000000104c1200002100b2126000035494104c000084a1007181801193140a3030002a0a0146060020016204c0c008c98a80181801182040e303000140a0246060045514028c0c008ca9262981801813140230300192a098a6060046416204c0c004098280181000000380220200232628246060040002028c000020a9086980000d9205003020000062982406000080a048c00000029060900001180540a303000342a900600000010c40080800ca98a409818000000002102
  | 15 => 0x218204006510d028c0c000009809101000003240a20000130208146000046081028c0000c421a0918180018058c5303002324a8826000045148304c0c0000000000050001a5210d30300130208246000042016424c0c00c422a6098000000000000080000040a184040052416314c0c000018201100001014000a30000328868146000046402028c0000c421a8018000099104023000000060a00406000080a048c0c00c421a80181801191040e300000008a9024020035514104c0000001aa209000018843412300
  | 16 => 0xa498a4060000114204800000002805101800000080a200000000021a204000001404880000000820510000000315082030000000102204000004140080000001aa05101801191040a300000000a81c400000010010080800ca182091800011505841300000002088040400464c5008c0c0064a2a62981801182040a30300182a498a6060046095104c00008c82c60980000005010d20300000a020a404000014c41480800c422a609818000015500200002b020a12600000004c4008080000218011010000035081202
  | 17 => 0x4081c406000010d4008000000000010818000030402202000000b10240000000d540080c000021284101800000280e2030000080004400000000040040c000029060901800000540a200000006aa10406000014843480c000018a091018000003812203000008a804400000011420480c000008286900000000590920000000628144060000000038400000021284100000004200a2030000060814406000010d04880000000aa4010000000000121020000080a0040600000164008000000200051000000005900203
  | 18 => 0x80a004000000000008404000022a409018000000081103000000b21a4060000115204800000018a40101800002000e200000008a814406000008102880000001028010000000000061020000086a10406000010102880c0000182091018000042402200000008481c400000008140080c00002020710100000454c5203000000009820400001151048000000202051000000002812203000004a004400000010d4208000000102091000000010481200000006aa10400000011402880c000021a051000000020480200
  | 19 => 0x8a992406000008102880c0000082011000000042402203000006001c404000008100880c000028262901800003540a2000000000190200000011431480c0000102091018000005881203000000001a20400001080388000000128091018000020402200000000b192400000008002880c0000212051018000042500203000008a08240000000c900880c000012809100000004540a2000000060814400000010d008800000029062901800002000e203000004a882400000009400880c0000290869000000042412203
  | 20 => 0x8601c40400000c520480c000021a051018000043500203000008081c406000000030440400001820110180000058c1200000004a0824000000016434800000021a0910180000000401020000062a12406000009540080c000000060880000003240a203000008a81c404000001502880c000000001080000000010c100000000a014400000001632480c0000000400818000000101102000004aa00400000011430480c00001920910180000314c9203000008680440600000001044080000202071000000031501203
  | 21 => 0x6a00440400000c120080000001aa801010000035012202000008681c404000010d40080800001aa4090000000454c120300000868244040000108028800000022a6490000000354802000000000192200000001642480c00000008208100000354802030000064a004000000041424800000000009080000004500a200000000b182406000010903880c00000826490000000000c0100000008401c4060000115204808000010207100000004240a2000000084a0040000000800288000000000268810000042412200
  | 22 => 0x2102060000000420400000000009081800000010d1030000000102200000000003840c000000062881800000010110000000002122060000000434400000000080881800000000a103000000010020000000004244000000000208800000000100100000000019220600000813048080000000828810000035481202000000a81c404000010d00880800000000508000000000c11030000040a1a40400000c10388080000182801010000032402200000006a90240600000c1048808000022a609000000030480203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2c0a058060281505013048110400e03c0500c0e0380d0180c02c0a0240801c060140400c0200400
  | 4, 1 => 0x44190640e0600c05c0603803
  | 5, 0 => 0xc02f0b82d0a4290b02b0a8290a02309c23098250901f08c220841f06c2007c1e0741c04c1306c1a
  | 5, 1 => 0x11444060431084104c2e1003f0f8130f4130f03b0e81d0e4180a438038370d8350d0220cc320c413
  | 5, 2 => 0x882604c130385304c520385104c5013c4e060490fc4d1304b1281804c181244811c18118130601f
  | 5, 3 => 0xec1304c2904c1f0b0440040e184601605f1785d0a85c0f05b0881e168591605704c531585504c54
  | 5, 4 => 0x1b86d1b06b07c6a1a4680d03b08c1f19c6608065190440384018c0407c5309c6206c460f0380381b
  | 5, 5 => 0xa42e04c790ec540e8781dc630b876160200c0121d4371d07314c700d4271c8711c01f1bc2816023
  | 5, 6 => 0x104872004009c4f218132141f1608420c5d2082a2045c2007f060131f87d15c291f0460f0181ec7a
  | 5, 7 => 0x2403b08c8023c3704c370608e09c230888d2303f0d48b22838060891742a0d80f188572202204c3a
  | 5, 8 => 0x2600e07c181a09725838254940602906c3724c1a0602911420248120f0681101d088372442910829
  | 5, 9 => 0x2180e2683c0381d2645d0a892048182045e12c2615c1304c291205c11c401c81f04c13
  | 6, 0 => 0x14cb02bcaa2b8ad204ac1286d2ac902a8a92a0a709ca6294a428ca2284a027c5b278380e09d2709b
  | 6, 1 => 0x78be1289f2f4bc14cbb0f01e0fcba2e4ac2e038240b80e0b72d8b516cb42cc261943c0e0b22c452
  | 6, 2 => 0x33cce334cc32c222f8a8328c90f0b23203831c9f088c6314790785314cc42d4c330822304c02fc4a
  | 6, 3 => 0x380df0ec9f08cde374dc0f0db06c3b3681b08c52208d9360b2354d71c0cb358d5350d334853344d0
  | 6, 4 => 0x3c0713bcee088ed3b0eb3a8e93a09f0785239c523982739453078e438ca73885308cd214c7e2f8e1
  | 6, 5 => 0x405001485f09cff3f81e3f45139c383f0383ecfa27c27290f93e0b43dcf63d41b3d0f32f8f21a8f1
  | 6, 6 => 0x444534409d1450f09caa43838434273090c42d0a425080d85341c52419032cc5841504079034083c
  | 6, 7 => 0x474f7128b04705243cb733c520e0be46cb41d51a4651806c382b44a45ccb399164551444c5314d12
  | 6, 8 => 0xe0380e12c0e12b2f8c24a8794a5281481e49d2633c383a125490d848d22351214811f4784a14ccf
  | 6, 9 => 0x4e4cf4e13709d124d9354bc531e4384d0f34cce64c84a0e10e079310fc4a4c0872d52f4b92d27d0b
  | 6, 10 => 0x3c0d13c85b0f0a1391402cc7e38d3f0e13e0fd3d0e12f4f038328d60e0383304a06caa4ed3a488ab
  | 6, 11 => 0xe1480e1470e10614d4604c9f14cf53241e3d9450e0275114333c1b294272e1165081e5045339844
  | 6, 12 => 0x4e8cb0e0d13d44a0e0b60e044148ee1288452cc9129490e038528fb348cb0f0f20e0be3c84a52427
  | 6, 13 => 0x14c260e0383c83c0e11e29d500e14f14cbd1d4c114d0d364be538a22414d0e03d078aa530d50f038
  | 6, 14 => 0x781b3995a5655855ccf558443d555149543ad530795214c4a2c8be4d0f048cc654438338c42a85f
  | 6, 15 => 0x3416020c384b8cf0983857c9f39108578d25752b488ca0e12e4a852570dd3715b09d30078870e083
  | 6, 16 => 0x41c275a0d714c381483f27caf4bd6759954129652d1095903858c274dd62160b235d14488c840d61
  | 6, 17 => 0x30cf2160cf2fc6d5b49f06c1e44d6312852078b34596c5ac1e4101e29c2314d6a5a43c0e03806c38
  | 6, 18 => 0x530ea55c5107976148285d5740785214c525ccca1283c04d725c4be5c11726d460896f0e16e2fd45
  | 6, 19 => 0x1b57d4a490539145f0d23c83d33d39148be5517b5e83b28c4a12838148235e578110383f97714d06
  | 6, 20 => 0x434e20e182394f50f0530e0380e1810798009ca5550f55fcea2b8ca4603f5f81e4b0ac5449f0dccb
  | 6, 21 => 0xe0ca14c1e634273498c2955a1458b2f98a2c89f3049f449896210f129876184a6158449d83078e2
  | 6, 22 => 0x479956501b64c5364991388ce2f5900e03f2f8b263c383f01b0e03807944638df4590f2c83853ca2
  | 6, 23 => 0x2919e2a99d0dd4058cd55e04a3c19c3f8f51ece766d9a5d0376642714998098cf5485365c380e196
  | 6, 24 => 0x14c272a90168d620e0ce4e16e0781e33c812d41b309590784a0e04a4fda2684ea0e0cf6805267d63
  | 6, 25 => 0x7838695a65ed13619a50e0be204531ec522741b3fd563451c4ac383f4525d9a44254227c381441e
  | 6, 26 => 0x3a8d44841e5d0b80e19a50c9f2d9ab09c1e0fdaa58c4a470a12c09f6a4383f52e6a03832453511a7
  | 6, 27 => 0x3613b27cf514d4b0784a45c3c30c1b6c4cf3f5b039d902e9af63dae3c452324a1308ee6b5ac09c38
  | 6, 28 => 0xe06514836610133994027d063c1b4355210f01e534e6078cb6cc380f1b20e0a243ce63dc64518a5
  | 6, 29 => 0x7976149bc6ed335481b17dba51d0e38db95cce76e081399b7128f757cb20e1362f84a6d9b506d66
  | 6, 30 => 0x5c4e614d0e330b2078a7348f23d8b30983c5e4795249f3d0285a9426fc9f29da06f99858c8155dbd
  | 6, 31 => 0xe1526152d0e0c81281e0f5c3709c1078a6700f02d4be435033643c348385845b40c9f4ccd634cb9
  | 6, 32 => 0x3e85209d5471c9f09cdb0881e33c1e5ddc604c4a500f32b8710e06d335c541c7914cbe4417f7105f
  | 6, 33 => 0x6484a5241e4ec522d5c96a0c24a8ed33858529346bd400e01e4885229d2f128e77203706c3841c38
  | 6, 34 => 0x68ad191d109cff32cf24dccb14c75079d035d536e03873ca204d1627838739cd14dcc0e03c72dca
  | 6, 35 => 0x148d814c3c0e0e87605375dd607853479d5458272f547750c90e1636e1d319561279490e0387496b
  | 6, 36 => 0xe1dd329a10e08414945771db309da09d3f0f0524acb22c838764381494366cf4310383616f145b2
  | 6, 37 => 0x2ac222f9e20790149c36364b2785c2149e02f8d634ccc548dd52ddf0781b39cd2779460e0384b8be
  | 6, 38 => 0x8d224c9e729de60883c699e5538381ec270f49838938110550e0132c89f2a952598797904478c3c
  | 6, 39 => 0x14cb94e4f52cc3814c134102363db23e8387adea129520784437de9148f327cd2098717a03c58cbe
  | 6, 40 => 0x5292d3641b128531489f58c3845d6b3f0e827c58128f717d5f07826261135492e0e14f2f9ec6b901
  | 6, 41 => 0x2d9290e1ef1491d4d09f58c6006c1e7b9ed0a0ae0e0b30dcaa2949f6802314d6b0e05314d3944cb5
  | 6, 42 => 0x7cc4427c275e1c5570757c81b14c537c4f066c757c12714cdf0e1133a0ca14982718383f81364934
  | 6, 43 => 0x98aa0e01e43c3c4d8a52e4527e54a148534c81b19038110277e0d07dd474fcaa7d8aa27df57d0c3
  | 6, 44 => 0x7f12206d595817b5a4a5619152a9fb1c0f532c9c3256345827099b5128fc4701e4c0e214d667e84a
  | 6, 45 => 0xe171800b92fc382843f32c1e481960e0fc361ff09dfe2d09f4accf7f44a43cd17956c3d45217caa
  | 6, 46 => 0x804f109cab21c383b8791283b0e03c5845b27caa6412814c375a98f07a002d4bf33c385655b07853
  | 6, 47 => 0x2b8be14c53275746690d6983835c6d27e03364530e0ce448385c8443d5ef7812b28c2733d0d06e02
  | 6, 48 => 0x820534aa074bc383ca0681452811ea3541e54c5268d4c7009f31c374bccf7bd5657c3634963194cf
  | 6, 49 => 0x3351c33c1e0dcc232599830383c0cf27cbe0f01e4e0f282ccf3e838724538285f3f4585720939cca
  | 6, 50 => 0x29d0f1e52e398f733c382f5ac148511904a17e0f3f574838d28359a2f94a04d6657caa590f254464
  | 6, 51 => 0x4ec5f84c9f67d73148ed8489f41c1b0e2115ecc60e16c0e1342a91b148f3149e633db28416414871
  | 6, 52 => 0x14c5329d336be01404dc4389f76c1b14d740989f33cb75c6140e0b526c530799609d0655c8145a01
  | 6, 53 => 0x3d43842498
  | 7, 0 => 0x3be1f07a1e328518756f1e4275a02752a1c4cc5186cb24d03807a1a8649f8603885c27859338554a
  | 7, 1 => 0x27ccf09e274b82709e198981e8956879e2409e170e16886a1988d8c09e2207a1609c388842727220
  | 7, 2 => 0x48e2f8b838875ff67cd529c278b4d58b21f8ace248e2a8a4275659f3fa2809c2767d118582709dc0
  | 7, 3 => 0x48c27210bf6623567cf71461667c5209e348ca338c8c28aa044ba32146321450b8c4cf8c02727d34
  | 7, 4 => 0x7fce29023f1463e8f4388f23b8ea1c8e479394382aa3885c2709e3785a1a54911865114ecb28d827
  | 7, 5 => 0x29d2309c2785a4709e4609c84812244710f27dc7916442ca438124209e3214a3909c278864181223
  | 7, 6 => 0x930277842707a4b14c513558c928cb8acd866238079853dd3381249284f78b84a920cf09cef41e34
  | 7, 7 => 0x92a4c8c65409d597145194d23948e22c99f9458585c279424f71e4e490c98887993622146214ae21
  | 7, 8 => 0x68dff3f133964794910e7fe588d50e434278c0e27020495d3b0e2569019f43c38144276959f70255
  | 7, 9 => 0x9858c4ec51980273be1e93cb85665f29dc509e5e88d4a9761c078277025c4cdc096e044e4278de5a
  | 7, 10 => 0x87e1c991234e45314d8c1e4271442798e2495da5630798722498a271464a694f579dc08c4e539534
  | 7, 11 => 0x27c5109e2e09ce26a8b2529c57141e8e266994277019841d2309c5127dff994532fe159503868c27
  | 7, 12 => 0x2c92329e1c9b52e354f709e379b149444799ac4a85e6a32c9f1e662980271e41e9a62e9326899cb8
  | 7, 13 => 0x436713267085827144e299e1b27e2f2ca2e68cf56a91c70239146169be39146398e26e7005167c27
  | 7, 14 => 0x3dc278e6177866c880d509e3114d2f8d02732c27810515a1239ce6b2ca31994d591dff87e009c827
  | 7, 15 => 0x388bf4bc5109d2f69616389ff8e62170274490843d50d4bcca9b54a884523881e14c271292489216
  | 7, 16 => 0x2e262324274d27752a522708488e0466168144382a8cb94e249d89c9790b7fc1e9d4279a82770053
  | 7, 17 => 0x8d6798ad9f4395f0e12e2c9dc2842709e253c8518594a148538ac271441e354270e0f79e0a121124
  | 7, 18 => 0x2a82709c5114a4e890533c8388c22f5645114d399f0f557c271442738a7b985238d93309cf28e67a
  | 7, 19 => 0x438b28866532e652fcf58925e86a1999038a021697cd88594a48e6109c799fe7e9f59f14c7927c27
  | 7, 20 => 0x4901e09dff14e4267c2785e30a09c59ba1c14e4c09c278ba5809d9f0e1114ce8135438994272fe61
  | 7, 21 => 0xa1185695688bce286d4a09c8467cbf09c277fe619782707a6567cbf27d237c2320e28385d9f2c8cf
  | 7, 22 => 0x8b62509e5f7fd6f38a21144279c6237152309c9c09c51a150d07a7d7852b33d9f1465e362459e4d8
  | 7, 23 => 0x2fe04a24797fd119007909c27974e28c9c00799f38a888ca3152827a1e196302787631922864b8d5
  | 7, 24 => 0x14618630dea04df7c09ca368c88c2786a198c28986a3109c511e616a2ccf09e7709c3838a61a2a59
  | 7, 25 => 0x9e448ae178ae2b09ca167d337014f0e124078a10e10d210e29bce5491c7902919ae9078662a3e8e
  | 7, 26 => 0x7a7209c511e42792cdf786482ca7d1e617a5293a488427e4f4e5590782714e1e356212c8f77b453
  | 7, 27 => 0x14cf51466a870277166827e8789237144ca14e2907a3868c278ae1527c278790732a7528697a5a95
  | 7, 28 => 0x79c09a640901c72fd0e27e299202714e69354cf09c51a641e8c8f23d6360e027a60f709dc59ac51
  | 7, 29 => 0x9c519f9aa2849fa763593a9c3284a88c9fa6e3287a8e435dc8ba9a7022f14511a00514466b81027
  | 7, 30 => 0x7709c99a363d53309c3809e294ce8453c2785d0e8e4536947909cd809e678d49f3be246327d71d8c
  | 7, 31 => 0x4d0fe6485188a21a802752851a7c9c09df009e7807a2e0e05107a9e881118722e145684464b27d0d
  | 7, 32 => 0x8c1ff48e1c701ff872395a051078fe1e59f32a378de36354fe0e02709c27a392e362160e1348d827
  | 7, 33 => 0x9d0b88a214ba64a8a16329243899fa862109e2f21159a54c242d9f09dff860279c8279e4273090b
  | 7, 34 => 0xe22f1481e8c2a409cf57fe1d38a000fe328923d67ca7a8c276487967c2786e70a2a3da18c288a19
  | 7, 35 => 0x2709faa14a09d078583892c794710f8c451922174e6a714aa614d5971c794710f09ea556559354e5
  | 7, 36 => 0x2feaa1e6a909e2f48e1b2fe2e71e9d85d239869ca66164382714d0f6163809e384912348c2786669
  | 7, 37 => 0xe21697c278e216446228b22848d3441e2914d390e19f33ce298c278bc2709ce52845385a65394c2
  | 7, 38 => 0x8122429ca1144389f23585c27aae3527e353292f92c7958ccf8d4ca09ca109d0da4a397b451a2cf5
  | 7, 39 => 0x492177153b09c517b53a9a52b702784b81e09e0467d3b85cf7994bf695c08813a7001e09c27144b8
  | 7, 40 => 0x92853500842123a8923543a8067d9f09e2a96d8c41e31902ac8653a90e35892984469a9a02709cca
  | 7, 41 => 0x8927848c9c9a261865c58126132c1e67e30952ac144ca5002727d39500f2ab58b9f027892549c697
  | 7, 42 => 0x4999f62e37a125f2865f09c278a8cf88665a78278c6ae9d93344484856721450e8be178bc27354e2
  | 7, 43 => 0x324537f0518921914c84566a7526af56484078d867cc98c81ea11239214933c518722b67cd814451
  | 7, 44 => 0x702228be2b86e7a885c537a1e48cb2324274ae6e2a99f8e29209e5f09cb2994d82fe6509d0736027
  | 7, 45 => 0x492af2c85107ab109c278dc278b62b921c733e543bcca9f4387c0a1a889f8bc2709dffa6a8414eb0
  | 7, 46 => 0x5a23114ccf270270e03809e3a09c5309c9c3bd23868277fe6b09dc08a6317f1249e5598582786c51
  | 7, 47 => 0x8f5dc444e54b8271e62527e588d2618f44a2c8278c4a709c793dd0785a329dc387001e86e0487e1b
  | 7, 48 => 0x5a21c09eb414427acca129c5291cf74e42748e46a7a977024f3282709dc014985a1c84812b298e98
  | 7, 49 => 0x922259321a8645109eb54342785a1b09d4a2842732a1609e24148529962341c9f662160e0e28aea0
  | 7, 50 => 0x388272aa179967d09e219b22b1458b85a044cd9f490a17019f95d0e925f00e21e878e24ba1809c53
  | 7, 51 => 0x14c51898d809ea486a193dd3b0e2842caa3858f709d3309e298a50e9a89c4e9ff0e0273dd9f1e4bf
  | 7, 52 => 0x7fc5358c848c6310790d4ba1c07a2f212aeada2f09cbf7fc1e95d2314ccf21027908d88ee1a67d33
  | 7, 53 => 0x8acd807a9c394aa7f284128277fd1129da548e6309eaf1445367e3058c38714277fccf079e114620
  | 7, 54 => 0x5282767e5e2128809c510e20407aac212315bdc5a06401e45309d3329cca32a76a16175bd3443827
  | 7, 55 => 0x14ca162c3809eac3d4798aa17a94278a453949c048c27904bf14cb84913409d3b8c43809d348f99f
  | 7, 56 => 0x9eaa5a0e3507a049021f8e02714686884d529cef97e049ac9f41e2409e8614e2b3898c14e385a051
  | 7, 57 => 0x7fe245662429cf70781e27e2b9ac2709c2709c9f2852b9a43f71c53a41ed09c273de57931c537ab7
  | 7, 58 => 0x38a32270b27f02748e378c1c5abc538bc1e8bc9f7fd243558c09e2409cd59158c7fc27ae0cb964a7
  | 7, 59 => 0x3290e3dd0f870b2aea3f3292e94438ada25128846164848e99144278d648921c509c27ae59f8aa1c
  | 7, 60 => 0x8de4848d2b4bebc361393d59f361681e58b07a4a09e65388513fa1885eb59826e4cce2ac1c09aebb
  | 7, 61 => 0x53ce209e7d94238ad22f4ba8109d4a8942741e190794f37cc2a221c9f6568721c902a78dcf79567f
  | 7, 62 => 0x9b1924cd928f50e3f22787827aa4e22712385e21881e709e3d48c9f3d6203f2724345114e174350d
  | 7, 63 => 0x9e2067e318c216438270790da0ebd86a17864ef32851858a764a1743e953f26d09c1e4d26514a7d
  | 7, 64 => 0x1459f3d4798da868e01e1e534630535a258aa5c009c4a09e35a449fa2038360278d8a7565237c2b2
  | 7, 65 => 0x9ce209e308da878594a900514b911a205332a162111109ce2356808c236a1a2291e863d5a5af8f7
  | 7, 66 => 0x3dce266027b027414e24a1a2b884b24360467ca1868e209ce532a228b03833e347fe9d09d23afe9c
  | 7, 67 => 0x7a2fb067141e7a09e0409e6109c517c2401e4518902714e192fd9f09c519edff1e616a123209c27
  | 7, 68 => 0xb0a4b58e5f3d5c71453988c277002709c3849a6509c799e2253be4c1e697270c988e3aada2139638
  | 7, 69 => 0x3619f8be4b2ca8b870278a28b4e6611e533984cf900b2b0c4a43a7758c279659f56619a5a89631c0
  | 7, 70 => 0x661348d838b10274d1ff70229078e22102785a35a9e1741923890cf702872e268a4c38810388beae
  | 7, 71 => 0x7142767e864e4793dc272121cb183809cca14ea98dec5810a17026185ea01293414cca892b997cbf
  | 7, 72 => 0x896728b5853d427892c49dc2728624a4c27564381441e3601e33c382e0ca0e19f892c3146842701e
  | 7, 73 => 0x14d23a8e818c24b1442767c53aac2714d233d5ff4450d09c387fe244ce619005109caa09c5153d06
  | 7, 74 => 0xe1114cd9f3296309c270e21e43a2b3d51114552928517c19f85a1927e1e14534a92b139617a00ca
  | 7, 75 => 0x67ce2878d809c38a4e848992314c79a6c791442767e20ad0271466fb022e07923145a5434279ac53
  | 7, 76 => 0x9e298e11152abe85c519219f41cb82ca399f4f5a3a1638aa952a9e85e22a942748c1e8845209c38
  | 7, 77 => 0x4441e2e21c7028909e214e4b871511146c77162291cd870123146294927956624886849a42709e42
  | 7, 78 => 0x921c08da298929a2121527e1f0e0e59127d942419864809e17566b88f92f914518785187a590792e
  | 7, 79 => 0x99598888f538a8666220356213c8278a42709c278d50d8a4cb98ce51e4383d4793292e1e62e09c27
  | 7, 80 => 0x95559354efaa8b209e613563132e6bb241e858f7394cb4e6c48581e48c38a1624389c0b219f28451
  | 7, 81 => 0x8113b1468448c5241e758821697cf5500534366614879144278a9e16625f1495f436564be2f3ca92
  | 7, 82 => 0xa412309e1c27c53994bf985343799f27e58a50e54ec799a21814dffa18270e1c79e61e362887009f
  | 7, 83 => 0x7722533d237fcd86949f7fc273c853a122f0e1ff09e6a8ea4743a1667c274eca141d1107aaa7fd0e
  | 7, 84 => 0x3294ab11ff7002709d9f1467ea18e51e4c909e4e9a69b09e635263d9e01e7fe16a392e922366959f
  | 7, 85 => 0x8a038361598b89fb2e2b09eca7feb38647933c798ce2f09e2f890511e4b87019f0e09f9a54a0781e
  | 7, 86 => 0x14c514e67609ea8ada70714f7a482785e9392236882498fcc25290d09c2790e3a27c27896618c671
  | 7, 87 => 0x2fc27a65243d438356cd9915909e3209cd53562432d247c2621469e4d2b909e244381e9f6cc8ad85
  | 7, 88 => 0x9f623b38532fc538912e09c9c328f5870fc8ac4a09e7c70124a2617286399221e4915933d2b81051
  | 7, 89 => 0x86c278d5c79222409d9f8a50768c519adc74442790027388d509d0ea5e6248c1ea1aa2434bf48c79
  | 7, 90 => 0xb06aea59e79ae9f85e973882737c5109e617001e14d3a5a05337e48328278c0f74cc1e71c1e58d23
  | 7, 91 => 0x57e6509c276a9f085e87362379463209e8432ce233e8895244144849d84a5a12e96911a4a8389427
  | 7, 92 => 0x9e6598912358da541d0e0785138a7d994bf9a09c4ba1709e2509e2491e67435c5
  | 8, 0 => 0x9cefb4ed509ec9b502709e2a328271e427b4ad4b4c278d8cab24271e6c909ed2b441e09ed0b3e2a
  | 8, 1 => 0xb4e8d8f484146dbb5ed8b601eb665c09ce2b3e1bb52c9b6a8db5ad409d23b6427b4ad8b5c27b56d6
  | 8, 2 => 0xa3451a36dc09edd1e479b7289146dea4427b6c79b6e898a87932adeb7479b768daced61e451b4edc
  | 8, 3 => 0x8d8e2b52cf09e36b4617b5ede8aadfa46d2b20ca09ed4ab6d4b523609e36b6add146d1b7e8d144ca
  | 8, 4 => 0xb6ad81445109e3db46dc8f6d0b42d8b66d07fe3638a3dacedcab6b309ed4b7c51b4027b6eadab5ff
  | 8, 5 => 0xb728d1e427145c009ed2b6eb3aceadb2027272c9b228db7e2a27079b5e89272dbb62d4b265cb7ad0
  | 8, 6 => 0xb56d2b76df1e6d01e6d009ec9b26b31e63609ead8aa3d8f451ab4ca09c1e1e6d609c51ab636ab6cf
  | 8, 7 => 0x146d48f6d067e36b5ad6146ddb22c8970cab76d7892deb26adb42adb26d4b42daab6dd1463db26d2
  | 8, 8 => 0xa2451144ca2107914427b7479b56d414691146361e427a22d4b707948e8db6d9f8f63d09ec81e6c9
  | 8, 9 => 0x86ed4b782786ed809ed58d92321079b4d23b46d38d827b7ed5146d5a465c7028db7479b4c27b7ade
  | 8, 10 => 0x38827b74791e6dd1e68d32879b523db4c2709c271468db665c210518f63d09e1b86c27972de97123
  | 8, 11 => 0x212cfb46c909dff1e6d0b4e3d2728d7fe918dad18d9c07fe2ab6ed4a4636b768d8f6adb76d8b7427
  | 8, 12 => 0xb76d309e17b405132ac8a4636b5827ace8dacc79ab6adb46adb4c271e6918f6c8210271e6b3b7e36
  | 8, 13 => 0xb26d8b6ec9b568d8aa2ab5236b7ad2b6ed209ed7212c9b62c91e6c91e6d0b42d0b50278f6d9b6ad8
  | 8, 14 => 0xacc51ab6d6b5879078ef8f68db5e3dab636a4451146dbb565cb6ad614689b3c27a22dcb4a8db4ac8
  | 8, 15 => 0xb56d0ab42709e24b76b314624b42deb5a3689084b40278f4278928db7c27144278d9c01465c32a5c
  | 8, 16 => 0xb48799712314691b402767d9fb263609c5148c79b74798a99fb6523b799fb7827b6624146c8ab523
  | 8, 17 => 0xb3ed8b46d609e91a46cfb56ddb2479212d68f689b487914636212c9a36898aa8da36898f59fb42d1
  | 8, 18 => 0xb5edd09e3d1e451b7851146d4a3427b6ad91441e272dbb7c27b263db7ad309ed97fed9b223697027
  | 8, 19 => 0xb40e2b54798dacfb72cfb52ad702d8ab6c98d8518aaad70027a45c0212dca36d8b62d4a26adb76ad
  | 8, 20 => 0xa26d109edf85c271e6d385e3db5ad214479b26d11e6c9b42d3972d0b42cf1e68da342709ec9b6edb
  | 8, 21 => 0xa26d7b5ed009ed027084b52ddacc51b6aadb5c79b4c27b5e8914484b52c8b52dfab42785eadb56da
  | 8, 22 => 0x9cefb49c01e6dda36d93bec9146d0b24ef8aaadb72d78f47909c27a2123a20518dadca22dcab427
  | 8, 23 => 0x89224ace8da3624b5827b3c27acedfb66dd09ccab268db407970289b7edab7e3d702b309c7907adb
  | 8, 24 => 0x291a2691b2479b7ad909d9f8a8cab759fb4451acd9fb3ed914691b20271e624
  | 9, 0 => 0x84328ca32884210841e4ca210ca328ca2108421084328ca328ca328ca210791e479
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 5 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 6 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 7 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 8 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 9 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 10 => checkCutEntry dom_29 roots_29 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 9 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 224 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_224 : ∀ i, 224 ≤ i → i < 240 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_240 : ∀ i, 240 ≤ i → i < 256 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_256 : ∀ i, 256 ≤ i → i < 272 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_272 : ∀ i, 272 ≤ i → i < 288 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_288 : ∀ i, 288 ≤ i → i < 296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 296 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288)))))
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
private theorem z6_640 : ∀ i, 640 ≤ i → i < 656 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_656 : ∀ i, 656 ≤ i → i < 672 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_672 : ∀ i, 672 ≤ i → i < 688 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_688 : ∀ i, 688 ≤ i → i < 704 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_704 : ∀ i, 704 ≤ i → i < 720 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_720 : ∀ i, 720 ≤ i → i < 736 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_736 : ∀ i, 736 ≤ i → i < 752 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_752 : ∀ i, 752 ≤ i → i < 765 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 752 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 765 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split z6_720 (range_split z6_736 z6_752))))))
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
private theorem z7_656 : ∀ i, 656 ≤ i → i < 671 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 656 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 671 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 z7_432) (range_split z7_448 (range_split z7_464 z7_480)))) (range_split (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))) (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))))))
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
private theorem z8_176 : ∀ i, 176 ≤ i → i < 180 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 176 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 180 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (12610251670241163063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [12, 8]⟩, ⟨.and, [13, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129353__k11_aux

theorem PEqualNP.Outside.V_meta_129353__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610251670241163063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12610251670241163063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129353__k11_aux.upper, PEqualNP.Outside.V_meta_129353__k11_aux.lower⟩
