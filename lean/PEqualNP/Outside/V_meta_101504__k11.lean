import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101504__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_78 : Nat := 0x55550000000000005555
def goal_78 : Nat := 0xffc0ffc0ffc0ffc0c000c000c000c000ffc0ffc0ffc0ffc0c000c000c000c000
def roots_78 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ffff000000000000ffffffffffffff00ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffffc0ffffffc0c000c000c000c000ffffffc0ffffffc0c000c000c000c000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_109 : Nat := 0x3333000033330000333300003333
def goal_109 : Nat := 0xffffffffff00ff00a000a00000000000ffffffffff00ff00a000a00000000000
def roots_109 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0ffff000000000000ffffffffffffc0c0ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0c000c000c000c000ffffffffffc0ffc0c000c000c000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffffc0ffc0e000e000c000c000ffffffffffc0ffc0e000e000c000c000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffff00ffffa00000000000ffffffffffffff00ffffa00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffffc0ffffc000c000c000ffffffffffffffc0ffffc000c000c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffffc0ffffe000c000c000ffffffffffffffc0ffffe000c000c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

namespace S_78
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 64, 66, 66, 68, 68]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 72, 70, 74, 70, 76]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72610822360648]
def xsM : List Nat := roots_78.map (· &&& dom_78)
def goalM : Nat := goal_78 &&& dom_78
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3d96df3c
  | 4, 0 => 0xb8cb76a6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000050508888000000000000888954000000000000015402020000000000000202055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 79 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_78 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_78 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_78 == dom_78) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_78 goalM u ys) : RunD dom_78 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_78 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_78 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_78 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_78 roots_78 goal_78 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_78 goal_78 := by
    have h0 : isConstB dom_78 goal_78 = false := by decide +kernel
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

end S_78

theorem low_78 : Lower dom_78 roots_78 goal_78 5 := S_78.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000100010001000100, 64, 72)] (by decide +kernel) (by decide +kernel) low_112

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x555500000000000055550000, 64, 80)] (by decide +kernel) (by decide +kernel) low_78

namespace S_109
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (32, 96), (33, 97), (36, 100), (37, 45), (37, 101), (40, 104), (41, 45), (41, 105), (44, 45), (44, 108), (64, 72), (64, 96), (65, 73), (65, 97), (68, 76), (68, 100), (69, 77), (69, 101)]
def r1sG : List Nat := [8, 9, 12, 13, 13, 32, 33, 36, 37, 37, 40, 41, 41, 44, 44, 64, 64, 65, 65, 68, 68, 69, 69]
def r2sG : List Nat := [72, 73, 76, 45, 77, 96, 97, 100, 45, 101, 104, 45, 105, 45, 108, 72, 96, 73, 97, 76, 100, 77, 101]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [75922760622152, 76025437177952]
def xsM : List Nat := roots_109.map (· &&& dom_109)
def goalM : Nat := goal_109 &&& dom_109
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa846655c
  | 5, 0 => 0xce061594
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c2222000022220000222200002222cccc000000000000cccc000000033000000330000003300000033008080000080800000808000008083333000033330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 110 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_109 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_109 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_109 == dom_109) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_109 goalM u ys) : RunD dom_109 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_109 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_109 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_109 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_109 roots_109 goal_109 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_109 goal_109 := by
    have h0 : isConstB dom_109 goal_109 = false := by decide +kernel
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

end S_109

theorem low_109 : Lower dom_109 roots_109 goal_109 6 := S_109.noCircuit

theorem low_118 : Lower dom_118 roots_118 goal_118 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x440044004400440044004400440044, 68, 70), (0x500050005000500050005000500050, 66, 70)] (by decide +kernel) (by decide +kernel) low_112

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

namespace S_111
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 45), (13, 77), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 104), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (44, 45), (44, 46), (44, 108), (64, 72), (64, 96), (65, 73), (65, 97), (66, 70), (66, 74), (66, 98), (67, 71), (67, 75), (67, 99), (68, 70), (68, 76), (68, 100), (69, 71), (69, 77), (69, 101)]
def r1sG : List Nat := [6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 32, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 44, 44, 44, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69]
def r2sG : List Nat := [14, 70, 15, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 45, 77, 96, 97, 98, 99, 100, 45, 101, 46, 102, 47, 103, 104, 45, 105, 46, 106, 47, 107, 45, 46, 108, 72, 96, 73, 97, 70, 74, 98, 71, 75, 99, 70, 76, 100, 71, 77, 101]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [75922795793992, 73835505147974, 73852183726176, 72748811379016]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xa3f1d6575aa6019c2c92a7901a971b4c
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f0f00000f0f00000f0f000ff000000ff000000ff000000ffffff000000000000ffff00000000ff000000ff000000ff000000ff00cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa0f0f00000f0f00000f0f00000f0fffff0000ffff0000000000000000
  | 0, 1 => 0xffff0000ffffffff0000ffff0000aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x9547326547380657326065432106
  | 7, 0, 0 => 0x5473206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00e03f87c0fffff003ff800f0000fffff80000000ffc007ff003f01e3c603cfe38c19b35732c03ff1fc0783f0ffff000000000
  | 0, 1 => 0xfffffffffffff19b35732c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc90eabf87d4fb6da002af800a924afffffa0004925ffd507ff527f05e3c617cfe38c39b35732c036f1540782b0ffff956afcaba
  | 0, 1 => 0x6a9503545ffffbdfbffbbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 1
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x35d4fe5d
  | 6, 0 => 0xc522ccacb1606fc2b0028674a8489e0a9fe18c578db902a28166842f6bd4974139d473da
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x19991
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 76), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (20, 52), (20, 84), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (44, 45), (44, 60), (44, 108), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101)]
def r1sG : List Nat := [8, 9, 12, 13, 13, 16, 16, 17, 17, 20, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 32, 33, 33, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 44, 44, 44, 64, 64, 64, 65, 65, 65, 68, 68, 68, 69, 69, 69]
def r2sG : List Nat := [72, 73, 76, 45, 77, 48, 80, 49, 81, 52, 84, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 96, 49, 97, 52, 100, 45, 53, 101, 56, 104, 45, 57, 105, 45, 60, 108, 72, 80, 96, 73, 81, 97, 76, 84, 100, 77, 85, 101]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [40773288480816, 76043019706440, 76025707376736, 75991548964944, 40807648217133, 45188515190064, 48499934712112]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x8ad963126a98d7344812b41b
  | 6, 0 => 0xce189fc0ab927ca7606071c45ee3a7ef
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc80808080808080800000000333333330000000033333333cccccccccccccccc00000000000000000000000000000003333333333333333cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc020202020202020202020202020202020
  | 0, 1 => 0x30303030303030303030303030303030ccccccccccccccccc0c0c0c0c0c0c0c22222222222222222222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x321755210655432105
  | 6, 0, 0 => 0x21a86564321a8603210553219856
  | 7, 0, 0 => 0x321a856
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff00e0606063ffc0001ffffffff0000000000003fffffffff000ffff8000000000001fffe0000ff007f807f800038181818
  | 0, 1 => 0x3f0383e1e1e1cfffe0f87878738e073999999a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffb6f575757db6c000155557fff929555555c001b5aaaaaa8924ffffaaaaa1249252bfffe0249ff207f807f800938181818
  | 0, 1 => 0x3f0393e1e1e1cffff6fd7d7d7f8e0f3999999a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xac80981f
  | 5, 0 => 0xec3b9e1b9d89994794684d0c72925931564c645728ea9ddf27e37cc41815b1b20f7abb98
  | 6, 0 => 0xd61221bdc3e03a50b31c75fe8c6a666b8b6345503d85d3a8328aca9e159f1e9e13568186
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x300404000100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x14989
  | 6, 0 => 0x3dc5d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_109 roots_109 6 s ws hint
  | 2 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (16, 48), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (64, 96), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 16, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 64, 64, 64, 66, 66, 66, 66, 68, 68, 68, 68]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 48, 80, 50, 82, 52, 84, 30, 54, 86, 56, 88, 30, 58, 90, 30, 60, 92, 48, 96, 50, 98, 52, 100, 46, 54, 102, 56, 104, 46, 58, 106, 46, 60, 108, 72, 80, 96, 70, 74, 82, 98, 70, 76, 84, 100]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [72662900551760, 72731681769542, 72748596998240, 72679806619722, 48499884446256, 72680145956944, 72748794536008, 72731350544480, 72662693859398, 72662962298950]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 6
  | 6 => 21
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd0616469b6832713a6962eab5c9ff3bc4cb2fb5433486530
  | 6, 0 => 0xe9573059d0616469bc4450c19c410ec29723e79b8262d16c767e31127275d9045de9309555be0dc44c19e6b84900c2cb2f2285752cc3c1982669a1e0260603dc233de51b1635a5140794ed70062913b103b9f89f
  | 7, 0 => 0xfb022fcec9dcc0d1c4b9451a9f0900429c410ec277c76deb635d6ed14900c2cb3b20f4e134e3af23297cd64f17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a00015554000155540001555400015556aaaaaaaaaaaaaaa800000000000000000000000000000005555555555555555aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402020202020202020202020202020202000000000555555550000000055555555
  | 0, 1 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa0155555555540154015555555554015402aaaa2222aaaa2222aaaa2222aaaa22211111111111111111111111111111111a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a11111111111111111111111111111111002a802a802a802a802a802a802a802ad5555555000000005555555500000000
  | 0, 2 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa0155555555111111115555555511111112aaaaaaaaaaaaaaaa82828282828282855555555555555554040404040404040aaaaaaaaaaaaaaaaaaaaaaaa0000000155555555010101015555555501010102aaaaaaaaaaaaaaaa22222222222222205050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x881882a440c295220623aa029315502398aa4188205
  | 6, 0, 0 => 0x2061495408104c550206239546b52405640c51095888188256220625a98881ad496189500159037882567206209588812d466434620958881896c622062585902504c56
  | 6, 0, 1 => 0x1031502560110310566818825602062095648188256
  | 7, 0, 0 => 0x1035a925602062540ac440c4b515d037896a2b800818825500c4b500ac8b8c4b515c0440c4b53590312d4579a0625a8ae040c4a0959031556a2b810312d456
  | 8, 0, 0 => 0x10312d456
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffe3fff1ffcfffffff00007fffe0000000000001ffffffffff0000000ffff80001fe00ff007c00001c000e003ffe0000ffffff
  | 0, 1 => 0xffffe00ff007c001ffffff007c0f039ccffff9bf0fc633e319e4f01c1f0e0f8630f039cc1ce61bffe01ff00ff83001ffff000000
  | 0, 2 => 0x1fe00fffffc0f1ffff1ce61bfffc1f0e0f863ffe01c000e003fffffff000000001ffff00e003ffe39cc1ce61b0fe3e0f1f079c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeefb63fdb1fd4bbb6d6a00007ffff252a929556000dad56d6aa94449295ffff80223fe40ff207d11049c024e02b7760000b6b57f
  | 0, 1 => 0xfffff6affb57faabffffff6afd5f4fbddffffbbe0f8633c319c4f11c9f0e4f86b1f079cc3ce63bddc01bf00df82889ffff494a80
  | 0, 2 => 0x667fed5fffffd9f9ffff7deebbfffedfaf6fd7ffff6deab6f57ffffffffdbdfd6999ffff6deaabfff7deebef77f0ee360f1b0794
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 24 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 24 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 24 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 24 then wireAt i else 0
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
  | 5 => 15
  | 6 => 39
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd96531d9cf3184ebca06f55f9c410ec29333cc018fe0a6f788757fdd8262d16c767e31127275d90458979bae35bab07533ba845d275976631c191a85
  | 6, 0 => 0xfb022fcef29f43afd5de26c6cf097fc5c9dcc0d1bcd9f177b440a0ffaffe837ba83d884ca05686409f9ab879988d61158eac80a88870eb76870511b777c76deb721a0e6b64bb3f045e051e6d59c88df7520e2b325204903b4f1910f24d2160bd47d0e34d3632302c2e3c06b329bc4947297cd64f2616285c1fd30ae5194e519614e06d2411eec1c60f9e98f90bd32a6308e7202204f3b3ee0114de3f
  | 7, 0 => 0xdd5a9d66a6db65159eb586be91edaff86b3ea21160b05f565f44859744996c48407e18382faee1db2ebb9d352cdfff61183a16db112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x100000841050000400016008240102802020000e008280000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x532450134023210
  | 6, 0 => 0x20223000695471a00903004949827006
  | 6, 1 => 0x9330003
  | 7, 0 => 0xa9779000706929
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 4 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 5 => checkCutEntry dom_94 roots_94 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 21 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 21 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (32, 96), (33, 49), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 45), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 76), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101)]
def r1sG : List Nat := [6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 13, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 34, 34, 35, 35, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 44, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69]
def r2sG : List Nat := [14, 70, 15, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 45, 77, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 48, 96, 49, 97, 50, 98, 51, 99, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 45, 46, 60, 108, 72, 80, 96, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 76, 84, 100, 71, 77, 85, 101]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [75965574039622, 47396094496816, 47404007960621, 73852619939912, 76034545174598, 41877095141680, 73783969329232, 28682920347918, 76025606582880, 73835505147974, 73852183726176, 75991515279952, 45188481438256, 73856748892256, 73792576041040, 73835173916769, 73852353131616, 47447632398350, 73783629992008, 72662710700358, 73714911563848]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 92
  | 7 => 515
  | 8 => 376
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf926575d844739656e87a6ce
  | 6, 0 => 0xb278fbffa886d0e7a37633b1a2363c5c9ad5ea26994affca96d0458990cdb7938fb95313861802ab7fdcf83f7c7b654d7417333873dd4173736e1bd3722a53d170b64709707ccf2d6f30488c6da94caa6aee258466cc2bb063b7219262212e68600beb1f5a721a7856b462a4555ff2465378ffda533b6f2c522f59bf51b926934fcc1d144df186784da1b00b4a219f00479dd110453457d84170843740a5fb9b3ff530653cbacf293cb330993ca803853bf38b7938fccd12389e56002d469647292a12a528ec7d1927b79ab024a85cc02009f1171eb66e511aeab41f19ed020917f6bf5a11f1ff9610da272c0ea950850e12d03509957239052b218801916a9b
  | 6, 1 => 0xfe614312fa8213b1f82022ddf066bc90ed6a8e71ebcbcf81e876e6f2e41ccdc4dffc6899df4548b4dcadae41d6ef1f1fd51d52b4d2b14bd8d206b9f3d12d4ba0d12a4ff6ca75b589c9c592fbc73824dec59694abc3a55e9cc2de0bb0c2017ecec14b14a2b96108cfb83dcb28b3fff7e1
  | 7, 0 => 0x1e40eba91cfaceec1bf0ceec1bb37d8c1baa94c31b995e601b594fd71b072cbb19fed26a191b9f8b1885cd54187aa23a1823ad1117bbf6e5173fb09715c9631715bd1ec4157a293414bc4ede14742edb142c76a413feeb2a1361064e13608136132f3bae131ee00712456c1d11bc74d311b8257d10d0e74110820ec2106f59aa101329a210048b0e0e3a65150e150fb00df55ab60c902a490aec1de60a8a9ccb0a35e04f0a11968d09e8b8d708c5f60d089a90f10891d3ec087b508f06d022140679547205d3c34605856809054191a104cf7e76045d6a670453a716044cc76403037fac02f3ef2a02b5072001db182601cc892a0173efe30162624000a77701
  | 7, 1 => 0x3e0eeced3cf23fa03bcbb1963bac22e33b38293d3a14a5ed38dddf4337ccf38236c2c610367181b036269e4a3613f78234dbcbf6347ab70e33aaa6273375498132c06a06328181fc323c2d9e31554b2230fc9c9530c1874830298b25300a61342fa77c282fa12ac32ea2529b2e8cb5ee2e1cd4c82d46e0c92d0d35552d054bb12ce16d0d2cc663a72c8f927f2c8ed7c32bba257a2b6bd6b12a84f4352a23f4e029e34875293bf0c229118cb728e734462831dca6282aaa3b27daf619274327e3272ca486265d76572634f4c4260419142525f79c252081eb23daaaca23a94f692378220f233d998e2304fb0d229214d421146e2c2014f6c61f58caf81ef403fe
  | 7, 2 => 0x59e74cbe58d5cd765843081a5830b5a357b3b768578f333a573d22f1570ec13856cf2e8f5682f50d563d0efb563011c7556ef3b354e2d8f754c5c3a154ac1808548d3dda5473a4ae541e9fcf5171bdfd5127d96850ce9b0e4f9b58fd4edadf1c4ec64ed34db7fa7f4da34dc14d974eeb4bfae40b4bf834c04b4903c74b17522e4aa167104a77870c48471d1647c39e7f47c2e0ae47b536f447a1cc1a4776b23b472c79c246dbfe324642f66b45a8854c452a8d1e44b37bcb4410d9a1434e2aa442d04324428bfec1428814b94234e4024208802a41ff797741ee1c4e417fc094407773e14073459e405d4138400fc7a63fc5c2233fbea8f13e7a741d3e724307
  | 7, 3 => 0x78c3b678789f8271770b5dba7708dc6a76e2099a767f722f762ce7f975cbffee755d61e371d4fb06713c407e708c04e0706632c370607915703d20ac7001a38a6e0f47026dd17aba6d9f73646cf2899a6cb6ebe16bc0cd6e6baf74966b3c4b4b6b12ba756acca3e36a58b33e69fa57be6937a9b768825ff8683535fc67f50e076782860067479495673ef01567130765669967ef6674f27665da727365b647216566451d6533a78264f409c664e4a61b6403b6576368653461b2090b61b207b26181971b60690db55fa49b895f97c6c95f57bf115ee5f0345e3388f15e0d79de5dca229c5d557ca95d4a518f5d1b37b95c34b5515a9addfb5a7d058d5a1bbdbb
  | 7, 4 => 0x9b0d9c679b0cbe509a9905989a018e799871d748983f724e9834e55596c8486896c5f82596416d529614b6ed950961959258c1369210642891d10b01912e894790faa97290e847ba90864efd90243caa8fd751e68ef135108edb91a18ec594d28ec39d978e8f709d8da333cb8cd964bb8cccd5118c4661908ab0e49f89f3052f89b5f81088856b3a880cee86875bae168681511885553dd6852758b6851e1c9a84a63bd98395fa12834dc40281e9e95c81c1eef580ea6735809451947fcfd85c7f570ff07f43c67b7f1a61ac7ebd748f7e69d7817e0913087d2fe58a7d0d2faf7c06d0a07bbd82d77b3cfa317ac0487e7a5ea19079f31e187923b56e78eeca5b
  | 7, 5 => 0xbbd7c7acbbc40b66bbb2d512bba7e2a8bba4b099bb05fcc3bafc974ebace1b3bba9baf43b9be1247b9279b05b8c6f41fb875425cb846c6edb8327a40b7c8b347b7b5fe2fb77241e9b6a0808bb57cd63cb55bb435b4b41887b48743cdb471f2e3b34e3acdb30ac071b2ab907ab1a4cd32aff5525caf750a15aeb1f0d4ae400bd3adf88a58adbefb81acc4bd5cac1622fbaaf7b587aaca58e6aa69395ba9e134e3a9db4af4a92d2baba884c648a7d8b92da77c3381a681b707a641fffca5ecd2b1a5ae07a4a54ccb3fa5277123a497090fa44775c2a4375f37a2c013dda26cdf269f3403d49ef1b5419e5a14da9e4b06549d67084a9d12b76f9c8707669be78a53
  | 7, 6 => 0xdcd5e1dddc44bed7db620d20dad3b4f7dabe21efda89dfb6da72ed59d9c529f5d9adeb45d94d033ad8de652fd82b1f97d8124109d7a4e8f7d72631afd698ab1fd5b7f70fd52afe11d44bf036d40d082cd34b7e3fd3462c4fd28a48fcd16d7dc2d15ac8aad144a0a0d0f9b3c2d0a2f2ecd07c3b97d0743fe4cf8fac33cf38cdaacf007eb0ced644e2cd7b9949cc9c318dcb761153cb214f4fcb03894cca4314b5c9f7080bc945605bc813aa97c716a2d2c67f23bdc56630fac5330afec5032ca6c4273835c42598aac3aba13ac3377371c0979772bf83f7c1be86551cbe5b156abe5ac951be32d5b9bdfd3ea6bd635636bd56e148bc464da1bc21c0afbbd88bbf
  | 7, 7 => 0xfe0093cffd3f3366fd022995fc792c06fc23983dfc160255fa5a9c4cf9c94e43f9573119f8dfb671f8b68fc1f88a64e1f874c9fbf7ae3510f7481018f7470b40f71b6b13f6fc0241f60933aef55daa45f4959a9af48dc47df4694b06f40e2feef3e56980f222443af1df7265f05a6807edb1d2a7ed2e5410ec546516ec1a55b1eb59dbd0eb477ce2eaec18d4ea72fa38ea5587dbe9df6642e9d2a346e8a85c02e8773174e85ca14de7d97a98e670b23be65dfd23e5e03d15e5abbc3ae5840e29e580e850e485ba91e441dd62e4281d62e403b329e3e02e5be35afae6e329c42fe303b1d1e1e899f6dfdd4bbcdee297f6dea08034de50faa1dd5f9754dcdc3dec
  | 7, 8 => 0xffb18372ff0e5f39fe8e9fb3
  | 8, 0 => 0x36703943360b263135d77e8e34fd8f9434ee810e3415ef49333debc0331bd8e231b11721316461b02ecb0af82de250752d9c2f0a2cfa0dc62bacdc4f2b61d0852b1fd48528e43b1e28e371b9278bc27426c7b764263c19f42603f20d25eb3ab6257f0c5b25050bbd24582c8422643afd20e98c7920d53b2f20d44a152073dbac1ebe6d631d6cc1251cf51ab41c92f1f71c4397801bf02e491bcad3701a69146e1a19358c1a18ad0219056fde17beeb921634e8be15ecdf7b14e4c63813e03d4013b0aa6912034bf41134d98b10cf47f7100673930ea43b7c0dac57240cd062b30c6f7aa80c00dc9d0a1fa6d6072f7f9a0703f3cf04e2615e039fa6b501701e9d
  | 8, 1 => 0x65a3f96a641f140363e72fb76256236e61da8d7c61c4ca0961437d3a60de9ed75fe8db155e76f40d5e10b92b5d220a4f5d16d8ca5cf92bd15ccd19515c5e68305c09abb45b104e755b0a368f5abc8ed05a659f515a4f1bf45a3189ca58afec95582b812f56bc14ea5627727b53ad0ab152f4ce4052c7434052877815527b426652564fcc51b693ab4fd860234ef8d9b44ed5f4fa4d5b0f1f4b9d19a84b7de220485d3356479eb2bf479b573f4729fcca454ab35b451c491b4210a9cf416b83fa4129e34b40cb005240bb73743fa2db913ee651823ea9d6383e8e344a3e70b6583e01a1153d4090303b20111c39a40a0838b59803379bce513758d8c136703f89
  | 8, 2 => 0x8a31c07588d988be887fc317873a7812869920c38679d8ee863e8dca85d3cf878494356b84554d618379858d8335bccb82912c5381fd568a80761e007f1aac2e7e439ce07e29b6107dc3de7e7dbe67387cc55b347bc5fc4b7b6994847b4f81ea7ae5581c7a915ed17a4a86af79fe75a0796de2c77824a817781bbe88781b5a2d77a9b5ef7761408c771805597656ba3b7646b1b375f5044775ae762f7432ac4a73e2a59b73d65445739aba4d737fb8a672e839917014b70e701382ee6f96aa0c6ece9a516e9f6f316ddf9bf86ddf391b6dc9ac696d7021b16aef6af06aad1ab56990f250698745fb6810f87c67fe4364679d2e7c66a00faf6633c4bb66337e2b
  | 8, 3 => 0xb1b9b89cb1aaa775b1969067b12b8a76b0ba412eb0a24d24af3dcd76af29480eaf1e1cf4ae5f719fad512624ac857047aba938e9aaab0016aa048108a90a9eb1a8f285a3a6b6a45ca69ea38aa4dddfcfa2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9d7dd3be9d4346a79d1ccf2c9b2729919abe4f199a24df759a1ae87b99f35381999769e499563c299953801d9856c76d9838f144980b9786973ed5bb971b78fa9579d74f95244d0694a40e89948b205493ef512a92c712f7924c0e4492251e76913ca0a890bb5efa906cc8fd9016997d8f76f72b8e158a828d9f7cfb8d1ef3018ca426748bf8ef468b313f378ab1aaa88a59084f
  | 8, 4 => 0xdeea97d0ded08536de1a2cf5dd836026dd2676c2dcdb46dbdc73032bdbfc84aadb9cc1d4db6181a4d9997548d92f797bd909a4cbd8233b4ed76b586dd7575791d744e4e4d64c5e49d513ef94d4f48d21d395ba5ad303e22ad2ef3c3dd1300d07cf7e006acd6a2309cd1adb1fcbeb459bcb9ed109cb10881bcaa8a944ca4e20e1c963e4c0c95ae30ec949d226c93813c2c78ef939c6160ec4c4c3a943c3a8c66bc397ce49c2797b39c24a4dcbc2054b3fc1d0a481c1162fb5c01f313fbf45b7d7be9151c1bceb6dddbcd86f7ebcb08eaabc99bf6dba7e2584b7f3667ab7304f88b6e81122b6b87180b63c66bbb521d7e2b4e46663b2eae545b2aee19fb23cd91a
  | 8, 5 => 0xfeb4916afea82cddfe9888c1fe1aa226fd6648a9fcfd74c7fc53be82fc519ce6fbd7cab9fba678c4fb8c9ad2fb615ed6fa7fc083fa46cffdfa3b72c5f855826cf7705476f5fca222f5d284e5f4d26aa8f498f3c6f43ab31cf3af6996f2d80fa1f1551f9cf0af7675f062e301ef463ff4eee682d4ee573222ee4e9137ee18f3a5edc89cd9ece089b5eb6e52dfe92179cde81538b7e7489cb8e65117a9e605e7c2e548998ee5439b84e4ee52bee3e7eb29e3db6be9e25122e0e231d891e1e9a166e19a597ce144e1cadffc3c88dff6d8e6dfdbee33df80c0bcdf3590d5df333469
  | 9, 0 => 0xf7e6f7f4f1b3c92fe2409462ddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eac905a35aa83b7fa904481bd85e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe41b37b02519d9378514675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff06b831c80542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ccccccccccccccccccccccccccccccccf0f0e0e0c0c0c0c0f0f0e0e0c0c0c0c00000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0c0c0c0c0e0e0e0e0c0c0c0c0
  | 0, 1 => 0x33333333333333333333333333333333ffffeeeeffffeeeeffffeeeeffffeeeef0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffffffffff0000000000000000ffffeeeeccccccccffffeeeeccccccccf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a00000ffff0000ffff0000ffff0000ffffff00ff0000ff00ffff00ff0000ff00ffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ff00ff00ff00ff00ffffffeaeac0c0c0c0ffffeaeac0c0c0c0ff00ff00ff00ff00ee00ee00ee00ee00ffffffff00000000ffffaaaa00000000
  | 0, 3 => 0xeeeeeeee00000000eeeeeeee000000000000000033333333000000003333333300000000ffffffff00000000ffffffff1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1fffffffff000000000000000000000000ffffffffccccccccffffffffccccccccf0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 4 => 0xf0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffff00ff00ff00ff00ff00ff00eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeef0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffffffffffffffff0f0a0a0f0f0a0a0000000000000000000000000ffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffcccccccceeeeeeeecccccccc
  | 0, 5 => 0x333333331111111133333333ffffffffffffff00ffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffffffffeeeeeeeeeeeeeeeefffff0f0fffff0f0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaaaaaaaaaaeeffeeffcccccccceeffeeffccccccccffffffffcccccccccccccccccccccccc
  | 0, 6 => 0xefefefefccccccccefefefefccccccccffffaaaaffffaaaaf0f0a0a0f0f0a0a000001111333333330000111133333333ffffffffc0c0c0c0eaeaeaeac0c0c0c0ffffffffffffff00ffff0000ffff0000f0f0f0f0e0e0e0e0e0e0e0e0e0e0e0e0ffffffff00000000fffff0f000000000ff00ff00ff00ff00f000f000f000f000
  | 0, 7 => 0xffffffff0000000000000000ffffffffffff0000ffff0000ffff000000000000fffff000fffff000fffff000fffff000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fffffffffe0e0e0e0e0e0e0e0e0e0e0e0ffffaaaaffffaaaaffffaaaaffffaaaafffff0f0fffff0f0aaaaa0a0aaaaa0a0ff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 8 => 0xfffffafafffffafaaaaaaaaaaaaaaaaa00000000000000005555555555555555afafafafafafafafafafafafafafafafcfcfcfcfcccccccccfcfcfcfccccccccffffffffeeeeeeeeeeeeeeeeeeeeeeeeffffaaaa00000000ffffaaaa00000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
  | 0, 9 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaafffffffffffffffff0f0f0f0f0f0f0f0ccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffff00ff00ff00ff00ff00ff00ff00ff000000000000000000cccccccccccccccccc88cc88cc88cc88f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 0, 10 => 0xffffffffff00ff000000000000000000fffffffff0f0f0f00000000000000000aaaaaaaaffffffffaaaaaaaaffffffffffffffffff00ff00ffffffff00000000ffffffaaffffffaaaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa00
  | 0, 11 => 0xffffff00ffffff00ffff0000ffff0000f0f0f0f0f0f0f0f0f000f000f000f00000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0fffff0000ffffff00ffff0000ffffff00ccccccccccccccccdddddddddddddddd0000000000000000f0f0f0f0f0f0f0f0ee00ee00ee00ee00ee00ee00ee00ee00
  | 0, 12 => 0xfffffffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f000000000c0c0c0c0c0c0c0c0ccccccccccccccccfffffffff0f0f0f0fffffffff0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ffffffffffffffffffffaaaaffffaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaa
  | 0, 13 => 0xfffff0f0fffff0f00000000000000000ffff0000ffff0000ffff5555ffff5555ffffffffffffffffcccccccccccccccc33333030333330303333303033333030cfcfcfcfcfcfcfcfccccccccccccccccffccffccffccffcccccccccccccccccc00005555000055550000555500005555f0f0f0f0f0f0f0f0ffffffffffffffff
  | 0, 14 => 0xffffffffeeeeeeeeaaaaaaaaaaaaaaaaff00aa00ff00aa00ff00aa00ff00aa00fffffffffafafafaaaaaaaaaaaaaaaaa000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffffffffffffffffffffaaaa00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 0, 15 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0000000000000000000055550000555511111111111111111111111111111111ffffffff00000000f0f0f0f00000000000001111000011110000111100001111ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 0 => 0xcccccccccccccccccc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0aaffaaffaaffaaffaaffaaffaaffaaffcccccfcfcccccfcfcccccfcfcccccfcfffffffffc0c0c0c0c0c0c0c0c0c0c0c0ffffffaaffffffaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaffaaffaaffaaff30303030303030303030303030303030
  | 1, 1 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbafafafafafafafafaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffff00ffffff00ffffff00ffffff000000000000ff00ff00ff00ff00ff00ffffffe0e0ffffe0e0ffffe0e0ffffe0e0
  | 1, 2 => 0xeeeeeeeeeeeeeeeeafafafafaaaaaaaaafafafafaaaaaaaaffffffffffffffffff00aa00ff00aa00ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f00000000000000000ffffffffeeeeeeeeffffffffeeeeeeeeaaffaaff00000000aaffaaff00000000
  | 1, 3 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff00000000aaaaaaaa00000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f00c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0ccccccccccccccccccffccffccffccfffffffafafffffafaffffaaaaffffaaaaf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 1, 4 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffaaaaaaaaffffffffffffffffeeeeeeee00000000fffff0f0fffff0f0fffff0f0fffff0f0ffffff00ffffff00ffffaa00ffffaa00afafafaf00000000afafafaf0000000033333333333333333300330033003300ffffff00ffffff000000000000000000
  | 1, 5 => 0xf0f0f0f000000000f0f0f0fffffffffff00ff00aaaaaaaaaa00aa00ffffffffffffffffffffeeeeffffeeeeffffffffccccccccaaaaaaaa88888888fffffff0fffffff0f0f0f0f0f0f0f0f0aaffaaffaaaaaaaaaaffaaffaaaaaaaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c
  | 1, 6 => 0xccffccffccccccccccffccffccccccccccccccccc0c0c0c0c0c0c0c0c0c0c0c0fffffffffffffffff0f0f0f000000000cccccccccfcfcfcfcccccccccfcfcfcfff00ff00ff00ff00fa00fa00fa00fa00fffffffff0f0f0f0aaaaaaaaa0a0a0a0fffffffffffffffffffff0f0fffff0f0ffff0000ffff0000ffff0000ffffffff
  | 1, 7 => 0xff000000ff0000ffff0000ffffff0fff0fff00ff00ff0fff0fff00ff00ffffffffffccffcccccccccccccccccccccccccccccccccccfcfcfcfcfcfcfcff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a00000000000ff00ff00000000ffffffffaaaaaaaafafafafaaaaaaaaafafafafaffffee00ffffee00ffffee00ffffee00
  | 1, 8 => 0xff00ff00ff00ff00ff0fff0fff0fff0fffffffffffff0000ffffffffffff0000aaaaaaaaffffffffaaaaaaaaaaaaaaaaaa00aa00ff00ff00aa00aa00ff00ff00ffffffccffffffccccccccccccccccccfffffffffffffffff000f000f000f000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00
  | 1, 9 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffccccffffccccffffccccffffccccffffffffffffffffff00ff0000000000ffffffffcccccccc0000000000000000f0fff0fff0f0f0f0f0fff0fff0f0f0f00000000000000000ffffaaaaffffaaaafffffffffffffffffafafafafafafafaffffff00ffffff00aaaaaa00aaaaaa00
  | 1, 10 => 0x1111111111111111ffffffffe0e0e0e0ffffffffe0e0e0e000000000333333333333333333333333ffffffffffffffffee00ee00ee00ee00aaaaaaaaaaaaaaaaafafafafafafafaffffffffffff0fff0fffffffffff0fff00000000000ff00ff0000000000ff00ffffffffffffffffffe0e0e0e0e0e0e0e0
  | 1, 11 => 0xff00ff00ff00ff00f000f000f000f00f0f0f0f000000000f0f0f0f00000000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ccccccccccccccccc8c8c8c8c8c8c8c80000ffff0000ffff0000ffff00000000
  | 1, 12 => 0xfffffafafffffafafffffafafffffafafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffff0000ffff0000ffffffffffffffffffffffccffffffccffffffccffffffccccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffffffccffccffccffccffccffccffccffccffff0000ffff0000ffff0000aaaa0000
  | 1, 13 => 0xffffffff0000000000000000ffffffffffffccccffffffffffffcccc0000000000000000333333333333333300ff00ff0000000000ff00ff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffffffffffccffccffffffffffccffcc00ff00ff00ff00ff0000000000000000
  | 1, 14 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00fffffffff000f000fffffffff000f000ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000ff
  | 1, 15 => 0xfffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0ffffffaaffffffaaffffffaaffffffaafffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff0000000000f0f0f0f000000000f0f0f0f0
  | 2, 0 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2410010381940803010040aa040180802005
  | 6, 0, 0 => 0x4820020a0c05180601030702c0c602040040105019812020081c0c1b60182c0401028318340301004320c60000c040102831406010c05c2c0c60105414060a0318200205018260c60184804010503180803010282206608008020a078318060e010041a0c60000c0401000314080305808020a6
  | 6, 0, 1 => 0x18084c0703031834030101c260c604820020a128198040112018280c6010040c1c0e831806020088c300c60400414060a0898060b01004420c60200c04010c8198200200828300c6018200207030318081a01004141f601808142009831804010507c3c0c60100430170e83180207030583a0c6
  | 6, 0, 2 => 0x170b4020a030518060200834580c60200c04070304d80803010041a256018ac04010c0318200200818420c60206806020081d81208008280c2a60180802070f0318060200880000c601808142909831806020081c500c60182822060b0318120800818282160d00c040113831808030100414206
  | 6, 0, 3 => 0x18041a250b031834030081c2c0c60100432060e83180602008dc420c60180802360c03180602008286a0c601808020a1a0318060200880420c6048cc020a0305180602008c8500c61880802180a03180803010c03014601808020a178318060200800540c60200c0401138198040a088183a0c6
  | 6, 0, 4 => 0x200c04010c05d804070304c3a0c6018f474010c0318060200818283c6010041a250e8318060218060540c60200c020703059834020081c3a0c601808023b030318063a010c0300c60d00c04010e0318060200860720c6018c030140b031806020501828386018044e060b031806070304c2c0c6
  | 6, 0, 5 => 0x482014060a04d8120800828280f60200c040120861804010c1003a0c60d00c040a088318060b01028260c60200802070307580803010040c1c6010c030140e8318040105018283f6018f802070303180401138183a0c6
  | 7, 0, 0 => 0x100602009200c14700000060203818260c60000c0401050188e0c70000c840205018260c70000c040103118420c70000c7a0200860280c70000c020a031142c0c7000000602008344a0c60000c040122050420c700010060200828302a70000814180a04c3a0c7000081430030503a0c70000c0401050800c0c70000c04010510c0c0c70000c8402008281e0c70000c020a038182c0c7
  | 7, 0, 1 => 0x10a802008280c1470000c040105018a60c7000100602009480c1470000c0c141084c2c0c70000c045105018a00c70000c74020083c420c70000c7402258280c4a70000c020a031182c0c70000c0214078842c0c70000006020089c0c0c600008020a0313c3a0c70000c040127134280c70000c040105018980c70000c960a030502c4a70000c14250304c2c0c70000c040105124540c7
  | 7, 0, 2 => 0xc04010c050ba0c70000c04010c050b80c70016c020a030503a0c70000c0401051680c0c700010060200964301470000c040a08818540c700010060200828b00670000c04011503c420c7000240401050182857700000060218060280c600008020a031003a0c70000c044b05018544a70000c1c020081c0c0c70000c040127018285670000c040103154420c70000c740203084260c7
  | 7, 0, 3 => 0x100601050940c1670000c14061504c2c0c70000cc20200818420c7000680401050943a0c70000c040a03180260c7000000803010040e0660000c040116018420c7000100642010041406700010060200828820670000c020a1503c2c0c7000100602008940c21700010040105060281d70000c7402009780c0c700010065f008280c1470000c040615084260c70000c025e030502c0c7
  | 7, 0, 4 => 0x814250304c3a0c7001a00602009640c14700010063a010040c217000240401050501e1b70000c040133818280c700190040133018540c700010060103050421670000c044b0081c0c0c700010060200828ca1470000c040129060280c700008020a031143a0c700190060218018280c70000c020a160182c0c7000100602319880c14700008020a038183a0c70000c04012f018540c7
  | 7, 0, 5 => 0xc040127018286f7000080c141084c3a0c70000cdc02008280c0c70000c0401069b4280c70000c040a0304cd20c70000c7402008340c0c70000c740200828d40c70000c040105050d80c700024040a03050261b700008020a031183a0c70000c020d030502c0c7000080214078843a0c70000c0401051ac280c70000c020a350502c0c70000c04010503cd20c700008960a030503a4a7
  | 7, 0, 6 => 0x1006010501854167000280c14098583a0c70000c040106818540c70000c0401051a8540c7000e804010503c3a0c70000c040a03050e84a70000c020a031402c0c70000c840200828300c70000c040105050e60c70000c740200828e00c7000041414078583a0c70000ce402008280c0c70000c0401271c4280c70000c020a380502c0c700040040105018540c70001006020081854217
  | 7, 0, 7 => 0xc1001050501e0c7000100401050940c1d70000c020a0305c2c0c70000814061504c3a0c70000c740200860420c70000c0401051e0540c70000c02180a0842c0c700008020a1503c3a0c70000c7c0103050420c70000c0401051c0540c70000c040105018ee0c70000c1c02008640c0c7000e8040a0304c3a0c700008025e030503a0c7000100602009d8140670000c040105018ea0c7
  | 7, 0, 8 => 0xc020a0a2002c0c700010040103050421d7001fc047e05018540c70000c040103050fa0c70000c04010c0a8420c70000c040105018f80c70000c100a03050260c7000100602008280c6970000c044e0c050260c700068060200828f60c7001840401050183a0c70019006020081c0c0c700008020a160183a0c70000c04013d060280c70000c7402008640c0c70000c040105018f20c7
  | 7, 0, 9 => 0x107402008280c1d7000100602008290e14700010020a030502c1d70000c020a0c0a82c0c700008020d030503a0c70000c0401290940c0c70000d0c0231018280c7000100602008280c8570000c040105210280c700008020a350503a0c70000c0401038183a0c70000c7c0105018540c70000c740200829000c70000c04010520c280c70000d0402008280c0c70000c040105019020c7
  | 7, 0, 10 => 0x680602008940e0c70000c040124018540c700068060e01004140c700010040105018541d70000c0426050501e0c70000d10020081c0c0c700008020a3c0503a0c700008020a031403a0c70000c0401241b4280c70000d140231060280c70000c7402009200c0c70000c040a03051120c70000c0401050a9000c700008020a380503a0c70000c0248030502c0c70000d1002008280c0c7
  | 7, 0, 11 => 0x1fc060231060280c70000c5a020081c0c0c7000100602008280c8f70000c020a2c0182c0c7000100608008280c1470000802180a0843a0c7001507402008280c0c70000c040105080540c70000c0401050191c0c70000c040105060d20c700010060200938301470000c040103234420c70000c040105019180c700150020a030502c0c7000100602008291614700024040105060281b7
  | 7, 0, 12 => 0x8020a0a2003a0c7000000601038182c0c6000e80401050603a0c70000c1c0205018260c70000c024e030502c9270000c745f008280c0c70024406020081c0c0c700150040105018540c70000c040a03240260c70000c0225030842c0c70000414180a0583a0c70000c04012701c0c0c70000c040129018540c70000c040a14050260c700008020a0305c3a0c70000c840200818420c7
  | 7, 0, 13 => 0x100602008289a1470000c040a0324c260c70000c7402319880c0c70000c04010508c0c0c7000100602008292e06700008020a0c0a83a0c7000680602008344a0c70000cbe0105018540c70000c040103258420c70000c04014a8280c0c7000405a02008280c0c70000cc662030502c0c70000c040105019280c70000c04010524c1e0c70000c7402009380c927000100602008280c7b7
  | 7, 0, 14 => 0xc046331018540c700024100105018280c70000c044b05018a00c700008020a03050441b70000c100105060280c7000000602008602e0c60000c040a160440c0c700010060200a6c0c1470000c040105268280c7000100602130280c1470000d3202008280c0c7000080248030503a0c70000c04014c018280c70000c040127018549270000c040103818181b7000100602008188a217
  | 7, 0, 15 => 0xc040113818540c70000c04011601c0c0c70000c5a010501828a0700010060200a7c0c14700008020a2c0183a0c70000c0401052781e0c70001006020098830147000100602008940e06700010060e01004140670000c0206150842c0c70000c0401050193a0c7000100602050501e1370000c040a089b40c0c700010060200828501470000c040103051380c7000b8040105018280c7
  | 7, 1, 0 => 0xc044b05018285770000d48020c050260c7000000401038183a0c600024040103050421b70000d480218018280c700008024e030503a9270000d4602008280c0c7000100602008280c937000080225030843a0c70000c040103288420c70017c020a030503a0c700000060200818380c60000c040a03278260c70000c040105051420c7000240401050940c1b70000d14020081c0c0c7
  | 7, 1, 1 => 0xe80401030843a0c70000814062a84c3a0c70000c040154818280c7000040c14108583a0c70000c040103051500c7001842002008280c0c7000100602008280ca77001fc06020081c0c0c700008020a2a83c3a0c700008c662030503a0c7002980401050193c0c70000c0401052940c0c7000041425030583a0c700024042605018280c70000c040103084d20c70000c042605060280c7
  | 7, 1, 2 => 0x80266030515e0c7000100602009c028217000080206150843a0c7000100602008280c9e70000c0401050195c0c70000d5a02008280c0c700010060200998301470000c040105019580c700000060200904300c60000d045f008280c0c700024040105018541b700010060200828e21470000c5602008280c0c70000c020a032142c0c70000c040155818280c70000c040a032a8260c7
  | 7, 1, 3 => 0x100602050190a1370000c024e0c0502c0c7000680602008280e0c70000cbe4b05018280c70000c04010521c540c70000c0401270182e0c700000060b01004140c60000c100103050420c70000c040105019640c7000041406150583a0c70000d620200860280c70001006a4010043014700150044b05018280c70000c040105061260c70000d600105018280c70000c1001050940c0c7
  | 7, 1, 4 => 0xc100105018540c7000000602050440c0c60000c0401050613c0c70000c04010510c500c70000c0426050940c0c70000c040127060540c70000c04010522c540c700068060205094260c700010060205060281370000c044b0501828a07000100602050c00c14700010040105018aa1d70000c740200938300c70000c020a0323c2c0c70000c04b305018540c70000d48020081c0c0c7
  | 7, 1, 5 => 0x8020a438503a0c70000c0401050191a0c70000c0206228842c0c70000c0401051181e0c700008020a032143a0c7000001208008280c1460000d7002008280c0c70000c042603050420c70000c040105094500c70000c040a5b850260c70000d14022f018280c70000c0401292d8280c70000c04015a860280c70000c020a031ec2c0c7000240401050193c0c70000c0401052d0280c7
  | 7, 1, 6 => 0xc74020503c260c70000c0401052f4280c70000c0401052f0280c70000c040105134540c70000c14140784c2c0c7001fc06022f018280c70000c0401050943c0c70000c1c0200818420c700008020a0c1543a0c70000c04015d818540c700008020a03051740c70000c1602008280c0c70000c040a03118260c70000c040114050420c700008020a032e43a0c70480c04012f018280c8
  | 7, 1, 7 => 0x100602008280e06700008020a0323c3a0c7000100602008283e0670000c040a03154260c70000c040161060280c700068060200828580c70000c02620c0502c0c7003040602600280c1470000c0225038182c0c700008024e0c0503a0c70000c020a030517e0c70000c042605018540c70000c04be03050420c700008020a458503a0c700010340301004142570000c0401051541e0c7
  | 7, 1, 8 => 0xc040131060540c700008020a033143a0c7000100602050940c1370000cc202008281e0c700008020a033103a0c7000100602008280c4570000c040a1503c260c7000002002008280c0c60000c0401050a0540c70000c740200a7c0c0c70000c044e18060280c7001fc8402008280c0c70000c740200988300c70000c04010530c280c70000c04010324c420c70000c029f030502c0c7
  | 7, 1, 9 => 0x10060a03050261670000c040105019900c700010063a01004140f70000c04c705018280c7000080206228843a0c7000100601050501e16700008020a268503a0c70031806020081c0c0c70000c020a0329c2c0c700010060203050421370000c040105018c00c70000cc20205018260c70000c040a16018260c7000100602008501e21700008020a031ec3a0c70000c04014f818540c7
  | 7, 1, 10 => 0xc02700a0842c0c70000c0401139b40c0c700010060200828540f70000814140784c3a0c7000003402008283e0c60000c660105018280c70000c0401051b428cc7000100602008280c55700010063a010280c1370000c04cb03050260c7000100602009780c1470000c040135850420c70001006ca01004140670000c04011609c0c0c70000c0401648182e0c70000c040103278420c7
  | 7, 1, 11 => 0xc040133060540c700010060200828580670000d9c0200834280c70000c0401051c4540c70000c0401050608c0c700008029f030503a0c70000c04010c0a82e0c70000c040103050b89270000802620c0503a0c7000080225038183a0c7000380401050183a0c700010060205018541370000c7402009c0420c7001fc04cd05018280c700010c802009980c147000000602008640c0c6
  | 7, 1, 12 => 0x348060231018280c700008fc0a03051a20c7000100602008340c1470000c0401053400c0c70000c14180a04c2c0c70000c040105018720c700010060200828d41470000c1430030502c0c70000d480200860540c70000c7c0a03050260c70000c14064284c2c0c70000c0401380a8420c70001006020081c0c0c70000c0401050199e0c70000802062a8843a0c70001006610100414067
  | 7, 1, 13 => 0x100602008280c5070000c020a03051b00c70000d1402051600c0c70000c040105019ae0c70035806020081c0c0c70000c04016801c0c0c7000100401050501e1d700008020a0329c3a0c700010060200828e014700000060200828400c60000c040105051aa0c70000c040105060aa0c70000c740205060260c70000c0401053500c0c70000c040105019a60c70000c7402050c00c0c7
  | 7, 1, 14 => 0x1fc0602051600c0c7000100602008280c1770000c04012722c280c70000c040105364540c70000c0401290501e0c700010fe023f0280c1470000802700a0843a0c700010060200860282170000c7a3a008280c0c700068060200828b00c70000cc20200828300c700008020a388503a0c700010040a03050261d70000c040a0c0a8260c70000c040a18018540c700010060200828f0147
  | 7, 1, 15 => 0x10060200828288070000c04010c051bc0c7000680601050942c0c700375b802008280c14700010063a010041418700318122d008280c147000003403010040e0c600010060105060281670000c040105019b60c70002406020081c0c0c70000c040105051b40c70029004010c0503a0c70000c045203050260c700010063e008280c1470000c0401050198a0c700068060200894420c7
  | 7, 2, 0 => 0xdc00105018540c70000c040a03051be0c70000814064284c3a0c7
  | 8, 0, 0 => 0x602008280c9306380006e40100414060a032000e301808020a030501900001808020a03051c40c800009c20105018281d06400008030100414180a0320000001808029f0305018e000000c040131060280c7000000602008940e06063800000307008020a03031c0002008280c1409874190000000c040a0a03c260c700000060200828501406380006a4010041406150320007f0100414060a074190000000c042605018280c7
  | 8, 0, 1 => 0x3180602008284a060640000602258280c140612a000000200c0401050501ee0001808c60127018280c8001900602009880c1406402406022580414060a0324000001808020a0329c18e0052008020a030503a0c80000c7402008280c0c494000066116808020a030320001a0180814060a04c190000180414060a058189280000d1402258280c1406400008030100414060a086000030100414060a2bc19000020240602008280c148
  | 8, 0, 2 => 0xc040105018281e0640000602258280c14098320000901808020a0c050190000000c040138050420c7000000602008280c9e063800063d0100414060a0320000401b70040105018290000d00d9c0200828280c8000000602009983014063800060225804141407832000c60180802060a084190003f80c044b05018280c80000c040105018540c494000d0030100414060a032000000200c040a0305026e0001808020a14018280c8
  | 8, 0, 3 => 0xc740200b981406064000080301004145903052000000180814180a04c18e000000c040a18018280c700000040105018aa1d0638000601730280c140b032000c601808020a030a8190000200c0401050940c0c8000000602050190a1306380006ce010280c1409832000040d00c040105018290006e80c040105018280c80000c040127028f0140640000602288041406150320000001a9004010c05018e00728100602008280c148
  | 8, 0, 4 => 0xc040105018282206400008031d008020a03032000d201808020a03050190006300c5a0105018280c8002980602008280c2a06400008030112c020a03052000030100414060a031d10000200c020a030502c0c80000c0401050b0da06064000060200b981406150320006401a900401030501900001b9c7402008280c0c80001006020081828210640000602008280c142e832000030100414060a170190000100414060a07418928
  | 8, 0, 5 => 0x602008283e06063800060200b3414060a032000eb01808020a03050190007500c040105018280c8000003403010041425063800120301004142503032000000200c04010506028e000180814060a04c3a0c8003040602008280c14064000060200828280f0e8320000401808020a030a8190000200d9c02008280c14800190060205018281306400006020094814060a032000e901808020a03050190003200c0401050501e0c8
  | 8, 0, 6 => 0x602008501e21063800086401808020a0305200009018e8040105018190000180414060a0842c0c8000000602258280c142538000003010284a0609831c000316808020a0a03c190000480c020a030502c0c80000d4802009380c140640000602008280c140615e0000001808020a0311418e0001808960105060280c80002406020081828210640000401730280c140e832000030112c020a43850190000000c04010501c0c0c7
  | 8, 0, 7 => 0x60a03050261606380000031d008020a07831c00030100414061508419000018089c0a03050260c8000240602008280c2a064000000300828280f0b031c000401808020a030503b0007700c040105018280c8000000602030504213063800060200938141407832000031680814060a04c1900002008020a030503a0c80000c7402008280c210640000602008280c147683200003010280c1409bb0190000000c0401050188c0c7
  | 8, 0, 8 => 0x602050185413063800080301004fc0a030520001a0180802060a084190002a00c040105018280c800000c802009980c1406380006020501828130606e0000001808020a1503c18e0001bc8040105018280c80000c0401050501e0c0dc0000602008182821063c60000001808020a0315418e000000c740205018260c7000000602009780c140638000602008280c147803200002008280c140e831df000018380401050940c0c8
  | 8, 0, 9 => 0x1fc068a010280c140640001202008280c140e8320001a01808020a368501900001808020a0305018a080000c040105060281d06400034031d008020a03032000000200c04010305042e0001808024e03050189280000c1c3a010041406064000080316808020a030520001a0180414060a058190000000cc202008280c0c7000000602008285806063800000401808020a12819c006401808020a0c0501900001a28040a31018280c8
  | 8, 0, 10 => 0xc0401798280c14064000068a010280c1409832000000200c7402008280ce0001808960103050420c8000680602008280c2a064000fe0301028c4060a032000000200c020a030502ce000200c0463008280c148000000602008340c14063801c60401808020a030520000345008020a0a03c190000000c0401051a8280c700008020a03050421d0640000602258041425030320000401808024e050182900001a90040131018280c8
  | 8, 0, 11 => 0x1a008030100414060a4000062d0100414180a032000040180802c00501829000018084c0105018280c80000de802008280c14064000fe0301004141407832000036700802060a08419000018e8044b008280c0c800000080301004140615380000020501828130e831c00032580414060a058190000200c040105018281b80000c040a368182813064000000301004140628031c00000100414140787418e000000c0401051c0280c7
  | 8, 0, 12 => 0x63a0100414180638003402008280c140e83200003010280c1409831d10000197c040105018280c8003d40602008280c1406400000030082830140b031c00030100414060a3441900001b380401051b4280c800024062d0100414060a400000030100414060b831c0003010049c0a0c0501900001808960105018540c8001900602008289a14064000007f011f814060a031c00000180802180a08418e003f80c040a03050260c8
  | 8, 0, 13 => 0x190060200818282106400000040100414060a075c0003013dc020a03050190000000c040105060540c70000c040105018280c77c0001202008280c140606e0000401808020a368182900001808020a0c050181b800010060200828c4060a4001ba0401808020a03052000f601808020a030501900001808020a030a93c0c80000d9c02008280c2a064000000301004141440031c006401808020a12818190000200d1402008280c148
  | 8, 0, 14 => 0xd140200828301406400000540100414060a031c000401808020a03050270000000c040129018280c70000d0c02008280c14064000c8031d008020a03032000022580414060a0741900001a90040a03050260c80000c040103050421d064000087f01808020a03052000640180414060a058190000100414060a075f00c80000d480200828280f06400000030100490060a031c000401808020a030509500001808020a128183a0c8
  | 8, 0, 15 => 0x30408030100414060a4000000321008020a03031c0003010049c0a12818190000000c0401270182892700010060200828cc060a4000000301004144103031c000301004140615074190000000c040112818420c700000040105060281d06380000032f80414060a031c000316808020a12818190000200c04e1008280c1480000c04010501828740640019c02008280c140e8320000001808020a2c01818e003200c040105018540c8
  | 8, 1, 0 => 0x190040105018281d0640000601270280c140b03200000018e804010308418e0001808020a12818181b80000c04013f0280c2a06400000030081828210b031c000358808020a030501900001808024e03050420c80001006a40100414060a400000030118cc4060a031c007f04808020a03050190003f80c040105060280c8000000601050940c16063800062d010040c14108320009101808020a12818190000000006020081c0c0c6
  | 8, 1, 1 => 0x6010501854160638000602008296a060a032000030118c020a030a81900001808020a03050185680000c04010305042de064000060200938140615032000fa01808020a03050190000000c0401030a8420c700008020a030503af9064000063a0118c020a0303200003010040c1410830370007280c040105018280c80000c5a02008280c2a0640000602008280c14063c6000033180414060a05819000018e80401270280c0c8
  | 8, 1, 2 => 0x3f00602008280c1406400000090100414060a06dc000352008020a45850190000480c7c0105018280c8000000401050940c1d063800068a010040c14108320000401808020a030512500001808020a030a8181b8003180602050182813064000068a010041425030320000301004142c128181900001a90040105060280c800318060200828280f0640000602008280c2a2303200003013ec020a03050190000000c04013b0280c0c7
  | 8, 1, 3 => 0x20a030502c1d0638000463008280c140e8320000001808020a0321418e0001808020a61018280c80000c020a3681828160640000601051880c140b0320001a01808020d030501900001bf47402008280c0c800008024e05018281d06400006611d008020a030320007f01808020a12818190000000802060a0843a0c70000c044b009780c14064000000301004140634831c000301004da060a0841900016808020a030503a0c8
  | 8, 1, 4 => 0xc040105018280c37c00008c601808020a030520007f0180414060a0581900001808020a0305018cc8000100602050182813064000063a0100414060612a0000330808020a030a81900001a28040105018540c80000c0401050b00c2a064000003a0100414060e831c000401808020a0a03c190000180414060a058184a80000c044e050c00c14064000063a01004146d03032000031d008020a31018190003f80c040103050420c8
  | 8, 1, 5 => 0xdc2010501828160640000602008280c2a280320000352008020a12818190000200c0401730280c148000000602008280c8f06380000030400414060a031c0003450b4020a03050190003f80c040105018540c80000c7402008280c130640000003010049c180a031c0003008280c14098581900001808020a030a8184a800000040105018541d063800fe031d008020a030320000301004146d030a81900001808020a31018540c8
  | 8, 1, 6 => 0x8020a36818281d06400007010100414060a0320000200828c4060a0741900063024040105018280c80000c04e1008280c2a0640018c030100414180a0320000901808020a0a03c190000000c040105018f60c700228040105018281d06400006a4010040c14108320000380008020a030501900001809c201051b4280c80000c0401050185413064001fe030100414060a032000031d009c20105018190007f00c040105018280c8
  | 8, 1, 7 => 0xc0401051980c2a064000040105018281d0612a000000180802062288418e000480c040a03050260c80000c0401648280c2a06400204030100414060a0320006401808024e030501900001808020a030a82e0c8
  | 9, 0, 0 => 0x3f80c040105018280c801808020a03050184a800008020a030503a0c701808020a36818280c801808020a31018280c801a28040105018280c80000c040105018540c701808020a03050181b80000c7402008280c0c70000c020a030502c0c701808c60105018280c801808024e05018280c80000c040103050420c7018b4040105018280c80000c0401050940c0c701808027e05018280c8
  | 9, 0, 1 => 0x1b38040105018280c801808960105018280c8000100602008280c1470d00c040105018280c80000c040a03050260c70000c0401050501e0c701808020a03050420c80480c040105018280c80200c040105018280c80180802e605018280c86300c040105018280c801808020a030501892801a90040105018280c801808020a33018280c801809c20105018280c801808020a03050260c8
  | 9, 0, 2 => 0x1808020a030503a0c83200c040105018280c80000c040105060280c7
  | 10, 0, 0 => 0xc040105018280c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf000000007fc00e000ff003807807f801f83f07801f87e1e00f3c000000001ff0000003f000001e000007ffffffffffffffffffff000003ffffffff000000000000000000000000007fffffffe000000000fffe00003fffc0000ffe0000000000ff8000001f800000f
  | 0, 1 => 0xff00ffc0f81f0ffc0f03c3fe18787ff01ff3fe7e7ffffffffcfbc00000f001ffc000003f000001ffffff80000000000000000000000ff003fe7fcfc03f0fc3c01e7ff8001e003ff807e007fe01f03ffffffffffffffc00000000000000000000000001ffffffff8000
  | 0, 2 => 0xff000000071c00e000e30038067fffffffffffff800000001ffffffffffffe000000003ffff001fe1e1c071ce3999c719c666732cfffffc0007ffff0000ffffc0078000001c73fe6600007e000003c000000ff8000038ff00000e7c000000071ce3998000000000000
  | 0, 3 => 0x3fe7fcfc0000000000007f807e000000007e0781e1ff0c3fffff000000003fffffffffffe1ffffffff007fe3ffe01ff8ff000000000000000000000000000007f81ffffffff81f87e1e00f3fc00000001ff003f003ff00e01e000000000fc0000001f800000f
  | 0, 4 => 0xff00000007fc00e000ff003807800001fffc00007fff80001ffc3c3ff80ff9ff3f38ff3fcfce7de01ffff800ffe0007fe007f83f0fffffc00071c00fc00ffc03806000000000000007fffffffffffc03fff0ffe003fc0ffc00ff07e001fe007fcff9f807e1f87803cf
  | 0, 5 => 0xff00ffc0180303fc0f03c3fe18000001ffffffff8000000000003fffff000000003ffffffff0001fffff87fcff9f9c7f9fe7e73efff000000071c00fffffffff8067ffffe1c738e6671c671999ccb003fc00ff9ffffc0fc3f0f0079e01fe007e0fc1e007e1f87803cf
  | 0, 6 => 0xff003ffffcff03f0fc3c01e7f8787000038e007e007fe01c033fc03ff00600c0ff03c0f0ff86000000071cff9980001f800000f00000000000000ffffffffc0007800000003fe0070007f801c03c00000f001ffc0000000000000000000780000001f80000007c00
  | 0, 7 => 0xffffffffffff80000000000000000000000000000000f00000003fffffffff801fe00007ff001fe07fe007f83f0f000000007fc00e000ff003807f878701c738e667ffffffffccb3fc0000001c70038e338ccce018000000000ffffe0001ffff800f
  | 0, 8 => 0xfff0e038e71ccce38ce3333996000001e38c71998e398e666334fc3fff0fffc73ff8fff8cffe7f801fe007fffc1fe07e1f87803cff0ffe03fe7fcfce3fcff3f39f78000001c738e660000000000003c00000001c7003f003ff00e019fe0000000e3801f801ff807c0f
  | 0, 9 => 0xf0f0e038e71cccffffe3333ffe7fffffe003ff807e007fe01f03c000000fc1f83c00003f000001fe1fff871ce3999c7ffc67ff3fcfffffffff80000ffff00003ff800000000000000000000000000003fc00fc1c03000fc380c00798000007800fc001f801f8007c0f
  | 0, 10 => 0x7f8000000000000000000000003fffff0e39c7333fffffffffffe000007fffffffe000000000000f0f0e038e71ccce38ce33339967f8001e003ff807e007fe01f03ffffffffffc7333ffff8cccfff800000071c00001c71800007320
  | 0, 11 => 0xffffffffc0007f8001e00000007e0000001f00003fff0ffe003fc0000000007e00000007ff001fe07fe007f83f000000000000000fffffffffff8007f81ff8ff1f98ff9fe7e63f7c00000f001ffc03f003ff00f81e0000007fc00001c7f8000073e0
  | 0, 12 => 0xff0003c007ff00fc00ffc03e07800001e003ff800000000000000000000fc1f83c00fc3f0f0079ffe0007fffffffff801ff807c0fff0003ffffff00ffffffc03fff800001e00000007e0000001f003fffff0e39c7333ffffffffe659fffff871ce3999c719c666732c
  | 0, 13 => 0xff000000000000000000000000000001e38c7199ffffffffe334ffffff0fc1f83c00fc3f0f0079ffe000780003e01f81e0787fc0000fffc3f07e0f003f0fc3c01e7807f801f83f07801f87e1e00f3c3c3c7f1c638ccc0000000019a7fe0007ffffffffffffffffffff
  | 0, 14 => 0xf0ffe038e71ccce38ce33339960000001c7000007fff80001cc83ffc380e39c73338e338ccce658000000000ffffe0001ffff800fff00ffc0001f00fc0003c03e007ffffe1c738e660000000000000000000fc1f80000fc3f000079e01fff87fffc1fe07fff87f83ff
  | 0, 15 => 0x3ffffffffffff00003ff8000001fffc0000000000000000003fff0ffe003fc0ffc00ff07e00000078e31c666000000000cd30f001fc01803031c0300c0c608000001e003ff8000000000000003c007f00600c0c00000000182001fe00000fc0000001f800000f
  | 1, 0 => 0xff003f00000003f0000001e07f8001ffffff807fffffffffffffffff0e39fffff8e33ffffe65e01fff87fffc1fe07e1f87803ff0000000007e0000000fc000007f878701c738e667ffffffffccb3c3c380e39fffff8e33ffffe65ffe000780003e01f80007807c00
  | 1, 1 => 0xfff0e038e71ccce38ce33339967ff87e1c738e667fc7f1f9ffcf3c3fff0e39c73338e338ccce659e1fff87ffe39ffc719c66673fc0000000007e00003f0fc3c0007800001fffc00007ffffffffffc3fffff0001ffffc0003ffff001fe00000000ff801fffffffff00f
  | 1, 2 => 0x3fe7fcfce3fcff3f39f7f878701fff8e7ff1c671999ccb3fffff0e3800003fffc0000e641e1e1c071ce3999c719c666732cf0f0e038e71ccce38ce33339967f8000000000000000000000003c3ff8fffffffff8ff3fcfce7de00000071cffffe000000000000
  | 1, 3 => 0xff0003c007ff00fc00ffc03e078000001c738e660000000000003fffff0e39fffff8e338ccce65e01fff87ff0000007fe000003f0000003c007ff00fc00ffc03e07807f801f83ffff81f87fffe0f3fffc380e39c7333ffffffffe659fe01ff800ffe01f81fff87fc3f
  | 1, 4 => 0xf0f0e038e71ccce38ce33339967ffffffffffffff1c671999ccb3fffff0ff9ff3f0000000000001fe0007800ffe01fffffffffc0f00000038e00000fffffffff9900000001fff8e7f8000000000003fc03ff03e00003f03c0000f86000000000000000000000000000
  | 1, 5 => 0xfffc0000000003ff003fc1f80000001c738e6671c600001cc83fffff0ff9ff3f3ffffffffe7de01fe0071ce39980701c060030cff0003c007ff00fc00ffc03e07f878701c73fffff1c671999ccb3fc000f001ffffff003fffff81e01fe007ff001fe07e0007803c0
  | 1, 6 => 0xff003f07ffff03f0fc3c01e78000000003f00000007e000003fffffff001ffc0000000000000001fff87e0fc1e007fff87f83ff000003f8e00000ff8c00003f907f80001c738e66700071801c033ffffff001ffc03fffffffff81e00000000000001ffffffffffff
  | 1, 7 => 0xffffffffffffff000000003fff800001fffc007fffff80001ffc003fc00fc1f83c00fc3f0f0079e01fe007fffc1fe07fff87f83ffff0003c0071c00fc00e3003e067ffffe000000007ffffffffffffffc380e39c7333fe33ffccfe5e0000007fc00001fffffffff3e0
  | 1, 8 => 0x3fff800ffffff003ffff8000001ffffffffffffffffe0003fffff0e39c73338e338ccce65800000071c00001fffe00007ff000ff003f07e0f003f0fc3c01e7ffffffe00000007e0000001f00000000ffffffffffffffffffffe000007fff00001fffe00007ff0
  | 1, 9 => 0xf0f0e038e71cccffffffffffff807f801f83f0787fffffffe0f3fffffffffe0000000000000000001fe0000000000000000000000ff0003c007fffffc00ffc03e078000001c738e667ffffffffccb3ffffffe39fff33fe33ffccfe5e00000071c00001c719c6667320
  | 1, 10 => 0x3c01803031c0300c0c608780001fffffffff0007f801c03ffc03ff03e07c3ff03c0f0ff861fffff87fc00001c7f8000073e0f0f0e03fff1cffe3ffe33ff9fe7f8001ffffffffffffffe01fffffffff0000000000003ffff001ffffff8000ff801c001fe00700f
  | 1, 11 => 0xfffffc0007ff000000ffc000078000001ffc007f800000000000000000ffffffffffffffffffffe000007fffffffe000000000000fffffc38e71ccce38cfffff997ff8001e07c0f87fe0001e01f00003fc00e01f83000e03f0c0061ffffffffffffffe000000000000
  | 1, 12 => 0xfff0e3f8e7ffccffffffffff97ffff81ff83fff87ff87ffe1ff3c00000ffffffffffffffffffffe01fe07ffffc1e1ffffffffffff00ff03ffffffffffffffffffff800001ffffffff800000001fffc03fc0fffff83c3fffff0f0fffe00000000000001c719c6660000
  | 1, 13 => 0xfffffc00000000000000000000007f81ffffffffffffffffe0f3c00000f03e07c3ff03c0f0ff860000000000ffffe000000000000fffffffffffffffc00ffc03e07ffffffffffffffffff80001ffc003fc0ffffffffffffff0f0fffffffff800000000000000000000
  | 1, 14 => 0xffffffffffe0f0fffffc3c3fff800001fffffffffffffffffffc000000ffffffffff0000000f801fffff87e0fc1e1ffffffff83cfffffffff07fff0fff0fffc3fe7ffff81ff83fff87ffffffffff3c03fff000000000000000000001fffff8000ffffe00000000000f
  | 1, 15 => 0xff0003ffffffff0000000000007f8001ffffffffffffffffff03fc3c38ffffc7333fffffffffff9fffe07ffffffffffe1fff87fcfffffffffffff00ffffffc03fffffffffffffffffffffffffe000000000000000003fffc0000ffe1fe000000000001f801ff807c0f
  | 2, 0 => 0x7fffffffffffff81f87e1e00f3ffc000000000003ffffffff0001fffffffff00001fffffffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf11100c927fc00e490ff003aa788ff805f83f07813f87e1e05f3e444407249ff401b243f5006a9e000003b6d6daaadb6adaaab545888893ffffffff492549555000222224892524aaffffffffe000088889fffe49003fffc9000ffeb322205924ffc00c921fa00354f
  | 0, 1 => 0xee00ff40f81f0fd80f03c3f4187afff4fff7fefefffffffffdfbe64440f249ffc01b243f5006a9ffffffc49292555249525554aba91ff81ffeffdfd6ff5fd7d5be7ff8881e493ff807e487fe01f53fffffffffffffff6dbf6fffd5759999b66dbdb7ffffffffff8000
  | 0, 2 => 0xff110248279e00f080f3803c875ddddb76dadb55000000001fffd55552fffe4900124964aaa4015e1e1c0f1ce3999c719c666732cddddd80006dbff0000dbffc00548c8c0fdf7feeeb6dafeaaad53c88889bffc49003dff89000ffeb111126fdffbffe924a92aaa000
  | 0, 3 => 0x808880ffe7fcfc4124491510003300360000000048050141520c1ddddb000000002db6adaaabffe1dddfe6db007fe36de01ff8ab0888892249492aa0000000000004cffc9ffffffffb7fafebeadf3fd44407249ff403f243ff00ea9e222201120fc0004921f800154f
  | 0, 4 => 0xff1102c927fe00f490ff803ea7d5555bfffedb557fff92001ffd7c7ff83ff9ff3f39ff3fcfcefdf10ccdf924ffe00949492d522b0ffffff6cb7dfaafedaffeabddf00000000000000124812000551403bbf0db6003fc0dbc00ff056133ff25ffeffdfccfe9fa7a37cf
  | 0, 5 => 0x66006d00080101980b02c2e41877777fffffffffedb7edfffaac3fffffcdb7b6fffffffffff9575fffffdffeffdfdeffdff7f7fffff554b5a6fdf55fffffffffc877fffff3e7bcf7779e779dddeefa67fe43ff9ffffd9fd3f5f56f9f33ff257f2fe5f44fe1f87817cf
  | 0, 6 => 0x91ff90fffffcff67f5fd3d5be7fa7a74b453aec47f6d7ff55ccb1b801f80040080a40280a0a9061333325fbeffddccb29fa22354feeeeff36dedbffffffffffe5587c88816493ff0072487f801d53e22224ffffffffd24952555400044444fdb624801fdb448007ff5
  | 0, 7 => 0x888892249492aa249024000aa2a22224892524aaedb7edffe000199112f6dadb557fffffffffa8bfe2204249924ab224b252ac80af99992edb7feaae490ff003aa7fa7a74bd77aeeefffffffffccb3fd5529619e7913cf3bceeef21c44444c492492ab249492aacab0
  | 0, 8 => 0xfff5ea78e79eccf3cef3bbbd97000000c18430888618862221107c3fbf1fbfc73ff8fbf8cffe77823ff217fbfc1fe4febf87a97cff9fff2fff7fefee7fcff3f3bf7c04040bd77aeeea492a4aaa8003d04005209d7403f243ff00e219ee2200904e3801e921ef007d4f
  | 0, 9 => 0xf2f2e478e71cccf7dee7333ffefffffff6dbffd57f6d7ff55fffc466402fc1f83c096c3f0502a9fe1edd8f1ce3999c79dc67773bcfffffffffdb6aaffffb6aabfff911113124800004925000012ac047fc02fc1e83809fc3d0e02f9e662207924fc801f921f8007d4f
  | 0, 10 => 0xaaaab6249492aa924a000025587fccc9124a4955480049401202bdfdfb1e39c7333df7bdeeeffff55556fffffffffb6de92aaeab0f6f6ee7cf71cccf3cef3bbbdde7fccc9f6dbffd57e487fe01f53ffffffffffefbbbffffdeeefffe44444cf9e20801e79c40007bb4
  | 0, 11 => 0x66666f36da4955ffffffffe5587f8881e492db007e485b401f53c02aad0924002a8000000000560000000249000aa024a002a800066666d124a4955ffffffffeffa88ff80df87f0f897f8fe3e25f3c000007248db401b241b5006a8a404441ffc24801cff8480077e5
  | 0, 12 => 0xffbbb7edb7ffaafedaffc03fffc40001e493ff80240024a0080004444026c1f814096c3f0502a9fff3327fffffffffb6bffaafd4fff3327ffffff00ffffffc03fff910001e49092007e4812001f517fffffdfbff7ffffffffffff77dfbfbf0f1cf3dddc719e777732e
  | 0, 13 => 0xff554a00049200924a92aaa405222224c9a534aaffffffffe1107fffffafe5fcbeadfebfafabfffdc009680d03e0bb01e0787e80011fffcbf97e0fa27fafc3e8bff99ff935fcbf0785bfd7e1e17ffc2c2c5a144288880000000019a7fe2207b6dffeabfb6bffaafd4f
  | 0, 14 => 0xf9fff27cf79eeee3ccf33b39d7101010bd7482007fff92001cc93ffe7c9f3de7bbbce33ceccf65c000000000492aa000092aa8000ee00ff40b01f0ad80a03c2b4187fffffbf7fefffedb7edfffaae844cc02fc1f80009fc3f0002f9e23fff97fbfc1fe4ffff87f97ff
  | 0, 15 => 0xaaaab7ffffffffffff6d557ffa800001fffc920024928000080000199b0492001540dbc00ff0560000001020040000000000004410e001f00180303180300c0c408444449f6dbffd5240024a0080002800580040080800000000102023fe015a0fc1404da1f85017cf
  | 1, 0 => 0x11ff00bf05a0a027f0b4280be7ffbbb7ffffffaaffffffffffffff7f7e1e39f7fff8e33efffe65c23ff697f2fc1f44fe1f87817ff999992ad97f2aa2490fc000aa7fb7b77bf7faeeefffffffffeef3c3c381e39d77778e33addde659dc000680403e01b00007806800
  | 1, 1 => 0xfff1e278e79eccf38cf3b33d977b78763c738e6679c771d9decf3c3fbf1f3dc73bb8f3b8ceee779e1f5e8f9ee39ddc719c66673bc1155009b07e05027f0fc3c0aa7b33337fffdb6aafffffffffffd55555200009255400036fff0015eaaa93b6dffaabfffffffff54f
  | 1, 2 => 0xdb636c5465b46d151aa2f87c783f7f8e7ff1d6f19bbccb3fffffdfbf65aabfffedaaaf77df5f5ecf9ef3ddde79dc6667bbcf8f8f27cf79eeee38ce33339967f888100024900480049401202be7ffcfffffffffbff7fdfdefdf111120f1cfbffe820892aaa000
  | 1, 3 => 0xff3327edb7ff00fedaffc03fffc444493e7bcf772082208888003e7e7c1e39e7bbb8e338ccce65c01ddf86db0015406de005502b0111101c927ed006c90fd401aa788ff805f83f4fa93f87ebea5f3fffd7adebbf7f77fffffffff65dfe22df924ffe01f935ff857d7f
  | 1, 4 => 0xf2f2e67cf71cccf3cee3333dde7ffffffffffffffdf7fdfffeefbfffffbffdffbfb4dbb6efed575feaa97b6dffeabfffffffffd4f66666f7efb4d55fffffffffdda4044483f7f8e7fa092a08aa8003b803fd03e0582b603c0a0ad060ccccdc49200001249525554ab0
  | 1, 5 => 0x666c00000000024a002a815855555b3e7bcf7779e730889eed3ffffffffffffffffffffffffff33ff24f9ef3ddcc789e272338eff776fedb7ff00fedaffeabffffc7c783c73effff1c675bbbccb3fc440f249ffd57f243ff55fa9e01dd206db001fe06ca007a8280
  | 1, 6 => 0x99ff90bf07fbff27f0fd7d4be788cc805683f05012487e000553fffffffb6dffeab692b6faad57423fed97e0fc1e04ff5f87d17ff222227fdf12400ffde24003ffaffccc93e7bcf7778c279c89e43bfffffffffffffffffffffffffe888892249492abffffffff9545
  | 1, 7 => 0x999990c925b6aa000000001aa791555bfffc927fffff920abffd6effedafe5fcbeadfebf0f0bffe23fe017e9fc1ea4febf87a97cfff1103c927be00fc90f7803ea7aaaaa40000000012485b554553fdfc781e39c7333de73deccfedec8ccd3ffd6daabfffffffff7e5
  | 1, 8 => 0x222227fff92455ffff24157ffae6666dffffffffffffffffe8003dfdfb1e39c7333cf3bceeef77c444448f1c20801efbc48007ff577ff6ebf97e0f0b7fafebeaffffffffff6dadb557f6d5b555fffc88889fffedb557fffdb555ffea000003b6d24800db6a48003545
  | 1, 9 => 0xf0f0e078e71ccce79ce7333bb6aaffa4dfa7f4faffffffffe5f3ffffffffff6daab6dbe4aaad57533ff244929255404812050028aff9993c927fffffc90ffd57ea7800000ad35a6aab6dab6aaac413fffffff7dfffbbff7bffeefffeccccdcf9e61889e79de7777bb4
  | 1, 10 => 0x1000801010801004040007cccc9fffffffff6daffaabd53d9801b501a03417603c0f0fd061fffffdffeb6d55effd6d557ffff0f0e07aef1cdde3ade33779967fdddbffffffffffffffeabfffd5555200000000000024aaa0015fffffddb6ffd55edb5ff557fff
  | 1, 11 => 0xddddd80006dbaa0000dbea80050044481b6c007f8092800aa000222224ffffffffdb6d5b5556a8a000003b6d6daaa924a92aaa000f5f5e878e71ccce38cf3bbb997770049a07c0f87ec0281e0ba00047fc02f41f83809f43f0e02f9f77776ddb6b6d54000000006aba
  | 1, 12 => 0xfff5ebfbefffddffffffffffb7ffff81ff93fff87ff87ffe1ff3d1111276dadb557ffffffff6a8aeffedfffffdbebffffffffffff11ff01ff6fedf56ff5fd7d5be780000064909200000000000d514cffc9fffff93c3fffff0f0fffe888892249492abf7dff7ff8000
  | 1, 13 => 0x77776c00000000924a92aaa55d6effedffffffffffffffffedf3c00000501a03415201405054001111120000db7fe000092aa8000ffffffffffffffffffffffffffffffffffffffffffffffffffffeeffedffffffffffffff5f5ffffbbbbb00009255400012555000a
  | 1, 14 => 0xfffffffffff6fafffffebebffff7777ffffffffffffffffffffd6aa224ffffffffff6d5b555fa8bffffff7fbff7ffffffffffdfffffffffffb7fffafffafffebfffffffa5ffb7fffafffffffffff3c03bbf0924002a8092800aa05613333200009255400000000000a
  | 1, 15 => 0xff9993ffffffffd925dbd574057feeedffffffffffffffffff53fdbdbbffffdf777fffffffffffbffff27ffffffffffebfffaffcfffffffffffffaaffffffeabffffffffffffffffffffffffffaae888889000000002db689000bfeaee22000000000169216d005d4f
  | 2, 0 => 0x7fffffffffffffffffffffffffffd552c493b6d57ffffffff9015ffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 259 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 259 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 259 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 259 then wireAt i else 0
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
  | 5 => 18
  | 6 => 193
  | 7 => 1060
  | 8 => 765
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffd26bbdf6b1870be7c83cb1d9fec3e5d208aa1ad0d71504ca7a7da2c916e8bab3575623b225c10da2e160db6e819e4b6d5611b858c20bb45790769e1aeab41f0dcf07c1052b2188
  | 6, 0 => 0x53f4c8cb504f9758500fd8024feae5684fbc4f624ecd273d4dbde1854c81ff3147706ed4466119f04418f5f2435f44f94337c76041cbdc7640f30c7140ee433740bcfef83d7ca9653cefd23239f884fc39c53cd2395c42e53930020a39078c2335ca778a345a9bfc33f2aaa733e1a92e31aad3ba2f77003d2f044c5f2e286f672dda48ac2cebedb02c516c032b5471202a2f954b2938a2a1273b134826e2686b265065ea24a89ec023ac84fe238933fe21e4e0ab21b11b4a219ff2dd20b765291eaa2cc61e9b09651c478a001b5bd4e313df903c131ee00710256f3b0c731f180c3e09770a5a31f70a11968d080bb093076e9b6e03f98c7202d8d19200017673
  | 6, 1 => 0xa9ef3e9ea8c19dc8a79916a4a5698ad4a563c6fba54ccb3fa5228525a437f5bea2dfd0d89b8856e099f9181f9834e555981bd7a69688d5e895afb10a94060d61910e3eb791071c428c401e298a0ff7cc8871504c8825974286946e968694372d8684ffd484c4dfba84337d0583598e0b8177b2da7fdd00af7f54a5df7c7b36e97bbc9485796d243875dc5cec7377ccf06f2ed0606ed669926ed53f5a6eb06af06ea71ec06d7395ea6c874a056b51192b6af88b74691f20b26587378165126de763b00b985e2c2e005da880b95ba126295a555c3d59c9515858b976ee57e3b1905794eba956b8a78b5678317455c49659558b7e115586ddda54f864de545b2b1a
  | 6, 2 => 0xffab988bfd7a1b6bfbdd7372f6509476f5ea1808f5186707f504860af4881f8ef3f4aba0ef22fb52eeb29911ee721ffaee0a9ba3ea4ffbb8e9877aade85ca14de7fb1037e7cb6f04e3cb326ee2f4e97fe25a87c3df1f5c2ddec8c774da551fb1d98d3daed96a3a95d95d6038d928b456d902c71fd698ab1fd5e89621d5d6cb97d3f39baed119cee2d071a75bcf167b95ced21c77ce5732aacd3da889cb5dee62ca780349c7870dcfc6e64333c3d0fb9dc2496dd5bf57b79abeec062abe7dc8a0be78d736be5b156abb3c7337bb291d6bbaac0c41ba39aad7b98557b9b8118c6bb53a29dfb24e2a89b23cd91ab026f733b020c880ab04141faaf17220aaca58e6
  | 6, 3 => 0xffef50ee
  | 7, 0 => 0xcd2b54b0cbe7aec0cb169890c8fadbe0c7fd7a60c51f0e90c18f2de0bff36ba0b8ad0ed0b35b8ad0a7485a10a731c6f0a448bfe0a3338700990f8f60915a7cb091053d10845c539080ed28007afb5330769d0c807682a9a07538b61070f91450703f3cf06d864de06b831c80693111506702c4b05fc727d05f4b6be0536ccb804c274a2049c212e046c56c70439375004311bd203afe778038237f103688d650313303702d6b59702c0323a02af43b602a5da0702884e510285c8da0218019b01f65bcb01f493e501dfc605019d61e401701e9d01520e1400fe0bba00fcbcf600e3454100ddacaa00bd3370008fd60700828467005d1049005a07ef002483ea
  | 7, 1 => 0x1d9d66c01d5aa8681cb72b1e1cadccc41c71e4881c1b4f211bf5e1041bc4a2331bbca6341b7c88eb1b6db82a1b647bc21b61e0a31b5175891b4ae3291b37b0251afeb1ca1ad7126d1a3b5f241a05dbac19d25a4c19011df918fa936918ee90b71874ded0185335d2178e88c91749637517115e691666cf1b166030cc163d2d17162a77ff160187df15f90cac15323cde149189b61467593813ca8429137d159a13675ed8134c178f124f981e124b489e12373fbc12344f22120d0f3e1184775f1170a8141164664f11542e0c1101aadf10a1038e1090d493105fae6e1050cf870fee7d350f9bb3750f7709dd0f6354fd0eb85e880eb4685e0dac57240d69f8b3
  | 7, 2 => 0x2bacdc4f2ba205482b87e9732b46e2812b2ee6b12b2191372b1724b42b03cfe62ab8bc422a6e6cd02a5563c92a23497e2a11410629ea6020295b615628fb3b4428b5cf0b28a985ec28727a4428643ac728063d3827e6dd3527aa96fc278bc27427658a0526cf67d326c7b764268b581726464a64263cde682604df5825c134f6259527902546340325165e1b24d1ae5b2490f636244f795623f414232372d72e234d752522ee679722776461226f8be6224572c0222530892202999221e0260021abed4120ec95f420e5525020b5faaa208cfc25205b4efb20187a70200418631f83d1e61f33d85e1ef4430f1e706c7e1e502afe1e17dfef1de50b0d1dbcaf41
  | 7, 3 => 0x395d73d238d2c4af38468b1c37ffac0337246ae436e9b4de367e9fd23652973f3610934135c8ed5935a094a835179ab534fe19b334fd8f9434ee810e34b1ebf2343c79b934001f3133a2557d3347b6d533444f00334420223315346132607e9c32041ec831fa49f931d426d331d1f65631b117213164e7e8312906ef30f2eb1130ea050630e893b330cb4cad30be6335309c92d930166e86300dcf042f8b44352f547a8d2f3605002f0206e32edc79862e51cea52e2d98992e2bc1752e2af0ab2e17c79a2e0e63d32e08965c2dd1e7c02d7e1fcd2d7813492d5eedfb2d3c4e342d25a52d2cf997152cbf2b5e2c8ec7e42c2975fb2c0bc31d2bf013192bdfc800
  | 7, 4 => 0x49f3b1cf498dfb81497468f2495d7fa148ce6b2848addaa0480d3d3747e4215547cdac8a479248a74763d51246bbdc06463687bd45f52fd445c7f0564567e38b449cab7f44902830446036eb445891644434ab204417dafc43f0fb0443c3903843c02be143463cbe4345535f432590b942d1484942bf322f42ac823a429614b6427d6d004128b85840f3479240b0f8cf4088dc53405f465d405a00c33ff426513fc90f903fb322fb3fa1949d3f61959f3f0ca2f23f0028873ed82e5f3ea0d5ee3e9e3d9f3e5214dd3d6d90453d21c0753d1524cf3cca3eb23c3132a73c0ba7ee3bb7bdcc3b61e9e63b0f6b8c3a6dfa2b3a6769953a2def25399b3f9c39886664
  | 7, 5 => 0x5bb897685b2f385c5ae63bb05a9eb6445a7aa1765a5319465a25d2055a1e2c7e598fc8a55913636a5902bad75896f180580d98ac57e3f66c57896fd057070c4f56d087e556b5173b56a319c95627727b55e5f96d55d15a3455645e6454efd2e6548765b6547a41505476faa354096d665402e19b53da855c539ee862530a146a5275974e522f72ed51f5741951bceae65136c8c45030d89950163bdf4f27baa24eb01f0b4e50438c4e04f6154e04851c4e003b964d3e1ed84d39769e4d3320ad4d11f1314cef0acb4cdeec904bec6c984b55cbb84b4d97c54b032b994afd6da54afb74aa4af7ca634af6c6034add0e754abd17144a0c7ab64a01e49c4a011a04
  | 7, 6 => 0x6b7f01cc6b04a4196ac1df5568dd93a068c6a11268631a7e6810f87c679e9220679d2e7c67886c83675ce0b8672a9d2f671fb6516715221566dbb40165b72dbc653df48664bc79c56444381b63e0daa363c74c19632f8c2e630f583262fb681962d1bbfe62ccf2c462afc3ac629ec877629bae8562369c9161c90b86614341506105ed1760e19d6760c2b5c860a4918560674cdf604efb1b603d677f600664d45fd6dc105fc444005fb94ce95f81e1d65ef28c9d5ed58aa55ece81bf5e84028c5e7a48b85e21f32a5e0501665ded0e415dde03f45d81b6995d6411ef5d448e255d2738d75c8581a55c79e6b45c64ed535c5e381e5c2735735bfa40e15bc1c96e
  | 7, 7 => 0x7bf5e21c7bde63107b4e4f277b4e07a07b286e4b7b22aca07b2246947b0f8c157a21d27279fe75a079b41a4379a807f879739b36796f77757915f68778975718787a557c7856e10177c7038b77658d6777238cbc76d7146b76b53c2b76abe47e768628ac76547652763e52c0761b00327603029975d37858757ec6317567283f7497e3b573f9fb9573dba243737fb8a67318b350730835df72e8399172bf3727722e46e571f2eda571e3825271bb6861719afeef70d5566e70abd6ca70833a4e7047e4446f620e026f61bd9c6f58f7c36f4ed3d16ee14a5c6ebd3d3c6e05440d6df680d76d6340dd6d463c936d294f9c6cc13a4b6be78ade6b956cd36b828e3b
  | 7, 8 => 0x89a81592898c180c896d434e896c9c9e891e3ecb88cdd0f9881bae09880948ff87ef607b87e4af5d879cb8be878ee18486d2dcde8698f625868b433b864f6fe9861c2e0f860a47fc85d7f94485c6760c85af0b438583aa2985666c83854b18bd8530b54b84b54a5f8494ef12848f9194847892e483fff40483f258eb83e4a92083bdb7d783a36f5382995f3182649a208255a15a82483f6781fd568a81d3c32f8168d1ec8159c9f0812d36fe80b06233809a22398026a2c2800a23d07ffcc4f07fefb15a7f9adebb7f1aac2e7f16c98d7eeebb767e95877f7e8830077e36f1407e1641fe7deab6337d87add67d7fd5b67d56409e7d4e079d7d0b10b77cf84280
  | 7, 9 => 0x996a544a993a63059932bd7e98e9397c98dce247983a80e497bb0c7997b63d4197b27a7e97acbdb1979656a29787e5309757991a97457b0a972ba97396d51fb796a4f12d96952d7696306b7795b9ba5f95567c7d94b4569094a40e8993e5cbe993dbdd1893da54a1923e8a8f91f8021391bbdcff91a1805b9184e9789181ceca9113a2ba9110daea90fc68cc90c8e0b990c20f4b901e67d38fb7e0da8faa386b8f7116658f4736618f3d7c9e8ef38f198eec82708ed7b53c8e4095808deb1aab8da787ef8d9f7cfb8d9a8b918d7c80688d4c72af8d31ab898ce6217b8c05c9388bca30fa8b9e1cbb8b0637128adf24788acf34678abe55c88a6c67b38a60965c
  | 7, 10 => 0xa9b78b09a8f8dfb4a84df81ca84c7657a8338574a7d3d57ba7c9973aa76b286fa70ff54ba6e34638a6d67604a6b6a45ca6971700a640357ba62644baa6122c92a5ed39f8a5df2d46a5b7b460a500c3e0a4e4364da4dddfcfa4cde5cda4b76caea48b30b0a488fc3ea3120dc9a2d4b0bba2939eb3a232fd31a20e0a97a1bba7cca1501271a121793ba0fd57dfa0c698b2a07a6f989fe3b1b99f774de49f6208409f25729f9ef5815a9eeddbd39ee8402f9ecddde99e1bb3ea9dbfc3e49d693aad9d59fc909d46d0fb9d3b690a9d1992669ccbec609c60dd669b6496b69a7412fe9a71029c9a6816749a552cae9a2a8d2f99ffa31e99d39a8b998c1a00998be164
  | 7, 11 => 0xbb34bab4bb3418a8babe8c3aba2d1138ba1b9cc9b9b17a84b97fde1ab9012b50b89c9b0fb89a4bd5b888e3f1b82f4b4cb8160f6db8154242b7eeb56eb7abe818b7a5b791b78e6097b78a7264b777c4cfb7599c14b754e947b745e89db72f2cf1b690892eb5a4d64fb530286ab5179399b48a66c7b399a7ccb398956eb35d4953b30c7f63b2e5cbcfb2df2d80b1f69d32b083ae49b010d0e0afc067caafbc9eafafbbc9e8afa095e0af9c5338af586127aeac7f4fae5f719fadb39d25ad3340f4acbe40f2ac9d4b7eac65e7a8ac5bd2c7ac523555abf60691abe451f8abc4f88bab4a57d0ab0af419aafa63baaacff15eaa4fffd9aa1d5a1caa06d6bfa9be5ca7
  | 7, 12 => 0xce7c4248ce4da72fce143b7dcdd1fc9ccd9d804ecd955fcccd679067cd3d5fe9cceb452acc8f832ccc493475cc3ff22ccc2a1858ca9d12e7ca631999c98542edc952a32ec861f688c7f61b65c7e261f9c70134b2c5fce653c5baed76c506b13dc49e94e4c43be9b6c439c78cc3db220fc33a5035c29ff45cc283dc0cc26c7280c24298edc21db6f2c1ef4465c1dcdf04c19019f2c18604b2c1609695c1275bc5c11c134cc10ff2eac047c27ec041c7fec03691f8bfcc71d9bf9eb5febf071140beb67797be844f39bdd6c696bda6d551bd9f2fcabd816734bd67066dbd5007a4bd343ab3bd0f724abcb499b3bc62989dbc4b637fbc0d3be1bbd9aa7dbba811cd
  | 7, 13 => 0xdb126aabdae8fa02dac79d07da576289da4d867dda222d67d9ec8cf9d9d910ead9b8e341d9a0bd29d98405e5d969bdaed90dbaecd8c55910d8c02ba6d8aed5b3d8ab8c6dd7d4e6b9d79fc674d7547389d74b9fccd73a597fd6ecf6dfd69cd7bbd67b275fd65b3f0fd654ba97d633f60ad621e117d6132763d6076318d6058af0d59440b6d53cc987d4f3ebffd4f2ea0cd4872c3ad46a395dd445b925d42cda16d411b917d4035e0ad3e17c61d3cffe8dd3c8e790d3ab40f6d3984e2ad34c6c91d2b1965ad1d4c5dad1b51155d1b12bfdd1a91410d14c61b5d0ef2915d0e5cc5ed0dafc25d0cf9e62d0b6098bd02833bad008803ecfb91ec9cf1b5330ce843374
  | 7, 14 => 0xe8f0a037e85339ade84f7ceae83af8b5e7e1bd1ee779f7cae776c717e73c13c8e6af0601e618b202e5fce83be5eb0704e5d3c32de570a1f7e54c9494e519b546e4d7559fe4ae3a4ae42b15fce3e75bade3d9d697e3d1af63e31ab5a9e2e25028e24d3f82e2409462e2269ec9e21090ece20e9720e1366727e0cf0ae9e08e32fbe05786c3e02ea024e01c9ac7dfc005fcdfbf0fc1df739917df2f56a6df0df2f6df05e165dedfcd84dec90c15de635fcdde495e59de4894d4de1a2cf5de13e98ede096a95dda7b50cdd6ea5dadd5737c6dd375138dc9f5b07dc8abbcedc335ae4dc1e7956dc185a64dbef145fdbc2816ddb8b9fa6db640746db3e4505db33a2ea
  | 7, 15 => 0xf905cab7f8d693c7f87395f0f85763bff84907b6f7b57b24f7aedcd5f783d16bf766e720f75ce064f71cb87af6a56695f6819ca5f66e5f27f6016e92f5e3b212f4fcfb72f494a606f3e928d1f3c3f0e4f3ba0ee0f3b2c976f3a53ff6f3634fc7f31f4ae7f2d47587f278ce99f264f621f25c94edf25056e8f223f13bf1a6c6a7f147f350f0f93e04f0f52b22f0efa983f0e53804f0c5b5e6f0b3b958ef1d2838eefdf988eeefc172ee9f484bee7470cdee5db8d9ee5c41c7ee587d50ee573222ede010e7ed5c2245ed3c9defece089b5ecd489f7ecbb661cec953893ec4ed445ec296628ebf5478cebba8284eb9028f0eb5b6847eb0a9791ea04f79ae95de944
  | 7, 16 => 0xff8bcad1ff7f6ccdff6babe3fee102d9fed01455fe9edf05fe9888c1fe611dbdfe172c6afe0ccb4cfd9b6b34fd75bc15fd3cf676fd3ce2a9fd3b8b21fcef2995fca4eae2fc79fb90fc098cb2fb619c8bfb48ea22fb3c0fc5fb3400ebfb0763e3faec58acfaebec65fac76612faa06856fa82cad5fa73d564fa4d8e88fa0e9511f9bc3bd3f9b12052f94511dbf906bdb1
  | 8, 0 => 0x11f56dd811aa665d1148f4dd1133706110fb98ac10bf01891088948f1082a12f0fd78a7a0f4b63b70f3fa5900f3ad1d20f0eb80d0e0815b50d82bce40ce9471e0ca67d530c96cc030c8c6ab90c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a09de22d10958a75709362f25090539cd089092cb0833f08107db97c8074f5184072b442106eb5efe069910f8068a02260650719206313f6305dedabf053879fc05133d1404f0cf2c04d9263804c063540449746d0437229602c61e3b029f3d030207384501dbcf08012c952501203cb5011ae94c00e490f200e34df100ddf2a300274461
  | 8, 1 => 0x2993b03c298a64c9294880552946da27292cd5a028c93b4a28c111d327b71d742770017726404a902629e4ba25c7729b254a64ef252c39f924ebbc02247c3e7f2406283b23c8f7f1237cdf7523771c992337f35b22a83ace224ab559217a73ff216a7a5e209f677720413c611f714bb31f6c42e51f598dcd1f233dd11f1de2f31dedaf2f1d29cf891cb620801c4f9d401b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d19cec221198c7073194af0fa18d249fc1884162217d0b1b8179e92531795e897168f19c1165c071915c9f8f41526407d1472a59a14577e26143b447a13f1825713d5d6711398ef5013741cbf13172ba712afea60127e08431203cd3d
  | 8, 2 => 0x3ef803273eeef4383e95daab3e26646d3dc259163d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163c82caf53c5548163c1a0eb13bef7fd43b6409d33ac240543ab903833a93fdb63a5d6d8d39b58883394fb8b4392c4c5d37db8c5937839df3375cae6737392105367490733665029135a63ddb35758c3a353ad8eb351f28e73517af4534f24128340a2dc33380ffa7326090e2322fe9df31cd2cc2315b8c383157935130f8a7682ee480802e8161812e5e87332e5ad0f42dc2dfc42d964cd22d85324f2c6d94d32c6412602c54b4db2b7606152b6edaf12b57d14a2af013f42adb030f2a7f57d22a709c152a4383fa2a134ad929c14690299e18fb
  | 8, 3 => 0x55802c5954faa4b654b439e8547a381d536d36bc52d9dbb35288adbf528823fa5259d3f6520cb61851e8ca485169f3c250f2b44d4f8c4ec84f67b15a4f47666b4f3dc68f4f23b3f54d654bd94d1f0d0a4ceeee9e4c976bcf4c3413564c197ce34beff0934b8bd0864a225d60498946894982a83a48c49ed04881287348729a8748262bfc4824f9f147e83f4847aa86504747e7a84732c7a14719203d460f7327455186bb451cc42c44cc331244bce07c44a1f9124424224d43ce3f7143007ac44299814b4273a13c41f729fd41bedf3841a5e6104157e95441579f7d4127055140fbaa5140e84f8e404f1c0b404bf1994005044c3ff68f7c3f6bf1183f3c6838
  | 8, 4 => 0x6ca5b7746c7230226c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916b6945db6ad2bbe869a020e9696c7d4d68cac957689a8b93687be4eb686b79bd6845dcd767c38335670c27f9668492776673a3f3661c891c65cf86ba65a9e554659bd6d4658d4dec6589e6d0657e3cb1650d0185648b31c7642c250c640b0b2163e0daa3638ebfe4632cf89862e4a824623d59bb61aab76f619d587e616e6cfb611f4c955ffebdc45f42f66a5f0070025ec4e5225e46c38d5dfdfb1f5df314645d9313835d2960755c2d31435b642e405ad63cb15ab1743c5a9e160e592756c658d9d417583fe4dd57b36da45709eed657071c3856f6dacc56cab36256be7b5a566fec93
  | 8, 5 => 0x7eb1fcf27e66cd0b7e1a41d17ddf8e827d8efbe07d7af2fe7cd1c3137c64df8a7c5b23ec7c493b477c29ac4f7bf5a68f7be224367b34b1e67b0410d47a7d51517a73dcc57a72d5957a4f05177a32246e79eac4a478bbf1df789c2ad6775fe21d7703944876f5200b76ce8273769239d8768084537610422375a3384475835276757c98e9757993917524f88674a06e04744b2fc67433b9e773f2d57473c806ee737eae2a7349f8067265fc27724be98d723112c2722f1a60712eded3709f29e0709007b3704437e36ffb47d66ff842d26fe334a96fdfd4706fdeeb236f18262b6efb5b9c6ecdba586def1a866def14606d9071996ce1db266ccba2d86caaddd2
  | 8, 6 => 0x91d4f78c916cbbed9117501e90e558af90bff9e990bdf7529052b663904481bd8fd5b8278f532f108f50254b8f07ff298e53f6198e51afca8e2c693f8dbb17a38d8d8c8c8d7050208cf9d90f8ca08ee28c564a1f8bf9ac1f8bd5dd3d8af104c38aebb8cd8addefd28abc432d8a80765f891d8b73890870db88f3d1a288d9bf0887d44ae6879cb8be878f7c00878bfb77873abcfc85ed797e85a5fba685618e778517eb8785096e75848e7339847d64f5845f52cd84515c6283a2a3aa834f78638338b34d82bdd06b8245fc6c81a0fddb81825f168160916380f8674380bf2f2980a4cea9808328c3805cdfa18059a252800163fe7fd0a08c7f4e6f717f321867
  | 8, 7 => 0xa854886da8249728a81cf1a1a81a4110a7b6a8d1a7b45779a7a52599a787170ba7451c10a7325707a729c84aa6ccf1cda6c36e48a641cd3da6132c8fa5e1048ba595d4a4a570bcdca51d260fa477a994a44f8f04a4219285a381d7eaa2856c09a1f93924a1798e48a0d911b69fe86e8d9f7083209f665d639ed6f20d9ea809f79e87d3649e7fde839ddc40279d9b0b2d9d99e6009d74f3089d5b548d9c702a6a9c5f7a039c2db8489c0081ff9af4a6149a6fb15599e605dd98a02c33988a940b97c1956c971b0b0c971576b396bfd52d96207c3895f6170295a5e4029575775e94ba15be94354ce09422854893ed392e936e5d7d92e0a5cc92b76c1d92239134
  | 8, 8 => 0xbc61b383bc493651bc358b80bbe65413bba1d803bb004d94baf6b536bac7e909ba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8e8ed7ab8d96746b8a6039ab883a0bab873dd03b77b7096b7687b7fb6ad522db5f3d32ab5c96880b55cf615b4ca53c9b428e0a8b4005fd8b3a73663b36f1e86b359fd8cb30751c1b270e6dfb21132e4b1835a13b0def860b02a5e0aafe6373aaf18598aae320383adeac070ade478c5adb40031ada8e087ad59fbe6ad0ecbffacade3f4ac905a35ac88f15aac6a2aeaac4113c9ac36fad4ac0707d9ac03c689aba72f48ab8343f3aa8f5ebaaa0ea173a9dcb0daa9167427a8b166afa87d0737a86d7689
  | 8, 9 => 0xd18f0176d1866965d170931fd134612bd0a04b2ccfe6bf07cf2bfc21cf1e1ca8cee4c0d7ce88a557cdfdc547cd75390ecd221a8ccd087d4bccf611f9ccaea0ebcb56f0a8cb4cccc0cb0bf4d2caea6e3dcaada87dca5fb61aca247a61c9eba3e0c9dc7472c9a9074bc89dcc01c88e04d1c8056c20c7d6cdfec7ca2bc0c7b2b977c74fc98cc749d4ecc6961c3bc665ab70c5d12534c5bd75a7c5abd254c550af1cc4fea445c4724e40c401c7bcc3c94e1ec35c2706c31a71ffc30c1d85c2938dd3c28895cfc25b793ec1c961a3c1c7c6d9c1a17268c188a4c0c007f3c7bffa6377bf932072beaa9bedbe46a967be447e4cbe3cff8dbd29a123bcfc50b1bca76cc7
  | 8, 10 => 0xe955a311e90c618ae905cf20e7f270b6e7b46f4be7919837e6c9add1e6b6c017e646e807e642a797e6004226e5b9d19ce5b3348ae5443967e4f1973be4c3df4fe48b24f7e39c45fae2b31bb3e2699555e1f7d916e1daa23be1b418c1e11b01c6e079795be052c65fe02ff8c6e0197569dfdc66f4df7e4a35df632782df3041e7dd999779dd4e61d9dcda0277dcae7700dc400327db9620ccdb22e5a3db194a79daaf06cdda67937eda3e4308da3bba91d9d02d79d980a4dad962ace9d8bf007fd8a058a1d866e599d85ec19bd7202886d714b7dfd6cc961cd5a17579d5785759d56e1b5dd4a1fb70d4950c5cd4029aa7d3261dd9d2ffd68cd220727dd1d1994c
  | 8, 11 => 0xffdc5800ff42f187ff1600c5fe2600bafe120a71fdcbb131fdae81a5fcd07d12fc481500fc1715cdfbb7c077fb7f6cb6fa8ae9a3fa15893bf9f4cbb4f9305a69f8213c27f7e6f7f4f7e43a7df6ba45b7f6b1a46cf6775773f65cc7a3f65a6128f589f083f50052a3f4eb2b32f4ea3e47f4d53b27f4a87c20f4985f28f3481209f2d2750bf2cdd8a2f2806609f16dda4df110d2ecf0fa02bdf0f93e04f0cb414af0ca0198f0c94cbff0c1a738f09d6ea6efced22eefa70086ef56e089eef0d408ed4cb68ced407379ec4d3744ec49cb77ec02065ceb9a0147eb94363ceb693e5bea35130de9c11186e9b49d18e9b0e5b2e98d012e
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47dec9a6b6dac79d07d292fa8ecd087d4bcbc2a3a1c439c78cc2f82f95be137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35e7a48b85c4f4d0e586cdc5d3f2081f13dd5d1c1343d60ba227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x9510081800000000000500000981048080000460152020045440450c000000364402000000184304818000026141206000009815481801c4058403000076440450c0000d945514300000000010041c0000000401080016440450c0000001001220600000401508000000000000030000101100800001641040300d9454404510000000000041050037484100c000000000401050040440048c0001c861500302000000010040c01011000e3000005901100c000000000000040040440028c00000000000001
  | 1 => 0x161008000000000000080070059450c000016210403000000101038800000040406200000018810480800001000a2000005840028c00011c15440300000001610081800000000000200000585048180000160152060015416100c000099101143000000040028818009c1544030000058c5100c0000004644020600000164008000000615002020036440450c0000551000a30000714d5100c0000000208420200001185048080000364402060031440028c00000000000007001000e048c0000004040a200
  | 2 => 0x30441800000010010200000000000180000425082000000000100418000006514200000000000002400000005510600000060388000000000000000000184404800008410012300000009805481800161001230000000400388000000068402000075504100c000040028123000021040038c000000654402060005840038c00000031040200000001a100818000065440200001000a038c000055100123000075484100c0000c510012300000004004880000001000e206000010104880000551000e300
  | 3 => 0x5441800000008410600000000284080000059052000000016008800000021484200000008404880000000000e1020000115450800000000006102000000e048800000015454200000001604880000002605520000000400188000000364942000000000100400000001812200000005800880000000000c102000000002840000001649420000000001044080000210402000000000210408000046494200000010904880000000000e100000005945080000000000e106000000020041800004140a200
  | 4 => 0x1603880000000001210000000160188000000620162000000095038800000060055200000010510080000000080a20000000410388000000000161020000000314418000036514200000018425480000002544020000000551008000000624162000000095018800000000015102000000045040000003240620000000c510080000000001210600000000184180000064062000000016410800000000141102000011502880000002140e2000000104100800000000104106000011500880000000580a200
  | 5 => 0x16314800000010114200000010541080000001540a200000000a0388000000354402000000055008800000000008102000010503880000000080e20000000c502880000000001610600001050188000000314022000000002018800000000006100000009504880000004544020000000c9048800000010412200000018041480000000000210000000000284180000000c91060000184058800000000101100000008504880000002651420000000000484080000001411060000016204800000005915200
  | 6 => 0x16434800000005909200000000040041800000180a2000000081048800000045412200000018420480000004340a20000001850588000000600c5200000000015040000004240a200000010d00880000004244020000001090088000000001001000000000250400000032440200000000a048800000041412200000008103880000004540e20000000020488000000058552000000000008418000025494200000000005840000006041620000001150188000000064942000000000354400000000015100
  | 7 => 0x21440000000011510000000001544000000001081000000000410400000041402200000018025480000006401620000001910588000000634162000000084038800000063115200000001625480000004240e2000000016324800000005841200000010d01880000004240620000000550488000000058852000000016404800000031412200000009502880000003240a2000000095008800000032402200000001642080000001540e200000010d1008000000154062000000016210800000031406200
  | 8 => 0x434400000000041100000000031440000000008110000000004144000000000c910000000003044000000000841000000000254400000000109100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 50 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1602050241007000180a04010080602008000000
  | 6, 0 => 0xe870041b010682e020c8083000010502e120b00004150a04c241100040000f07034040c
  | 6, 1 => 0xb8000a040b4042c158a81c290f0005027098404c25120383c231100042001007c041e
  | 6, 2 => 0x86e2e0c0083c021b0784a35110881a1e1a03404050f0cc6402000c460001784c3202
  | 6, 3 => 0x680800000a088260d0c9007e3e0003804021e8f0760e19000001d1d0e47002070c83a00
  | 6, 4 => 0x19930964a080083200248001c00240083a02170780000239188a020f110861d21008821e
  | 6, 5 => 0x110cac2200154305429948002e1a000001e0a0081a0001024a2500113c9c00000743c4d
  | 6, 6 => 0x2
  | 7, 0 => 0x1188040211078c23e1100804602f978ba5c1116c005a0f164ac58001581c00070080057
  | 7, 1 => 0x11158b26f1c1b87c00369b0000e358780400111a800693419ca2660f158ac65000fcc863
  | 7, 2 => 0x3c0e8005d2f958b67734808447631158ea741f0883a730019c6872388008634380004400
  | 7, 3 => 0x3303800810f1d41c631d9f9005b3f9f800560015c0402001f400003e038f61e3d1e4dc0e
  | 7, 4 => 0x2e9c0045f3a800000045224c4021fa20b287431f8ac0042a11061e0f078cc510704c4482
  | 7, 5 => 0x4a9fd28930017c445f33809243e48958b290001891e6107238d0002b1591a8c458388600
  | 7, 6 => 0x2ca280075379753a004e1d8003e2b26c44004d078040200264685d0ea6004172da5d2c69
  | 7, 7 => 0x7008ac340015942a00027c7c562e8893c022ca0804562c988f05d1f1acfe823595cb28e
  | 7, 8 => 0x1228ce7b53a38007e4a97d4c775280868a400001464300288000007088fe4111255046e
  | 7, 9 => 0x54808acab4a809545b0016468991f88868002b20130a92d00044222e87404a8111ec0a3e
  | 7, 10 => 0x9140201158dc024a00068004187922770110d5e0257078261e072b4446a561bc4468
  | 7, 11 => 0x2f8396aa407008f6b40000004220008966b2010d162b0519d41c131f1cc447e00008040e
  | 7, 12 => 0x2e0743c000980976022f15968ba5ca29703e2b00900003388804b72b1d004585b16c00b4
  | 7, 13 => 0x1a1f40a8b002f53c0000260b4001f144ba004a22000564880844345e159061e1124d4822
  | 7, 14 => 0x610003cc13e8e1800239078681e0f0757e224e800443f31af8006a0f1f800680f1584402
  | 7, 15 => 0x6600196a91100994c94188910220f07804c836290ac22000018e89630018ac44f888aac3
  | 7, 16 => 0x49888b696348099eb1012a5007611008680e00339105d669a43c004c168000e2d9ec0000
  | 7, 17 => 0x2b001a256010fc681e3ea20acb60708804640f1a9064345878107119008aa7807008bad0
  | 7, 18 => 0x5a3607c1d6b8f8b05651964da1e2b358ba0007355225b6a34c008b69008a25c37ac0ac5f
  | 7, 19 => 0x4eac512020f24500d91a1598c22000001c8e418207000391ccba3e3d800ac5d00164b682
  | 7, 20 => 0x331b4ba000f078c6344fad8c4564480044561f0d044dc459e8041e010752c026db684400
  | 7, 21 => 0x219c0685d0c97444b60017dbe2200324000201000440e11079269100189bcbb4596dba1e
  | 7, 22 => 0xf3853a0e01009c002000081c672c888fe1e1c1e03ca32c8fce4745d9557a00000095202
  | 7, 23 => 0xf0098c692e80000bd4f27c10002ab4800e23f8881ccd2b00044c20f0881c571f04d9202
  | 7, 24 => 0xf2d8040e3fb3404202ea7cecdc2b2d0ac220e078e6c945001c8002b1587cb144001c655
  | 7, 25 => 0x107952e62888968737294d3c002ca08001e001712671112ed8a7a55008ac38452887ebd
  | 7, 26 => 0x110001c00000d0b6ea071643c6937015d21e011b404e82cb19c67737889ba890039d1695
  | 7, 27 => 0x2b008acc26c8092c671f0fcea7d1a008eca95b008047b39889d6026c80804892b1453a05
  | 7, 28 => 0x39229681e01220687f3407844562f808d6562cad00400001e176672b3b4c49f76158aa80
  | 7, 29 => 0x4a0091c0279245e2f00000800ef4b22c7e7f0033560665a1581c002b10ddc8e31809921e
  | 7, 30 => 0x51314ac566114404860019c44b42b1d0441e0f24400583f3753a430000844702b1c504f3
  | 7, 31 => 0xb61e7b3d4ae567a325041200009105636a28f43e110883c220f088d0960427c441e
  | 7, 32 => 0x7d00160920100044d901001f2560033948582b3343c0000078008a7c1cc44b83087904f7
  | 7, 33 => 0x57008ac89
  | 8, 0 => 0x7e8783c5d2e800acc558190d65853000acc17e175605d001654c1e323ec3c8a2b1596002
  | 8, 1 => 0x2e9acde5d11174006f53038ba563200160b032401fec500008ba8a1a3f93c5d1a1918a00
  | 8, 2 => 0xa04c55500001032b0d07c22320f8d60e2e9e068022ea36041e550d1fcb4581da0200
  | 8, 3 => 0x6015a04344f0d0ba5d629f8d6a64f410ac5f58088bab02e965546f7f2a5fe6f4f1ac441e
  | 8, 4 => 0x62a783cc54b1e07c568008869053b1ac005d6297468cf4b410689e00305549e600d0c834
  | 8, 5 => 0x2b208010383158005d359760a22530898a0e8316560002b28c046b4f158ba565a404ac56
  | 8, 6 => 0x4b41c44c10717512fd0025608563b314ba2237bf1f6342e99c685d00174c85d1f0880434
  | 8, 7 => 0x8480a066b1a08912000f41468003797400a9323fc68a92e8d203087eac0de5658038f09e
  | 8, 8 => 0x2b2a9687601078fe640f0013d094b088005633975601e1117cde224f1911aaa000d0ba5d
  | 8, 9 => 0x470d0c8c07e0d2047d608d0d63482958005d821ad60563c1a444fc5500844b407354ba56
  | 8, 10 => 0x22550222eac2007d1a19cc8ff3b158685d1a1bc3c9e00174acfd67a793c5d2b08804b0
  | 8, 11 => 0x2e800ac562f9758a022e889f81e4b189605d1a1ad1c8d80079682282a28445d849e20256
  | 8, 12 => 0x54959fc5d3e965fa222e801f6563f958047f58174446901304c4642ec20b3062b2783cc5
  | 8, 13 => 0x379ad3c6746aa804c551b0069021a0d0ba5d55078041e2b0d12c9e823160e34838d0c8ff
  | 8, 14 => 0x2e808006b5a078fa342e975f602112293c0034c00000247088ba6b2e9bc005d0117552cf
  | 8, 15 => 0x62aa8de027d9893c000f31560346ab541cc0810d1fc5d0f2260c3444c10cf084f000005d
  | 8, 16 => 0x3f878d61e3f808d6565500a0e02801740000580020c8e2faa8d6a3110d0be621a33d680e
  | 8, 17 => 0x3c078deb0010d0fa22012a9fb0600424446f2e8d0ac1e1107804b0071a4046b628781c22
  | 8, 18 => 0xf0d0ac8a000018a692ec1cc80081c2068342e8d18aa3321754c002e95960fb358083c1e
  | 8, 19 => 0x1000680e00404d6a60f0883cc52b2a8ac001a2a91a7d6283868d547078ba8a07314005d
  | 8, 20 => 0x1174de898488952343787960024700954340140cba002e9bcba224500800c5678d03c5d
  | 8, 21 => 0x7f9acde007f2243c1e58420ba6b011a58a5f010893c622eaa8445d6aa784402110d14602
  | 8, 22 => 0x35800baaa84a7a025683b14685d551758a002fa8c00622ec153c64011fcba00580886822
  | 8, 23 => 0xfc11000ba342eaa610000f0d18a5d2e9bc44344f038446b3f974680e2e8f8c856
  | 9, 0 => 0x5d2e8d068562b174ac561a158ac5d2b158ac562b158ac562b174ac5d1a158ac34
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 3 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 4 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 5 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 7 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 8 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 9 => checkCutEntry dom_109 roots_109 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_109 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 92 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 92 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 515 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 515 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_368 : ∀ i, 368 ≤ i → i < 376 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 368 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 376 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split z8_336 (range_split z8_352 z8_368)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938462301229695606915645440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [3, 10]⟩, ⟨.or, [13, 6]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101504__k11_aux

theorem PEqualNP.Outside.V_meta_101504__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462301229695606915645440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462301229695606915645440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101504__k11_aux.upper, PEqualNP.Outside.V_meta_101504__k11_aux.lower⟩
