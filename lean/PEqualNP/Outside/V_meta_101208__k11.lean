import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101208__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xfffffffff0f0f0f0f000f00000000000fffffffff0f0f0f0f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_87 : Nat := 0xff00ff0000000000ff00ff
def goal_87 : Nat := 0xfffff0f0fffff0f08080000080800000fffff0f0fffff0f08080000080800000
def roots_87 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffffffff0f0f0f0fcccfccc00000000fffffffff0f0f0f0fcccfccc00000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffffffff0f0ff00f000ff000000fffffffffffff0f0ff00f000ff000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffccfcccff800000ffccfcccff800000ffccfcccff800000ffccfcccff800000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffff0f0fffff0f0ff800000ff800000fffff0f0fffff0f0ff800000ff800000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffffffffff0f0cccccccc80800000fffffffffffff0f0cccccccc80800000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffffff0f0ffccfcccff000000fffffffffffff0f0ffccfcccff000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffffff0f0ffccfcccff800000fffffffffffff0f0ffccfcccff800000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(4, 68), (12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 68), (64, 96), (72, 76), (72, 104)]
def r1sG : List Nat := [4, 12, 12, 32, 36, 36, 40, 40, 64, 64, 72, 72]
def r2sG : List Nat := [68, 44, 76, 96, 44, 100, 44, 104, 68, 96, 76, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79217050804292, 79319660250208]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8cc6037f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafacd6577fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_87
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 70), (7, 23), (7, 71), (16, 80), (17, 81), (18, 82), (19, 23), (19, 83), (20, 84), (21, 23), (21, 85), (22, 23), (22, 86), (64, 68), (64, 80), (65, 69), (65, 81), (66, 70), (66, 82), (67, 71), (67, 83)]
def r1sG : List Nat := [4, 5, 6, 7, 7, 16, 17, 18, 19, 19, 20, 21, 21, 22, 22, 64, 64, 65, 65, 66, 66, 67, 67]
def r2sG : List Nat := [68, 69, 70, 23, 71, 80, 81, 82, 23, 83, 84, 23, 85, 23, 86, 68, 80, 69, 81, 70, 82, 71, 83]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [73697664127044, 73749002404944]
def xsM : List Nat := roots_87.map (· &&& dom_87)
def goalM : Nat := goal_87 &&& dom_87
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x336d1ec5
  | 5, 0 => 0xa038f174
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc0000000000cc00ccaa00aa0000000000aa00aaff00000000000000ff0000f000f00000000000f000f08800880000000000880088ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 88 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_87 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_87 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_87 == dom_87) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_87 goalM u ys) : RunD dom_87 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_87 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_87 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_87 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_87 roots_87 goal_87 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_87 goal_87 := by
    have h0 : isConstB dom_87 goal_87 = false := by decide +kernel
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

end S_87

theorem low_87 : Lower dom_87 roots_87 goal_87 6 := S_87.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444000044440000444400004444, 32, 34)] (by decide +kernel) (by decide +kernel) low_108

namespace S_124
def pairsG : List (Nat × Nat) := [(4, 68), (8, 24), (12, 28), (12, 44), (12, 76), (16, 24), (16, 80), (20, 28), (20, 84), (32, 96), (36, 44), (36, 100), (40, 44), (40, 56), (40, 104), (48, 56), (48, 112), (52, 60), (52, 116), (64, 68), (64, 80), (64, 96), (72, 76), (72, 88), (72, 104)]
def r1sG : List Nat := [4, 8, 12, 12, 12, 16, 16, 20, 20, 32, 36, 36, 40, 40, 40, 48, 48, 52, 52, 64, 64, 64, 72, 72, 72]
def r2sG : List Nat := [68, 24, 28, 44, 76, 24, 80, 28, 84, 96, 44, 100, 44, 56, 104, 56, 112, 60, 116, 68, 80, 96, 76, 88, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [79217050804292, 79388852885584, 79388381288528, 70592760392772, 44033218987052, 79388379726944]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd53f2fe8966cf63a883076ed6946ba64
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888000000008888888800000000000000044444444444444462002200220022002200220022002201111111100000000111111110000000088880000888800008888000088880004040404040404040404040404040404002200220022002200220022002200231111111111111110000000000000000
  | 0, 1 => 0x11111111111111111100110011001100
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x438205352705643525432105
  | 6, 0, 0 => 0x435205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00ff81fffff80e03c07fe0003c0f001836747f1fc3f80000
  | 0, 1 => 0x1f8701e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c00fb80ad2bb85e97d27fe084bd0f313876747a1683fd4b51
  | 0, 1 => 0x1ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xb01a8540965ff8fb0db77178
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (6, 38), (7, 23), (7, 39), (8, 24), (9, 25), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 24), (17, 25), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (20, 28), (21, 23), (21, 29), (22, 23), (22, 30), (22, 54), (32, 34), (33, 35), (36, 38), (36, 44), (37, 39), (37, 45), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57), (48, 50), (48, 56), (49, 51), (49, 57), (52, 54), (52, 60), (53, 55), (53, 61)]
def r1sG : List Nat := [2, 3, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 18, 18, 19, 19, 19, 20, 21, 21, 22, 22, 22, 32, 33, 36, 36, 37, 37, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 52, 52, 53, 53]
def r2sG : List Nat := [34, 35, 38, 23, 39, 24, 25, 26, 42, 27, 43, 28, 44, 29, 45, 30, 46, 31, 47, 24, 25, 26, 50, 23, 27, 51, 28, 23, 29, 23, 30, 54, 34, 35, 38, 44, 39, 45, 42, 44, 56, 43, 45, 57, 50, 56, 51, 57, 54, 60, 55, 61]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [58338861783084, 58339230881815, 20955836192791, 21119044952599, 57235055253804]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 2
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x769d114043414496
  | 6, 0 => 0xee12c54dd43a869fb91fed18b03b1c5f69904ec969742fbe5a785beb3e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555555555555555f0f0f0f0f0f0f0f0cccccccc88888888ffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0a0a0a0a0cccccccccccccccc
  | 0, 1 => 0xffffffff0f0f0f0f0f0f0f0fa0a0a0a0a0a0a0a00000ffff0000ffffaaaaaaaaaaaaaaaa8888888888888888ffffffffaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432655432105
  | 6, 0, 0 => 0x3260ae64320ad643260c64260ab643260a6432609684326064326076
  | 7, 0, 0 => 0x43260a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x331cde46999a5f003cfc07f81c000000386061afffff00000000ff000fff8000000fc00007ffe0f003c1806601800000e3e7879f
  | 0, 1 => 0xffffffff0ffc303f807e3c00301806601800fff0007ffffcce321b96665a000000386061afffff1b96665a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x331cdc46999a5f04bcfc87f81c55257abc7071ffffff82455517ff900fffaaae8aafe8553fffe0f04bcb887701c55257ebe7879f
  | 0, 1 => 0x7dbaaae80fb43037807e3c043038866018006ff00055517cce323b96665a442122b86061afffffbbd7775f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00ff0000000000ff00ff00, 16, 24)] (by decide +kernel) (by decide +kernel) low_87

namespace S_119
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 68), (5, 69), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (16, 80), (17, 81), (18, 50), (18, 82), (19, 23), (19, 51), (19, 83), (20, 84), (21, 23), (21, 85), (22, 23), (22, 54), (22, 86), (32, 34), (32, 96), (33, 35), (33, 97), (36, 38), (36, 100), (37, 39), (37, 101), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 116), (53, 55), (53, 117), (64, 68), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 7, 16, 17, 18, 18, 19, 19, 19, 20, 21, 21, 22, 22, 22, 32, 32, 33, 33, 36, 36, 37, 37, 48, 48, 49, 49, 52, 52, 53, 53, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67]
def r2sG : List Nat := [34, 35, 68, 69, 38, 70, 23, 39, 71, 80, 81, 50, 82, 23, 51, 83, 84, 23, 85, 23, 54, 86, 34, 96, 35, 97, 38, 100, 39, 101, 50, 112, 51, 113, 54, 116, 55, 117, 68, 80, 96, 69, 81, 97, 70, 82, 98, 71, 83, 99]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [73749002404944, 73895034233440, 72662577008964, 73895236346464, 71696209367621, 20921915032599]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 1
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x186848d8
  | 6, 0 => 0xff3818ebe1bfe3c0d3ddc97064980b294c026c32467828753c11297614650098
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00aaff000000ff000000ff000000ff0000880088008800880088008800880088ff00ff0000000000ff00ff00000000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccff000000ff000000aa000000aa0000ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00aa00aa00aa00aa5500550055005500550055005500550000000000000000ff00ff00ff00ff0000ff000000ff000000ff000000ff330033003300330033003300330033a000a000a000a000a000a000a000a0ff00ff00ff00ff00cc00cc00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x4632e064632d06c4632764327b064637a06463290646387064632506
  | 7, 0, 0 => 0x4632706
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe38cccc1b9728003fc03ffe00e000000038708003fffc00000000f0f0fc07f3f0000038f9f3000cc001b9003ffc000000000
  | 0, 1 => 0x3fff33306e5ca1c73333e468d4003ffffffffffff00ff0007fc0fffffc7060c000c0c0180723ffc00038f9f3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe38cccc3b972924bfc03ffe40e0044442b870a493fffd04893249f0f0fc87f3f015557af9f3492ee00bfd903ffeaaaa5972c
  | 0, 1 => 0x3fffbbbaff7ee1c73333c468d40015555a68d3b6d00ff0006fc0feaaa85060c208c0c0388723ffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xeda32f297751cc3666c2c4d10803c1fa
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_87 roots_87 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x44444444444444444444444444444444, 32, 34)] (by decide +kernel) (by decide +kernel) low_124

namespace S_127
def pairsG : List (Nat × Nat) := [(2, 34), (3, 35), (4, 68), (5, 69), (6, 38), (6, 70), (7, 23), (7, 39), (7, 71), (8, 24), (9, 25), (10, 26), (10, 42), (11, 27), (11, 43), (12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 24), (16, 80), (17, 25), (17, 81), (18, 26), (18, 50), (18, 82), (19, 23), (19, 27), (19, 51), (19, 83), (20, 28), (20, 84), (21, 23), (21, 29), (21, 85), (22, 23), (22, 30), (22, 54), (22, 86), (32, 34), (32, 96), (33, 35), (33, 97), (36, 38), (36, 44), (36, 100), (37, 39), (37, 45), (37, 101), (40, 42), (40, 44), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (48, 50), (48, 56), (48, 112), (49, 51), (49, 57), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (64, 68), (64, 80), (64, 96), (65, 69), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107)]
def r1sG : List Nat := [2, 3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 17, 17, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 22, 22, 22, 22, 32, 32, 33, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 40, 41, 41, 41, 41, 48, 48, 48, 49, 49, 49, 52, 52, 52, 53, 53, 53, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75]
def r2sG : List Nat := [34, 35, 68, 69, 38, 70, 23, 39, 71, 24, 25, 26, 42, 27, 43, 28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 24, 80, 25, 81, 26, 50, 82, 23, 27, 51, 83, 28, 84, 23, 29, 85, 23, 30, 54, 86, 34, 96, 35, 97, 38, 44, 100, 39, 45, 101, 42, 44, 56, 104, 43, 45, 57, 105, 50, 56, 112, 51, 57, 113, 54, 60, 116, 55, 61, 117, 68, 80, 96, 69, 81, 97, 70, 82, 98, 71, 83, 99, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107]
def mpG : Nat := 0x1fffffffffffffffffffffffff
def pool6G : List Nat := [45145665848364, 21213099595856, 58339230881815, 58338861783084, 45307930286124, 45402355409504, 81424680837444, 58338912114732, 41004743548996, 82691329368672, 81424310292804, 45137074201132, 81587454944096, 44041857475372, 82528490826820, 45145664530988, 21213535035472, 82528490756164, 20956408988695, 80492238346832, 82691259909216, 21213099595810, 73698038524998, 45145664002092, 16557352163352, 82528487366736, 73697664127044, 81458605922640, 82528116888132, 80492238348896, 45402353452128, 81587889594692, 82691258532944, 81424680771652, 72795656823392, 80324802582340, 82691378913888]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 15
  | 6 => 177
  | 7 => 870
  | 8 => 556
  | 9 => 42
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x13b665a
  | 5, 0 => 0xca8016679aac4d7699d0a4e3933aee877f763c0767954e575af74f5a592d65603f8fd56433bbbb7930849d6419fe48f6161ed33215183d820641cd5e
  | 6, 0 => 0x5b59703c595df94a55e86c63536974c0513321174e24d7f34bf1aee64b6641cb4a219f0049cea69a49c8916c473cefe14458a08644201b5f42c847e8423a03bf4022636a3de272bc3d4872d337085ea536a4040535698cf6348b5ed933418bff330717fa31f1bcc72ffabd602f7383fc2ed003292d405aef2bd02d1029b865a728bbb52327853c9a23fd6776234094281e83de8b1861ce9517f2b00e177abfd5155b36d01410899b138c8fe81347adab123791b911bfa1801142a3c91136291810fda3f1108aa54d102c18bb0e0cefa30d5387380c34d17a0c0aa70a0b2e3bca0b06712d0a0a612c0656a55705bb85b604e30ae4044f42d7034fd5a00229d7b0
  | 6, 1 => 0xa8db01a6a89f4905a87fb49fa81e5b5fa6dd04b3a53d4025a52f0c9aa51cbb86a4086779a2c654b69fb41b4a9ed70be79da5a1ca9bcb7fae9b79a869997633fc97e6d0f597dba3e197b7058b9788b2ba97019c0f94a7ca2194105b5193d7d62a9187cb7490d1297490c15e3b8fddd0fb8e6871908cf978fa8ce4919e8cdb9e198be311268b063fe68af02cc68947bea488658e88875ef8d886bde1327fb2782b7fac04867e59e26a7c9eb32c7a56fafd79655689750b3c006e835cb36dbbdc706c98623c6c54ebef6b8e51c169fbff44692f0fda67c873b36734ba346591043d64601144645d14636340799560f5024e5e6753d35d1362615cc5d5755bde2c91
  | 6, 2 => 0xfcd845f2fbef1b98f489de4ff4683676f40e4e07f284d521f24c4ffaf1880c5bf0ac0851edee1bceecf6d787eb74a76eeb2ced8dea0e0b47e8fc8c8fe827253ce4eb9070e2006013df79e814de693162de26f1fbdc6dce7cdac7f6acd9f164cfd9acb87dd7b5a5dfd4de398dd2ab1080ce37467acde69754ccb01326cbba35a4ca6331aac6df0765c191dc95c18ae8febb02db3fb6b1f09db5464d10b37623b4b356ee74b17c0a3bb01bc9eeaf8fba4eaf85f283af7516bdad522c33ad3ff7daa9cad42e
  | 7, 0 => 0x13207f3a124735061217d2181217d09b11925abc118e29a21101aadf109bab8d107ee1451066cc86100cd8310fd601ce0f944e600f69f3ba0f65f0c00e9ae28d0e6baf640e4427690e150fb00e0908ff0dffa8a60d933ef30d65691d0d6560e50c51f0e90c33e2950be4a1d60bda75390b2abbb60ac3c2f00a932da20a8a9ccb0a8682730a5779500a35e04f0a15f3e709e815d909cbe13e098f4acd098c97f20970b1fc089a90f1085c6611080ed28007d0f22205e8b3f905def4ab05b0d54a05809f5705796cc105018f9104cf7e76045ad5920453a71603747a5c034829b802af43b6022ee106018444850159bde801574ffd0154bd7f00e7463600d83764
  | 7, 1 => 0x26f79415268b581726230f4f252081eb24bed15324a7126b249ed5922457c97323daaaca23cb1bc32304fb0d22fa8dcb21f97daf214186472104ab012048d8cd1febec621faf28531f989a2d1f732c101e15127d1dcbec641dc56f2a1d74b63d1cfaceec1c9ac4421c76082a1c5c82561c1b4f211c0c404f1bf5e1041b8667f21b436b241aa030a61a8dba781a6b8b5c1a6516b51a03af3919d9ebef1964f5ac1939f47c193264b51931313f191b9f8b1907aba91874ded017f3691517ac0ee3175e0d31174d7911173fb097168b241c166030cc15ef054815809823153e33c31475d86e143cdd4213fc2c5113608136134c178f134094ce133976fa13208772
  | 7, 2 => 0x39e24c3539c9e253396a42fd3966426b3904d8403901eade37fe88c437ccf3823636a40f3622a1793610934135fecd0835e429ae35d323af35d2ac593582d567357367963524c51434ed7fbb34e232f434a6bbf3345e181533578265328d461d328181fc31d1db6931d1d33131b3a377316a0d303164e7e831400f673109063e30e7574830dd08bb30dc64e32ffabd602fcc411e2f30353c2eeb9d9e2ee4f9422ea2529b2e5488252de1a7bd2dcef4e22dbddca92dae5fd62d8598e42cc663a72c8965cb2c6000622c32f72c2bebff812bc18b0f2a994cca2a1f19042a02ed9129c92c4f293bf0c2291c0d98290b1ed128e7344628da5ab3289969d02839bed8
  | 7, 3 => 0x4e50438c4dfdcfab4df4c9844daf738d4d66e6e34d32f97f4d191c6d4d0eb2024c5c6bea4bcddd2b4ba9c4c84b9524194b1ddb444af7ca6349485ef24913eded491384b7489aa3a848788c2948471d1647abc88e479ddf1847670017475dfe184755427347524a6845da05c445d8022044d248dc44c5664a449aec0f4458a08644390ab244201b5f43fd673643929960436df6ca43438258428bfec1425cbab841f09bbb41c98f5541bd1b0141972c13405f465d405830e33f8ec7693f66c3a93f0ca2f23efa2cc43ec585cf3e43a00d3dff59f23d98530b3cbe34743cabcc2d3bcbb1963bac22e33adfe3693ab1f0823a9d51493a0ea2003a0b6df039f0f12a
  | 7, 4 => 0x5fd8f5d75fd06f9a5f4173ee5eb76e865eb213725e6720a05e3bffa95e0501665ded0e415dd1373a5db9bdd15cc5affb5c9585755c5ebee25c5a7e655c4dae895bde2c915b6d81d35b3c467f5ae63bb05abeb49d5a7d058d5a7aa1765a3f1ea559913760596bc943595cf186594ea54059193b2859091d7258b923b758163f5057896fd05760a78356e7dcee56cf2e8f5627727b561afe2755e5f96d55d15a3455b2637e55ae76ba556ef3b35533c8e45503964854bedd2253d021ab5374d8445340aefa531d996652ab4345525b20fb52351872522f72ed51bceae651a655f9518a81b5517d032a51397842511534a550f2f6ca50163bdf4f7935564ea8df60
  | 7, 5 => 0x743ee0ce7438f9e27404f1e47387e2537356a80d7318b35072b1571272434cea71d4fb06713c407e710571fe70e66c6970bbaed670abd6ca708c04e070491dae70458156701d973e6edad0276e93a4626e56b5486e1286a16d501f986cf638bd6cd6b5046c9e0db56c7422766c6df3a36c5f0b096c27a52b6c183ada6bca70646bac40aa6b0090816aa1c1416a46781069c67b7369bc5eab69591b7d694e8b3a6931d896683dd69767f8662167f50e0767d818ff67cebcbc679e92206782860067429e4466c92d0466b90421662b945f6622f0a966039e5f6566451d652b1cc06501cb2c64c9200f6462a78563481620630f96c562d1bbfe6252acaa610e0eaf
  | 7, 6 => 0x8a2888ea890b5787884a06e7883da61f87f66cde875bae168724175d86909a6e864c5453858dc14c84b01284845e76be84514fa8834dc40283226abd83134f628311747d82d0c70682cc84d082b4986e828287ca827eba5a81bd6e2381980c588156f9b581474f6180b9fb4580799b188045f2ac802f8b5e7fd2a2f77f1426547ea358697e6066327d814a4c7d58310d7d13eaf27bf5e21c7b9617777b1a1ca07abd7d177a26ad697a1ed5ca797008947956009f78e6336778a547dd785591a877cacf2077a2b06f76db9df976c7934776a18abe762ea21e75d8b59375969a3f754e146e754a326c7548cfc974ffc07c74cdec9b74aa8db574a825d47495ee7c
  | 7, 7 => 0x9f56dc099e176ecb9e0341399de7ba139dd8ccc79d577f529d45d37e9d1992669d11ba299cc5a1d89c780b329c1426b59b8654d09b11dea19b09b9f09aba76649a552cae9a16eac299890587991a769d98d13235984822e498349cdc981dae7297e71a9d97bb0c7997202e2096c5f82596a2bc8f967acd0d96416d5295c8b3d795661f06953a251894c26a99948a098a93f6bf2993f326a29347427392f3344991d9e5f4916784599162ab099110daea90faa97290e07a219094177790864efd9079741d8fe4f7088fab00b18ec594d28eb62a0d8d906a3a8d7bdd3d8d548dc18d20592c8c3df0498bbaf12b8b25766d8ad8f9228ac2f8b68abe55c88a8a0171
  | 7, 8 => 0xaff5525cafc067caafb28417afa095e0af8f98a5af7c2f46af2ac814af24759cae96cd4fae319715adbd74a8adb2e3d5acc4bd5cac76ca47ac2d1129ac1622fbaba21d90aba17a17ab739c09aafa63baaa9420a4a9fb8c69a9f54c86a9de97f6a9be5ca7a8c8c70fa8b2df49a82b1c4ca7f7c580a72a4aaaa70ff54ba6d67604a6c46e54a6971700a664adcfa6572f44a651fbc7a620425ea5fb1a82a5ecd2b1a5df2d46a5c5677fa5b5c75aa5a5b896a54e4523a54b9c4ea48c7509a4775849a4681807a454e127a43f1543a3f43a8ba3e62296a38a8f9aa30fcab5a2d4b0bba2ccd645a2c9a4c2a2b7fc6fa2332987a1805d3ea0a7792fa010f3e09ff35616
  | 7, 9 => 0xc4d19655c4b490a1c40f2df1c3e3d5a9c3c9c30fc3246cf4c1d45efdc18ae8fec18604b2c0e47d7ec095ffadc044f186bf83f7c1bf40bc43bedeba0fbe86551cbe28b754be05d2ffbd95d262bd816734bd5007a4bcb49530bc8a20bebc50956abc30021abbbfc282baf35f39ba7e2584ba700658ba282891ba0d184db9526c5fb9012b50b89a4bd5b88b3d03b86da8c8b855993ab7fd40e1b7abe818b6899df5b5e996d6b5d52153b5c516d5b5b8f130b5a3a0d0b59f532bb58e7cbeb55bb435b4ed1257b41772fdb3dd09e5b34e9dd2b32dd002b30ac071b2df2d80b2d23b4ab20a6775b12eba5eb111bd77b0420868b034ae14b0273f51b01a02feaffe681a
  | 7, 10 => 0xd70bc4e8d6cf9d79d6724d8dd65b3f0fd656cd1ed5e8cc24d5dd649bd56d538dd4da488ed486754ad42cda16d40d082cd40b140fd34d469fd2d081b0d25b7666d240b5b8d21e88c3d1fb2282d1f00881d1a23c66d166f9fbd165bd89d1465216d108534dd0ddf4f4d0563805d03926accfe00e55cfcce651cf8fac33cf007eb0ced644e2ce4ff5bacdef5c5ccc6437cccc34ea2ccbaf31f0cb84bd7ecb761153cb735301cb67d928cb4a570dcb37e1d1cb214f4fcb03894ccad384d9cad1201bcacbbcf3cac3a190ca8cb4aaca5ae829ca260dbaca0183f6c9fd3651c952a32ec94af57dc945605bc724ff77c56d8e55c56630fac5464492c537b917c5186684
  | 7, 11 => 0xe6d8984ae6503b9ae5eb0704e5cf861ae5abbc3ae5a4353ce592816be4bd65a3e4b88c32e4b06ecde49709d2e45e84abe3fe676ce3e5fccbe3e02e5be3d34f31e3c85480e36fac04e2d72b5fe2a2270fe29529a0e263e523e223b97fe21090ece140fea0e1366727e0fa0ef9e0f8803fe0951d45e0560425e00806dadf0681a5deea97d0dee69a17de83f0e0dd749ccbdd5737c6dd17d239dcae06e2dc9f5b07dc8abbcedc71d6f2dc69924fdc53b523dc185a64db8b9fa6db85e04bdb6ae912db4eb506db4036e2db158bf6dafe5c63daa84752da9ae5d0da8e754bd969bdaed92f797bd92b7bc2d8726130d81694bbd7c7e2ccd75359d8d74b9fccd72631af
  | 7, 12 => 0xf6c7e8b2f6819ca5f636bc91f5c805f0f5c285e8f5a8419df53d71f8f4e6690cf4cd8230f3e65ab9f3bad892f3a0b23af3667ca4f34b0992f2f19ae5f2f16e5ef2bc6806f264f621f25056e8f2426102f1f5de14f1e4bf45f1e2f5d1f1b5788ff1116d86f0ffd9aaf0a15c78efeb3a30efc6d38fef90d4e8ef63cd83ef57b508eefdf988eea4a29dedb1d2a7edab5e4fed828e9eed3c9defecfd6279ecf96cd7ecdf4bdaecdbbd2aecbcfff9eca9b022ec953893ec25c5f2ebfa5a3aeb0a8804ea3aa59bea03bca9e9d2a346e9c81d94e99c96b3e98835d8e984d8d0e8900622e84f7ceae7efaa47e7c77049e7ab29c5e7911db5e776c717e75607c9e7132e1e
  | 7, 13 => 0xfff25297ffd28a94ff625247ff07581cfe9edf05fe9888c1fe05eb91fd97ee0efd8d0b63fd5aec58fd1ec5d8fc5978d2fc2a0446fbc92630fbb3eaeffb9fd784fb7b65c8fb7aca63fb3c0fc5fb2c27e1fb0291e7fa88a085fa0eb0fff9b23920f9a96a0df9a1c580f99b5ad2f9807218f8b68fc1f894c522f85bc9c3f8452433f7fd7f57f7aedcd5f79fce03f7716ffdf702fcf0f6e3c7b0
  | 8, 0 => 0x23771c9922643afd21fceae3216a7a5e20d44a1520413c611f598dcd1dedaf2f1d29cf891cf51ab41ca7503e1c60800f1c4f95081b5837d81b2c93f61b23c1681a69146e19adf71319056fde18d249fc1783eafc16d70eee1634e8be15ecdf7b15b7a10e14e4c63814d87607144d75e413b9b29913a62290139e092c13172ba712f68416127e0843120d0f3e12034bf41147512f10cf47f7100673930ea2ab780e6e27760e1b74d10e0815b50df8ccb50d82bce40c5d09e50c51f0e90b0609310ab35a530a7b81a90a6e173a09ba04ca07db97c807a8ecb8072f7f9a05dedabf04e2615e04c0635403c5ab7203b7b653030285c3012c95250067243900274461
  | 8, 1 => 0x3d4090303ceb48163c47a3c83b20111c3a9af68e3a5d6d8d394fb8b4392da8b638bf93663842a06a382406ff379bce5137933a5537839df33758d8c1351f28e73517af4534a6bbf3348ca959346eef693415ef4933fa8a6f333debc03314ca0532ffd8c23271372f32624d2e3229cf8a316461b03158e5f730f8a76830be633530ba657c2fed1c872fb4642a2eeb9d9e2ee480802ecb0af82ecb07db2e5e87332e5ad0f42d9095e52d3767d92d137bb42cfa0dc62cf9bc572c54b4db2b7606152b1fd4852adb030f2a6571862a134ad929ea60202977ee9b2946da27292cd5a026c574dd265163082629e4ba25dedf7425050bbd24582c842433e4f423c3d3e6
  | 8, 2 => 0x5abc8ed05a3189ca59e3bf5458afec95582b812f5648323b5627727b55802c59551bf51d53580fea52f4ce4052c7434052bb119b5193eedc4fd860234f3dc68f4f2eb7bd4f23b3f54ef8d9b44ea4dd984d8b8bdc4d2c78994c976bcf4c5c6bea4c3413564beff0934bc1e32f4b9cd3284a80849f49d14abc4982a83a48c49ed04881287347f169e847aa8650479eb2bf4747e7a84729fcca460f732745c7f056455186bb454ab35b453a4809451304ac44fac76444cc331244542e9c44474d234424224d438943f4431145a4423aaae84210a9cf416b83fa412b806d4129e34b411db98440fbaa5140bb73743fa2db913f565a033ee651823e95daab3d5b3878
  | 8, 3 => 0x75a33844757c98e974a1af3c7433b9e773f2d57473effae773c806ee739aba4d737e3fee731551ac721ca43271e3484c718bd788712e11c7702538916fe334a96ece9a516ecdba586def1a866ddf9bf86dc9ac696d0443e06ccba2d86ca5b7746b6945db6aef6af06aad1ab569214476689a8b93686b79bd67c383356789331866a00faf65c297b665a3f96a6591c77764f452d764f44a9f648b31c763e72fb76256236e6252acaa61c4ca0961aab76f6176ff936145551e61437d3a60de9ed75fe8db155f42f66a5ec4e5225e76f40d5e46c38d5e39d9dc5e2929975e10b92b5df314645d2be6265cf92bd15c5e68305c09abb45bbbe13e5b5f44915b104e75
  | 8, 4 => 0x903fd50c8f9deae28f76f72b8d9f7cfb8d3fc2168cb3aece8c711cae8bf8ef468bd5dd3d8abc432d8a2c30a9896abc1d891d8b73890870db88f3d1a288d9bf0887e97044879fc4ff878f7c00869920c3867a87588679d8ee863e8dca85a5fba68595705b848e733984554d618379858d8338b34d8319792382b4986e82912c5381ae02be81609163815e91d7814eb24380bf2f2980761e008028538a7fc58d287ee8f9c37e64327c7e439ce07e29734e7dbe67387d6c23487cc55b347be7163e7be06ce07b6994847b4f81ea7b0410d47adff66a7a8977857a4f05177a4a86af79eac4a479925e63796de2c77761408c77180559770394487610422375ae762f
  | 8, 5 => 0xaba938e9aaab0016aa2928b5a9ea0ab5a9c4022ca9a9ef92a990779ba90a9eb1a8836763a7a52599a787170ba7325707a693bdeea6762c30a6132c8fa53e5d47a408e3d7a3a5a005a35d48d6a2dc573ea230c1eda22ad984a1798e48a1227608a0580e3aa01ea3699fdffdca9f7083209f3ab2489eece7d29ed6f20d9e80c2f39e6b37349d7dd3be9d68ef7e9d5b548d9d4346a79cf57c319c8471599c5450049ac5a49b9a24df759a1ae87b99f3538199eba47299d191d8999d40fd992615cd98a02c33988a940b9832770f974b55c3971b78fa971576b3969dce769579d74f95244d06943c37c09430861d942e693393ef512a92586433924c0e44916cbbed
  | 8, 6 => 0xcaea6e3dcaa8a944c96f945ec963e4c0c95ae30ec954b4f9c949d226c8755623c7ac80f8c78ef939c669b9e1c5abd254c50d2899c4c3a943c4852277c4724e40c3c94e1ec3b68ee5c3a8c66bc39c7c4bc28f7a3bc249bed2c1c7c6d9c01f313fbffa6377bf043721bea0b357be91cc00be9151c1be47eddbbe447e4cbdfb7090bceb6dddbc25a7b5ba7e2584ba6412eaba193071b917cd8fb8df237ab8a6039ab89cf869b7f3667ab764c07bb7304f88b6e81122b64ac61eb5f3d32ab2eae545b295fdaab2716118b110a28cb0ba412eafe6373aaf3dcd76aea6f46eae9a4c6fae97cbcaada8e087ad414d38ac928002ac905a35ac857047ac4113c9abb93d63
  | 8, 7 => 0xef56e089ef463ff4ee9ef714ee5c5056ee18f3a5ec06ed34ec02065ceb9a0147e9c11186e955a311e86b9dcae81538b7e8083267e7b46f4be739ea6be646e807e60659a2e5439b84e5427ecae4ee52bee38914cee267e2dce24d3f82e231d891e1e9a166e19a597ce174a1bfe08c5b21df333469df14aed6deea97d0ded08536dd55e609dd2676c2dc3c4b8bdbed03a1db9cc1d4da117184d9d02d79d980a4dad92f797bd8bf007fd76b586dd7618cb1d7575791d744e4e4d6324223d56a2110d553ab03d4a2d4acd422d79ed4029aa7d303e22ad0a04b2cd0343197cf7e006acf3c511ccf2a06eace791111cd1d64afcb9ed109cb510693cb4a5d35cb10881b
  | 8, 8 => 0xff86af3aff350b83ff1600c5feb4916afe9888c1fe1aa226fdf39789fde618fefdaf2c18fd95197efd6648a9fcfd74c7fc53be82fc519ce6fc481500fbfa4a8afbd7cab9fbb7c077fb615ed6fa7fc083fa3b72c5f9eda84ff9073b8ff7f40dc3f7e6fda7f7705476f5fca222f5d284e5f589f083f52ca743f4d26aa8f4a87c20f4a756a7f406f4ecf37db4a2f2d80fa1f2cdd8a2f1b3c92ff1551f9cf0fa02bdefd70c9eefced22eefac982cef7f5168
  | 9, 0 => 0xfb97cd91f7e6f7f4f4ea3e47f1b3c92febbf6fd7ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cbc2a3a1c56e85b2c2f82f95b777c4cfb398956eb34acaf8ac905a35aa83b7faa11191f4867a875885e9baae7be7163e6aa6156163e0daa35c4f4d0e4f82f77d4d8b8bdc475dbbe84328eb013dd5d1c136c21e2330be63352efa42272a92cbe4227957f71b37b025158a5a4a120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffffffffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffff0000ffffffffffff0000fffff0f0fffff0f0fffff0f0fffff0f0ff00ff00ff00ff00ff00ff00ff00ff00ffffffffa0a0a0a0cccccccc80808080ffffffffffffffff0000000000000000
  | 0, 1 => 0xfffffffffffffffff0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ffff0000ffff0000ff000000ff000000f0f0f0f0f0f0f0f0f0a0f000f0a0f000fffffffff0f0f0f0ffffffffa0a0a0a0fffff0f0ffff0000fffff0f0ffff0000cccccccccccccccccccccccccccccccc
  | 0, 2 => 0xcccccccc88888888cccccccc88888888ffffffffa0a0a0a0ffffffffa0a0a0a0ff00f000ff00f000ff00f000ff00f000ffff0000ffff0000ffa00000ffa00000f0f0f0f0f0f0f0f0f000f000f000f000ffffffffffffffffffff0000ffff0000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0fffff0f0fffff0f0ff00f000ff00f000
  | 0, 3 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f000000000555555553333333377777777ffffffffaaaa0000cccccccc88880000ffffffffffffffffccccccccccccccccfffff0f0fffff0f0fffff0f0ffff0000fffffffffffffffff0f0f0f000000000fffffffff0f0f0f0ccccccccc0c0c0c0fffffffff0f0f0f0fffffffff0f0f0f0
  | 0, 4 => 0xffff0000ffff0000ffff0000fffff0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0000000000000000000ff00ff00ff00ffffffffff00000000cccccccc00000000aaaaaaaaaaaaaaaa8888888888888888ffffffffffffffffcccccccc88888888ffffffffaaaaaaaacccccccc888888880f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 5 => 0xffff0000ffff0000ffaa0000ffaa000033333333333333333333333333333333f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a000000000ffffffff00000000ffffffffffaaffaaffaaffaaffaa0000ffaa0000ffffffffffffffffff00ff00ff00ff0000000000000000005555ffff5555fffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0
  | 0, 6 => 0xffffffffffffffffffffffffffffffffcccccccccccc0000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffffffffffffff00ff00ff0000000f0f0f0f0f0f0f0f0f0f0f0f5f5f5f5ffafaf0f0aaaa0000fafaf0f0aaaa0000ffffffffffffffffaaaa0000aaaa000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xf0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffff0f0fffff0f0fff0f0f0fff0f0f0ffffffffffffffffffa0ffa0ffa0ffa000000000000000003333333377777777f0f0f0f0f0f0f0f0f0f0f0f0f0a0f0a0f0f0f0f0f0f0f0f0f0f0f0f080808080cccccccccccccccccccccccc888888880000ffff0000ffff0055ffff0055ffff
  | 0, 8 => 0xf080f080f080f080f080f080f080f080ffffffffffffffff00aa00aa00aa00aaffffffffffffffffffaaff00ffaaff00fffffffff0f00000fffffffff0f00000ffffffffaaaaaaaaffffffffaaaaaaaaf0f0f0f0a0a00000f0f0f0f0a0a00000ffffffffffff0000ff00ff00ff000000f0f0f0f0f0f0f0f0f080f080f080f080
  | 0, 9 => 0xfffffffffffffffff080f080f080f080fffffffffffffffff0f0f0f0a0a000005f5f0f0f5f5f0f0f5f5f0f0f5f5f0f0ff0f0f0f0f0f0f0f0f0f0f0f0a0a00000ffffffffffffffffffff0000aaaa0000ffaf0000ffaf0000ffaf0000ffaf0000cccccccccc88cc88cccccccccc88cc88fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 10 => 0xffffffffffff0000ffffffffff000000cccccccc8c8c8c8ccccccccc8c8c8c8cf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffffffffffffffffffffaa0000ffaa0000cccccccccccccccccccccccccc88cc880f0f0f0f0f0f0f0f0f5f0f5f0f5f0f5fff00ff00ff00aa00ff00ff00ff00aa00
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000ffffffffffffffffffff000000000000ffffffffaaaaaaaaffffffff88888888ffffffffffff0000cccccccccccc0000ffff0000ffff0000ffff0000ffaa0000f0f00000f0f00000f0f00000f0f00000fffffffff0f0f0f0fcfcfcfcf0f0f0f0ffffffffffff0000ffffccccffff0000
  | 0, 12 => 0xfff0fff0fff0fff0ff80ff80ff80ff80fffffffff0f0f0f0ffffffffa0a0000088888888888888888888888888888888ffffffffaaaa0000ffffffffaaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffff0000ffff0000fff00000fff00000f0f0f0f000000000f0f0f0f000000000ffffffffffffffffa0a0a0a0a0a0a0a0
  | 0, 13 => 0xffff0000ffff0000ff880000ff880000ffffffffffffffff0055005500550055ffffffff88888888cccccccc88888888ffffffff00000000fcfcfcfc00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0f0f0f0f0f0f0f0f0f0f0f000f0f0f000ffffffffffaaffaacccccccccc88cc88ffffffffffffffff5555000055550000
  | 0, 14 => 0xff00ff00ff000000ff00ff00ff000000afafafafafafafafafafafafafafafafafaf0000afaf0000afaf0000afaf0000aaaa0000aaaa0000aaaa0000aaaa0000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a00000000000000000005500550055005555555555555555555555555555555555ffffffff88888888ffffffff88888888
  | 0, 15 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffaa0000ffaa0000ffaa0000ffaa0000ccccccccc0c0c0c0ccccccccc0c0c0c0f8f8f8f888888888f8f8f8f888888888ffffffffaaaaaaaaffaaffaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffffffffffffffffffffffffffaaaaaaaa00000000000000005555555555555555
  | 1, 0 => 0x5550555055505550555055505550555000000000000000005f5f5f5f5f5f5f5f00000000555555550000000055555555ffaaffaaffaaffaacc88cc88cc88cc88aaaaaaaaaaaa0000aaaaaaaaaaaa0000ffaaffaaffaaffaaffaaffaaffaaffaaffff0000aaaa0000ffff0000aaaa000033333333333300003333333333330000
  | 1, 1 => 0x333333333333333300000000aaaaaaaa00000000aaaaaaaafcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffaaff00ffaaff00ffaaff00ffaaff00ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaffffaaaaffaaaaaaffaaaaaa00000f0f00000f0f00000f0f00000f0fffffffffffffffffffaaffaaffaaffaa
  | 1, 2 => 0xff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000ffccffcc0000000000550055005500550055005500550055fff0fff0fff0fff0aaa0aaa0aaa0aaa0ffffffffffffffffaaaaaaaaaaaaaaaaffffffffffaaffaaffffffffffaaffaa0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffffffaaaaffffffffffffaaaa
  | 1, 3 => 0x8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8faaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0f0f0f0f080808080f0f0f0f080808080f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000fffffffffffffffff0f0f0f0a0a0a0a0ff00ff0fff00ff0fff00ff0fff00ff0f55555555555555554444444444444444
  | 1, 4 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0cccccccccccc0000cccccccccccc0000afafaaaaafafaaaaafafaaaaafafaaaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ff00ff00ff00ff00ff55ff55ff55ff55fcfcfcfca8a8a8a8fcfcfcfca8a8a8a8ffff000000000000ffff000000000000
  | 1, 5 => 0xffffffffffffffffffffccccffffccccffff0000ffff0000cccc0000cccc0000000000000000000000000000ffffffff5555555550505050555555555050505005050505555555550505050555555555ffffffff00000000ffffffff55555555ccccccccddddddddccccccccddddddddfffffffffafafafafffffffffafafafa
  | 1, 6 => 0xfafafafafafafafafafafafaaaaaaaaa00000000ffffffff00000000aaaaaaaa50505050505050505050505050505050aaaaaaaaaaaaaaaaaaaa0000aaaa0000fafafafaaaaaaaaafafafafaaaaaaaaaffafffafffafffafffafffafffafffaffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffffffffffcccccccc
  | 1, 7 => 0xff00ff00ff00ffffff00ff00ff00ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffff88ff88ffffffffff88ff88ffffffffffaa0000ffffffffffaa000000ff00f000ff00f000ff00f000ff00f0fca8fca8fca8fca8fca8fca8fca8fca8000000005f5f5f5f000000005f5f5f5f00000000000000000000ffff0000ffff
  | 1, 8 => 0xffffffffff00ff00ffffffffff00ff00fffffffffffffffffff0fff0fff0fff0ffffffffffffffff8888888888888888aaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0a00000000000000000000000055555555ffffffff50505050ffffffff50505050ffffffffaaaaaaaaeeeeeeeeaaaaaaaaafaf0f0fafaf0f0fafaf0f0fafaf0f0f
  | 1, 9 => 0xaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaafafaaaaafafaaaaafafaaaaafaff0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffff00aaaaaa00ffffff00aaaaaa00ff00ff00ff55ff55ff00ff00ff55ff5500000f0f0f0f0f0f00000f0f0f0f0f0fffff0000ffff0000aaaa0000aaaa000055550000555500005555000055550000
  | 1, 10 => 0xf0f0000ffff00000f0f0000ffffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0fafafafafafafafafafafafafafafafaffffffaaffffffaaffffffaaffffffaafcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8ffffffffffff0000aaaaaaaaaaaa0000fff0fff0fff0fff0ffa0ffa0ffa0ffa0ffffffffffffffff00000000aaaaaaaa
  | 1, 11 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaffffaaaaffffff50ff50ff50ff50ff50ff50ff50ff50000000000000000000aa00aa00aa00aaf0f0f0f0f0f0f0f0f0f00000f0f00000ffffffffffffffffffffff00ffffff00ffaaffaaffaa0000ffaaffaaffaa0000afafafafaaaaaaaaafafafafaaaaaaaa
  | 1, 12 => 0xffff0000ffff0000ffcc0000ffcc000000770077007700770077007700770077aaaaaaaaaaaaaaaaaaaaaa00aaaaaa0055555555555500005555555555550000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbfffffffffffffffff0a0f0a0f0a0f0a000000000000000007777777777777777f0f0f0f0f0f0f0f08080808080808080
  | 1, 13 => 0xfff0fff0ffa0ffa0fff0fff0ffa0ffa0aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0aaafaaafaaafaaafaaafaaafaaafaaaf005500ff005500ff005500ff005500ffffffffff00000000aaaaaaaa00000000ffffccccffffccccffccccccffccccccffffffffffaaff00ffffffffffaaff00ffffffffffff0000f0f0f0f0f0f00000
  | 1, 14 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffff0f0f0f0aaaaaaaaa0a0a0a0ffff0f0fffff0f0fffff0f0fffff0f0fffffffffffffffffffffffffffaaffaa000000000f0f0f0f000000000f0f0f0fffffffffccccccccaaaaaaaa88888888ffccffccaa88aa88ffccffccaa88aa88fffffffffffffffff0f0f0f0f0f0f0f0
  | 1, 15 => 0xf0f00000f0f00000f0f00000f0f0000aaaafafaaaaafafaaaaafafaaaaafafa00000000005500550000000000550055ffffffffffff0000ffffffffaaaa0000fffffffff0a0f0a0fffffffff0a0f0a0ffffffffff00ff00ffccffccff00ff00ffffffffafafafafffffffffafafafafffffffffffffffff5050505050505050
  | 2, 0 => 0xffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffffffffffff00ff00ffffffff00000000ff00ff0000000000ffffffffffffffffafafafafafafafafaaaaa0a0aaaa0000aaaaa0a0aaaa0000cccccccccfcfcfcfcccccccccfcfcfcff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 2, 1 => 0xfcfcfcfcfcfcfcfcfcccfcccfcccfcccffffffff55550000ffffffff5555000055555555555555555050505050505050fffffffffffffffffafafafaaaaaaaaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0aaaaffffaaaaaaaaaaaaffffaaaaaaaafffff0f0aaaaa0a0fffff0f0aaaaa0a000000000505050500000000050505050
  | 2, 2 => 0x5555ffff000000005555ffffaaaaaaaaaaaaffffaaaaaaaaaaaafffff0f0f0f0f0f0f0f0a0a00000a0a0000000000000000000005050505050505050fff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffff00ffffff00ffaaff00ffaaff00ffffffffffffffffffffffff88888888ffffffffffffffffff88ff88ff88ff88
  | 2, 3 => 0xaabbaabbaabbaabbaabbaabbaabbaabbfffffffffffffffffafafafafafafafaffffff00ffffff00aaaaaa00aaaaaa00ff55ff00ff55ff00ff55ff00ff55ff00ffffffffaaaaaaaaffff0000aaaa0000ffffffffffa0ffa0ffffffffffa0ffa0ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000
  | 2, 4 => 0xff00ff00ff000000ff00ff00ff0000f0f0f0f0f0f00000f0f0f0f0f0f00000ffccffccffccffccaa88aa88aa88aa88ccccccccccccffffccccccccccccffff00000000777777770000000077777777ffffffffffffffffffffffffa0a0a0a0fafafafafafafafafaaafaaafaaafaaa0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5f
  | 2, 5 => 0xffaaffaaffaaffaaff88ff88ff88ff88ababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a000500050005000500050005000500050ffffffffffffffffffffaaaaffffaaaa55555050555550505555505055555050ffffff00ffffff00ffffff00ffffff00f0a0f000f0a0f000f0a0f000f0a0f000
  | 2, 6 => 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0005f005f005f005f005f005f005f005fffffff00ffaaff00ffffff00ffaaff000f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5fffffffffffffffffffffaaaaaaaaaaaafffafffafffafffafffafffafffafffaffffffffffffffff0000000055555555aaaaaaaaaaaaaaaaafafafafafafafaf
  | 2, 7 => 0x5555555555555555555500005555000055555500555555005555550055555500ffff0f0f0f0f0f0fffff0f0f0f0f0f0f3333333322222222333333332222222233333333303030303333333330303030ffffffffffffffffffffffffaaaa0000ffaaffaacc88cc88ffaaffaacc88cc88ffffffff00550055ffffffff00550055
  | 2, 8 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffccccccccffffffffccccccccffffffccffffffccffffffccffffffccffccffccffccffccffccffccffccffccfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000ffffccccffffccccffffccccffffcccc000000000000ffff000000000000ffff
  | 2, 9 => 0xfffffffffff0fff0fffffffffff0fff000000000ffff000000000000ffff000000000000000000000f0f0f0f0f0f0f0fffffffffeeeeeeeeffffffffeeeeeeee00000000333333330000000033333333000f000f000f000f000f000f000f000fff0fff0fff0fff0fff0fff0fff0fff0fffffaaaaffffaaaaffffaaaaffffaaaa
  | 2, 10 => 0x3030303030303030303030303030303fffffffffffffffffffffffff0f0f0f0050505050505050505050505050505050000f0f00000f0f00000f0f00000f0f0ffffffffffffffffffccffccffccffccf0f0f000f0f0f000f0f0f000f0f0f000ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf
  | 2, 11 => 0xffffffffffffff00ffffffffffffff00ffeeffeeffeeffeeffeeffeeffeeffeefffffafafffffafafffffafafffffafa00330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc000000ff000000ff000000ff000000ffffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfccccccccc
  | 2, 12 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffffffffffffffffeeeeeeeeeeeeeeeefffffffffcfcfcfcfffffffffcfcfcfcffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffffffffffffffff0f0f0f0f0f0f0f0ffffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0
  | 2, 13 => 0xfffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x40180802005
  | 5, 0, 0 => 0x7030080a1d5020180405008018081601808380060680c0c0200801800160d8081000500018041a0c83940818018082e006020580615040018000d0a04c10005000342410040454000d0803c100e500034180b040014080a01808100060002812020400140007030080a015
  | 6, 0, 0 => 0x18042d040b000c000680c242a040458000d030ac54050430001a06010143a00600034062a078201cc040680c040814001c000d030a80a0814b0001a0901020500060203406020e04400e00068080a21138018000d0309810250030000e0601014482360001c1a060101444c00068180421100018000d03008381f0030001a06010143c006
  | 6, 0, 1 => 0x180405108b000c001b8340c020b8818000d030a80a360730000c021a8901c0060001804080f8b000c000c018541a040398000d15014103113b0001a050b8c04e006000340c34028701cc00068180408198018000d0901854260430003006010c810006000340c2a040c440c00068182e20180018000d178a80a2e0030000c021302058006
  | 6, 0, 2 => 0x340c05040c44ac160680c240204001c000d030a8101f0030001a06150ec10006000185405040c458c0006818043a040018080d018080a170038102c060101438007000340c100404400c0006818042d1c8018000d030a84c080030001a02028884e006000345405040e000c001b83404050b89d82c0d01818041c0038001a060108840006
  | 6, 0, 3 => 0x600c022102000c00068bc5426040018000d091040a080730001a080f8c04e006000340c2a2002000c00030080a221600180037030080a171630001a06010ec1000600018043f0403800c00068180405008018000d090f854080730001a061e84c10006000340c021302000c0006818042d040018000d0300872200030001a060101478006
  | 6, 0, 4 => 0x340c4b1501410c00068082e20138018000d2500810200030001a2f1502040006000dc1a020407c4ec001b8340c02029258000601014722c0030001a06011001000600034540c0282062c00068189047040018000d0301410252330001a450601410006000340c15040a000c0006848200504039800442180c04080030001a060101442006
  | 6, 0, 5 => 0x340c531501410c00030082e20160018000d030a80a520030001a0615020a20060205806020282000e000b0240405040018000d030540a170030001a06150985c006000340c500285c00c00068bc04081000181a06010149e080038340c0202938100070001c1a06010b438c0006808104d138018000d0300898080030001a2f0109810006
  | 6, 0, 6 => 0x345e050409400c0006840b408070018000d030b410300030000e0601164380e60001cb002028701cc002b8485405040398000d030084c2e0030001a06010b45c0060203420050403800e0006818540b04001800020285c4e2c0030001a060115840006000bc5405040b000c0006808aa08070018000d030a80a08233000a802028201c006
  | 6, 0, 7 => 0x34c4130403800c0003008c219070018080d0180810600038281a030300810007000340c022488000c0006818101f180018000d0300816080030001a12178a80a086000580c022f82000c00178080a0816001800042f0080a1c0730002c07030080a1c6000340c020414400c002e81804051200180007030080a5c0730001a5b1501410006
  | 6, 0, 8 => 0x340c020413400c0006818ce05040018000d178a80a080030006e0d03008101f6001980c020282000c000694c5e2a0282180007030080a2432b000c807030080a1c600034041c0f89c00c0006818c613040018080a030080a080038001a2a0285c4e006000340c05108c000c0006818042d0b8018000d0a0a80a080030001a061505c40006
  | 6, 0, 9 => 0x18046c3583800c00038340c02028858001803008341c0730001a2a130204e00600034186a0403800c00050180461040018000d030080a69003000085e15014100e6000340c050b89400c00068180a221800180037068180a171830000c2a0285c58006000340c2a02820d0c00010203e2716001808182180c04080038101a030a82022007
  | 6, 0, 10 => 0x1c00c020289000c00069bc54050400180818030080a170038001a0615014106e60003404260409c00c00068085a08138018000d030080a6d0030001a1b0102022006000340c051c8c000c180680c0c020b801c000d150203e270030581a030305410007000340c2a0292400c000381804050c839800040b00c04080030001a12030a80a176
  | 6, 0, 11 => 0xc2a1302058006
  | 7, 0, 0 => 0x600c0230820ca007001e40e0d030080a1c70010c0c020287058007000340c02041e040007000340c770403840007000340405041d84e007000340c02041d440007000dc1a0202820e8277000340c05041cc600070201c0602028201c0080010c04050409c58007000001a06150142e006000340c0202820e4007001101a03010201c0070003404050e1c44e007000340c050e19460007
  | 7, 0, 1 => 0x340c0202821080070001804050420c5800700034040e170804e00700034ee05040384e007000350402040804e007000101a810101410007000340c02028390000700034120202820e8007000342406028201c257000340c0202820fe0070c0340c7e0101410008000600c02309f41c007000340c0202870ec007000340c023e01410007000340c7b1501410007000dc1a0601014107a7
  | 7, 0, 2 => 0x340c8a1501410007000340c02040451200700034100e100c04e007000180405040c458007000340c88010145c007000340c77028701c007000dc1a0601020ca207000340c820107040007000340c020403840007000180a083a0c05800700060c8060101410007000340c02028210e007000340c02028210c007000340c02040810a00702034060202820e8008000340405041e04e007
  | 7, 0, 3 => 0x350402028704e007002481a06010145c007000340c1502820e2007001900c020282058007000340c1c0708060007000340c020282122007000dc0c0202820222c7002401a06010142e0070003404050409d0a0070001804050723c580070001c1a0601014381170003406061502022007000dc1a0601014108e7000340c024682050007000340c8c1501410007000dc1a8b030080a087
  | 7, 0, 4 => 0x80a083d09c58007000340a1c070c04e007000340c08498806000700034c42a028201c0070001804083888058007000dc1a064b8080a087000192c02028701c007000340c022f82022007002481a060101492007000340c02028b92a007000340c02028710a007000340c02498b840007000340c020282128007000340c770282126007000340c02028841c007000dc1a0202820ca277
  | 7, 0, 5 => 0x1c01a060282060007000340c0204278400070010c1a06150204000702034060202820ca0080b03406060101410008000343602028201c007000340c0202a741000700034120202820ca0070001804054e02058007001741a060101438007000340c024d8201c007000340405498b84e007000340c0202a6810007000dc1a060101410737000340c99028201c007000340c020287130007
  | 7, 0, 6 => 0x1e41a06010145c007020340c0202a8c100080001804050e1c458007000600c02308701c0070010c1a06010b410007000340c631501410007000340ca20101410007000340c025081410007000340a08498c04e00700011402a028201c007000340c020427c40007000581a061501410007000080a083889c58007000180a08328c058007000600461040384e007000180408100b11c007
  | 7, 0, 7 => 0x340c020287042007000340c020429c40007020340602028214c008000600c0230821260070001804050e0b11c007000340c025283840007000340c15028385c007000340c020429040007000dc1a020403840277001e41a060282060007000180405041d858007000340c7e0102040007000dc0c0202820e82c7000080a08138b11c0070001c1a0601014387470010c1a2a028204e007
  | 7, 0, 8 => 0x340c02028641c007000340c020282156007000340c7e0101438007000dd240d030080a087002481a06010142e007000340c0202aa41c0070003412020403840007002a81a0601014100070010c1a06028b860007000180405041e058007000340c2a0282106007000340c0202aa50a00700018040e1708058007002a01a06010142e0070001904020408058007000340c810282060007
  | 7, 0, 9 => 0x355e0202ab81c0070001c1a060101438657001901a061501410007000001a061509810006000340c02028701cad7000180405040b10a0070010c1a0601020400073203406060101410008000080a0e1709c580070020804050409c58007000dc1a060101410957000340c020282158007000101a06010142e00700034242a06014100e7000340c020288d1e00700018100e100c058007
  | 7, 0, 10 => 0x340c2a5981410007000340c2a041c440007000340c020290810007000340c020e044400070010c1a02028204e007020340602028701c008000341202028701c007000340cb2010141000700014100e1809c58007000dc0c0202820ca2c70001904020287058007000340c5e01014380e7000356206150201c007000340408088804e007002c00c02028901c007000dce00d030080a087
  | 7, 0, 11 => 0x34061215014100e7000340c020282172007000340c2a028201cb87001e41a06010142e0070003412020282126007000340c025b81410007000340c2a02a7010007000180405498b858007000180405040b16c007000345405041e84e007000340c02040a040007000180a1c070c058007000340c05042d4600070010c1a060101442007000340c02042d040007000340c770282106007
  | 7, 0, 12 => 0x18040504278580070010c0c2a0282058007000340c0202af810007000dc1a060a814100e7000dc1a06408080a087002f41a060101410007002f01a060101410007000340c050403976007000340405040a04e007000180a08498c058007000345405041c44e0070003406022d0701c0070003404050e0444e007000340c025d014100070203406020282126008000601a060127010007
  | 7, 0, 13 => 0x3081a060101410007000001a06010b410006000340c4b0101410007000340c0202b0438007000dc860d03014103070010c1a060285c60007000dc0c0204038402c70003404083a0804e007020340c0202820c0008000340c2a02820ec007000340c8815098100070001c1a06010701c2070003406022d02126007000340c020430040007000dc860d030080a2e7000340cbf028201c007
  | 7, 0, 14 => 0x1804055283858007000340cc6098201c0070010c1a06028204a007000dc0405040384e2c7000340c2a070b840007000340c05043146000700018fc020282058007000340c821502040007000345e2a01014100070001c1a02028701c277000340c020e1d040007000340c020431040007000340c020282186007000340c02041e840007000345e020282126007000001a060109810006
  | 7, 0, 15 => 0x340c023b0b840007000340c0202870f4007000340c2a028210a0070003516060102040007000345405070b84e0070010c1a06010155200700035042a028204e007000580c020298410007000340c0202a7010007000340c150282022007000dc1a060101410b570003404050e1d04e007000340c8201098100070001804050429c58007000340c020289046007000340c3e150201c007
  | 7, 1, 0 => 0x340c2a350201c007000340c050e08c60007000340c020403994007000340c881502040007000340408328804e007000340c083b08060007000340c053e83860007000001a06010203e006000340c050432460007000340c0504320600070681804050d020e80080003406060128c100070031cc80601014100070001804080888058007000192c2a028201c007000340c02040811c007
  | 7, 1, 1 => 0x340c02041cc40007000340c0202a8c5c0070003516060101438007000340c02028219e007000340c0202820ec007000340c8801098100070000c045a0403858007000080a080889c58007000340c020e194400070010c1a12030a80a087000340c02028219c007000340c41028201c007000340c970102040007000340c0202b34100070003598060101410007000340ccb0101410007
  | 7, 1, 2 => 0x1a0601014420060003404050e1944e0070010c1a060101444007000340c050429860007000352e02028204e007000180405040a058007000340c0202821a4007000180405042d058007000185405041c458007000600c2a308201c007000101a0301020220070001804050e04458007000340cd10101410007000dc860d030080a177000180405040b1a000700035102a028204e007
  | 7, 1, 3 => 0x340c026aa8c10007000600e0601014380e700035a87e0101410007000185405040b11c007000281a060101410007000340c020285c40007000340c970101438007000dc1a0602820e2307000340c0202821a6007000340c2a028213c0070c10c1a030300810008000340c1502820e80070003424061501410b47000340c10028201c0070001c1a06010142e0070203406020282106008
  | 7, 1, 4 => 0xdc1a060101410c87000080a083a09c58007000340c880102040007000340c7e15014100070010c1a06010151e0070001c0c02028701c2c7000340c0204360400070206086060101410008000600c022f8201c00700034040504039ae007020340c0202a7010008000340c530101410007000340c05041c44a007000340c050435860007000340c02028210a0070001804083a08058007
  | 7, 1, 5 => 0x340c5e15014100e7002481a06010204000700035b40c028201c0070001804050e1d058007000001a061501410316000340c2a028214e007000340c02028216c007000001a060285c60006000180405041e858007000101a1215014100e7000340cd90101410007000dc1a0601020ec207000340c2a02a941c007001e41a06010b410007000340c02350201c007000dc1a0601014fa0e7
  | 7, 1, 6 => 0x3424061501410717001c01a060102040007000340c2a0404440007000340c0202821bc00702034062a028201c008000340cdd010141000700034122a028201c007000340c02040812a007000340c0504095b8007000340c1502820ca007000351002028204e0070003406026d8201c007000dc1a06410080a2e700034041c070804e007000185405070b85800700019042a0282058007
  | 7, 1, 7 => 0x340c7702a941c007002481a060101438007000340c02028213e007000340c0202821c200700034060601020c000700034045a0403912007000340405042544e007000340c0202821c0007000340408498804e007000340c0202821be007000dc1a0601015460870001804083288058007002481a02028204e007000dc1a060101410a67000dc1a06028385c307020601a03010201c008
  | 7, 1, 8 => 0x34060604044600070001c1a060101410c5700018046c028701c00700019102a0282058007000080a083289c58007000340c02028712a007001c01a02028204e007000340c05070b84a007000340c020282042007000340c2a02821ca007000340c82028204a007000340c0202821c8007000340c0202871c600700034062a2d0201c007000340c0202b8810007000345405040444e007
  | 7, 1, 9 => 0x10c1a06010b840007001e41a02028204e007000340c050418060007000340c150403840007000340c810102040007000180405041cc580070003406063180810007000340c0202821cc007020340677028201c008000581a0303008100070001804050e19458007000192e020282058007001c01a060101438007000345e2a028201c007001e41a060102040007000340c15028214c007
  | 7, 1, 10 => 0x340cea150141c00703834060601014380e8000342406150141c2e7020340602028201c0080010c1a060408060007000342406410a80a087003a41a060101410007000102c06010141000700034067e0101410007000001a060101444006000340c02029c51e007068180405740201c008000340c88028204a00700035ce02028701c007000340c2a041d040007000006e0d030080a176
  | 7, 1, 11 => 0x340cef0101410007000340c2a02821dc007000340c0202821da0070010c1a05040c04e007000340c2a02820f400700008100e1009c58007000340c2a010142e007000340c15028701c007000340c810101438007000345405041d04e007000340c0202821d80070010c1a02028b84e007000581a060282060007001e40c0202821d60070001c1a060101438237000342a05040384e007
  | 7, 1, 12 => 0x340405042d44e007000340c48098201c007000340c2a0419440007000340c0202821e4007000340cf10101410007000dc1a030300810117000342406440a80a087020340602780201c008000dc1a06460080a087000340c1502821260070010c1a060287060007000191002028205800700018041c07080580070001c1a06010b410007000340c02042d4400070c03406064100810008
  | 7, 1, 13 => 0x345405041944e0070003406060a82022007000340c05040c460007001c00c020282058007000340c02028716a0070015c0c2a028201c0070001854050404458007000340c82010151e007000340c2a028211c007003d01a0615014100070001804050425458007000340c050420c6000700018046104039e60070003516061501410007000080a1c0709c580070001804084988058007
  | 7, 1, 14 => 0xdc08a001014100e7000dc2c0d030080a087000340c02598145c007000340c7702820e2007001901a060282060007000dc860d0300810207000340c9715014100070010c1a060105c40007000340c020282180007000dc1a060282022307000340c050723c60007000340c0202821ec00700035ea060102022007000340c2a02821b8007000080a084989c580070003406060127010007
  | 7, 1, 15 => 0x3ec1a060101410007000340a083d0c04e007000dc860d0101410277000340cfa028701c0070010c1a020285c4e007003e41a060102040007000340c0202821f0007000340c083888060007001e40c020282058007000340c05040444a007000340c020431440007000340c0202a705c007000dc1a06318080a087000340c027b9ac1c00702034060202a941c008000340c2a02820e6007
  | 7, 2, 0 => 0x340c2f150141000700035ea0204039fe007000185405041d058007000340405043f84e007000340c0202821fa007000601a06010142e0070010c0c02028b858007000340a08388c04e007000340c0202b8d1e007003f01a060101410007000340c02469ac1c007000340405043144e0070001902020282058007000340c021a8701c0070003404050407c4e007000340c054e02060007
  | 7, 2, 1 => 0x340c2a0283c100e7000340c023e83840007000340c020432440007000340c020432040007000340c050e1c460007000345408070804e0070003412020282204007000340c0202c041c007000340c02029d85c007003d01a060101410007000340c0246c001c007020340c0202820500080210c1a030101410008000340c0202820d0007000340c026aa7010007020340c020287022008
  | 7, 2, 2 => 0x10c1a030116810007000340c77028385c007000340c82010b840007000600c0230820e2007000340405044284e00700034240615014101170003612060101410007000340c020282210007000340c05041d860007000340d070101410007000dc1a0602820e8307000340c02830701c007000340c020e08c40007004140d04028201c007000340c020440c40007000dc1a060101410837
  | 7, 2, 3 => 0x340c05041e060007000340c020429840007000101a7e0101410007000340c0e1708060007000340c020287190007000340c02028221a007000180405042d458007000dc1ab103008100e7000dcc80d030080a087002481a061501410007000340c05041d04a0070003404050e08c4e0070003404083b0804e007000340c028601410007000340c0202c2c10007000340c02029e05c007
  | 7, 2, 4 => 0x340c3d15014100070001854050419458007000dc1a0202820f4277001c01a061501410007000dc1a06012cc0a087000340c021302126007000dc1a0601020e2207000340c021682126007000340c02028b90a007000350402028b84e00700010bc02028201c007000340c020e1d840007000580e060101410007000340c2a028212a007000340c025182040007004381a060101410007
  | 7, 2, 5 => 0x600c0230820e6007000dc1a0202820e2277000dc1a0602820ca307000340d120101410007004441a060101410007000340c0202868380e7000340c0204358400070203424020282022008000340c05040c10a007000340405518204e007000340c2a0109810007000dc1a060101538087000340d101501410007000340c2a878141c007000340c0202a702e007000340a0e170c04e007
  | 7, 2, 6 => 0x1a060105c40006001e41a060101472007000340c05041944a007000600c02308385c007000340c020282228007000dc860601014102c70010c0c020285c58007000342406010142e007000340c0202871080070010c0e0d030080a1c70003424061501410747000340408070804e007000340c02028451e00700035ce2a028201c007000340d130101410007000340c0202a8c38007
  | 7, 2, 7 => 0x1854080708058007001900e060101410007000340c02028222a007000001a020285c4e006000340c48010142e007000340c0202821c60070010c1a06150145c007000001a2f1501410006000180a08388c0580070001804050431458007000340c02780142e007000340c811501410007000dc1a060101410767002a01a06012701000700034120202820e2007000340c05498b860007
  | 7, 2, 8 => 0x34240615014106570001804050432058007000a80a080709c58007004681a060101410007000340c2a0982022007000340d100101410007000340c02878141c007004640c020403a30007000340c3d0101410007000dc1a0604038403070001c1a06010141c8f7000340c02028222e007000dc1a06010385c207000dc1a063b814100e7000340c02028222c007000dc1a064100810207
  | 7, 2, 9 => 0x340c02028223a007000340c08070804a007000340c2a028216a0070001804050e08c58007000340c8c0102040007000dc1a060101410857000340c020285d0a0070001804083b08058007000340c0202820dc007000340c02029d11e007000340d1c0101410007000340d1b0101410007000dc1a02028385c2770001804053e83858007000dc1a8201014102770001804050432458007
  | 7, 2, 10 => 0x340c0202c901c007020340682010141000800034540c02820e8007000351802028204e007000340c020282246007004881a060101410007000341202028385c007000340c2a9081410007000340c020282240007000340c023082050007000340c02028223e007000340c2a0289810007000190402028b858007000340c055283860007000340c028f02050007000dc1a050403860277
  | 7, 2, 11 => 0x3406060102050007000340c080888060007000340602930201c007000340c02028224a0070001c1a060101438717000001a2f01014100060003406060107022007000340c8c0101438007000340c484b8141000700018040551820580070001804050429858007000180a0e170c058007000340a08070944e00700035102f1501410007000340c770282022007000340c020418040007
  | 7, 2, 12 => 0x10c1a06150142e007000340c02029951e007000340c022c8701c007000340cb20102040007000340c050403a4e007000340c63010204000700034b002028701c00700011400204038400070001804080708058007000581a0601020400070003406820116810007000340405041804e007000340c4515014100070b03424060101410008000dc0c0202820e22c7000dc300601184100e7
  | 7, 2, 13 => 0x80a080709c58007000581a02028204e007000340c020982022007000340c020282254007000340c02028a05c0070010c1a02040804e00700035042f010141000700034065a0403860007000340a08088c04e007000dc0c0202820588e7000365206010142e007000340c020291c100070001804050435858007000dc1a0601014109e7000342406150201c207000340c0202ca010007
  | 7, 2, 14 => 0x340c7702820e8007000340c020282052007000340c020282258007000114002028701c007000000c020285c58006000581a060101438007000340c2a830201c007000365602028219200700034242a028201c277000340c05040a0600070001c1a060101472007000340c05042d0600070010c1a06010704000700034c602028204e007000340c050e04460007000340c02029701c007
  | 7, 2, 15 => 0x1c0c0202870480e70010c1a02028704e007000340c020420c40007000340c026a82050007000340c020282260007000340c029081410007000dc1a06010154a0e7000340d2f0101438007000340602078201c007000600c023082022007000340c020289810007000340c02028b410007000340c02028225c007000dc1a063f0080a087000340c02028225a007000340c630101438007
  | 7, 3, 0 => 0x340c2a041d840007000100e0601014380e7000dc0c02028385c2c7000340c2a029f41c007000340c02040c440007000340c2a0282190007000dc0c8201014102c70001c1a06410080a1c700011400202821260070003406120102022007000340c083a0806000700035102f0101410007000340c2b0101410007000dc1a060101410a77000340c2a130201c007000340c020282262007
  | 7, 3, 1 => 0x340c021a8201c007000340c82150145c007000dc0c0504038602c7001901a060102040007000340a083a0c04e007000340c0202822680070003666060101410007000340c2a02820e4007000340d320128c10007000340c0219014100070001c1a06028701c307002401a810101410007000dc1a060102022207000340c450101410007000340c020723c40007000dc1a0901014100e7
  | 7, 3, 2 => 0x180a080709458007000dc1a0301168100e7000dc1a020282022277000340c025982040007000340c2a02868100e7000340c02028203e007000340c02028226c0070003404050723c4e0070000c0c020404458007000340c050e1d0600070001918020282058007000340c05041e860007000600c020d0201c007000340c2a0101410317000366a060101410007000340405040c44e007
  | 7, 3, 3 => 0x1804050418058007000340c02830201c0070011086060101410007000340c0202821fc007004e01a060101410007000600c0230820e8007000601a060128c10007003e41a060101410007000340c024e02040007000340d370101410007020340615028201c008000340c7702820ca007001901a02028204e007000340c2a02a8c100070003404083d0804e007000340c2a028214c007
  | 7, 3, 4 => 0x3406152d0201c007000367a06010201c0070031c1a064b81410007000340c88150145c00702034060202820220080010c1a060101678007000340c020283a760070003412020282022007004e81a060101410007000340d3901014100070003404b3028204e007000340408388804e007000340c083288060007000356206010701c007000340c0202890ca007001901a060101438007
  | 7, 3, 5 => 0x340c0202a7038007000580c020282058007000dc1a0601020e8207000340a08328c04e00700035620601021260070028004050403a800070003404050e1e84e0070010c0c020408058007000340c02130201c007000340c02028227e007000340c02168201c007000340c025981438007000180a08088c058007000340c020e1c440007000340c02028227c0070003404054e0204e007
  | 7, 3, 6 => 0x480c2a028201c2c7000001a020407c4e006000340606010142e00700018c6020282058007000340c020282206007000340c02041d840007
  | 8, 0, 0 => 0x10c0c02028201c2c0040001a026a814100e13802000001b8340c0202820e2e040c0340c02028201c009000340c020284c100e004000000d030080aa304001c0000068180a0e170c000e000681804056d8201c0080003406060101410930040001a0601354100e1000200004068180405041d0010000681804054e0201c008000001a06410080a2e0038001a06012cc0a08070020004306d040c020282001000068180a080708060008
  | 8, 0, 1 => 0x101b4101014100e0040001a06150080a083880200000068080a080709c00e0006d140c02028201c00800034061201014100e0040001a0601014100e5c00200006a20080a08070b0010000681804050e0391e008000340c820101546080040001a0615014b4080700200018030080a6104038010000681804d5028701c008000340c0202820ec0e0040001a06a18080a0807002000000681804080708000e00068080a080709e84008
  | 8, 0, 2 => 0xc0c02028201c2c0040001a0601014100e4280200146068180a08070c00100006a080405040384e0080010c1a06010141027004000f207068180405040020000d94818540504038010001b8340c02028201c20800000000d030080a170030001a0601014100e798020014606819040202820010000c10c1a060101410008000340c02028201c780040001a06013540a08498020000406818040504194010000681904020403840008
  | 8, 0, 3 => 0x340c020282022200040018e0d030a80a08070020000d0320804050424c01000038340c020282022008000006e0d03014100e1838001a06240080a084f0020000da40180a08070c0010008c8340c020403840008000340c02028201d4a0040000037068180405070b9c00001b8340c820101410e000001854050403858007000340c8201014380e0040001a06a48080a08070020000da401904020282001000068180405a38201c008
  | 8, 0, 4 => 0x340c02028201d4b0040001b2b030080a08070020000d030080a1c1203801000020340405040384e008000001a06010141060003800860d030a80a08070020000d018080a5a040380100003009aa050403858008020340c0278014100e004800860d030080a9c040020000d030141093070c001000000340c05040384a007000340c2a010141c2e004000080d03008100e10002000000680c0c020404400e00000340c8c0101410007
  | 8, 0, 5 => 0x2c0d030080a080038001a06013dc0a1c070020000d03220540202820010000010c1a060102040007000601a060101410710040006f460681804050403a0000d0351054050403801000000340c050404460007000340c02468201c20004000080d030080a1c070020000da0819040202820010002183424060101410008000340c880101410930040001a06150300a080700200037068194002028201d00006b500c02028201c008
  | 8, 0, 6 => 0x340c0202820e22c0040000043068080a0813801c00430681890020282001000068180405041d04000800034048d028201c270040001a12030080a085a002000040681804050424c0100000034240615014100e7000340c2a02984100e00400298430681804050400200007068180405041d001000000340c630101410007000368206028201c30004000860d03009e00504002000000228004050403800e000001804050403858007
  | 8, 0, 7 => 0x340c02468141093004000300d030080a08398020004306818040504214010000c0340606010201c008004141a0615014100e0040001a0601014106b070020000601014100e16538010000680c0c2a028201c008000340d32410080a080040001aaf030080a1c0700200000218340c020287000e000681804050403912008000340c0246814380e0040000c8201014100e160020000d030080a0807534010001b836900601014100e8
  | 8, 0, 8 => 0x6e0d030080a0808b800000d030080a0e47801c000d0317804050403801000038340c0202820ca008005441a0601014100e004000300d030080a0e1700200000068180405040c400e00068180405040395a008000601a06410080a080040001a0601540100e100020014f0681804050403801000020342402028201c008000001a0602820e830003800f20d030080a08498020000d030080a5f0403801000068180405800201c008
  | 8, 0, 9 => 0x340c050403860270040001a06153540a08070020000d090180405041c401000068180405070b858008000340c02028201d400040006e0da081804050403a0000d0300a3c050403801000000356206010201c007000340c0202d48100e004000300d03014100e1800200000320340c020282000e00218340c020296810008000340c02028201c280040001b29030080a08538020000d0320804050409c010000681804050419440008
  | 8, 0, 10 => 0x1a0602820ca300038001a06240080a08388020010506818040504038010000681804050403aaa00800034060601014100e004000860d948180405040020000d01014100e13d5001000000340c0202a7010007000340c2a0101410110040001a06013c00a08388020000d03510048d02838010000681aa602028701c008000001a0202820f427003800000d03009660504001c00000681804083888000e000201804050403858008
  | 8, 0, 11 => 0x3404050403840270040001a12030080a0e170020000d0901904020282001000038340405040384e008000340606013c0100e0040001a06410a80a080700200000068180405041d800e00020340c020282106008000006e0d030080a083a38000043030080a0816001c00070681804080708001000030091a050403858008000001a06010143871003800860d030080a1c04002001560681804050403801000000340405041c44e007
  | 8, 0, 12 => 0x1a060403840300038001a06015600a08070020009006818040504038010000681804f0028385c008000dc1a0601014100e13c0001a0601014380e100020000d0320804f00282001000068480c050403860008000340c02028201d570040001a06150080a083a0020000d030080a080723c01000000340c0202820f0007000001a06010385c20003800000d03208040810001c000d01818900204038010001b8601a0601014100e8
  | 8, 0, 13 => 0x340c02028201d5a004000860d035100405040020000006814100e1809c00e040680c0c02028201c009000006e0d030080a0832b800000d0320804050e001c000d04818040504038010000681804050424c40008000340cf0028201c30004000000d030080a0842801c0000068080a0e1709c00e00068189002028385c008000001a820101410270038001a06440a80a0807002000370681804050403859000ac8340c02028201c008
  | 8, 0, 14 => 0x1a060282126300038001a060101410111600200000030080a08388b000e00a30340c02040384000800000300601184100e0038001a06150080a08328020000d030080a0807570010000681804050424d92008000340ca0010201c20004000000d030080a9317001c000dad81804050403801000000340c050e03860007000601a060101410110040001af503008100e100020000d948180405041c401000020340c2a028201c008
  | 8, 0, 15 => 0x340c8801014100e004002320d030080a08070020000d0328004050e0380100006d200c0204038400080031c1a06010141071004000080d031dc0a08070020000d03008100e103fc01000a30340405040384e008000601a0601234100e004000000601014102c47001c0000218340c2a0282000e000681904020296810008000340c2a46814100e0040003007030080a0807002000430680c0c020282001000068180405930201c008
  | 8, 1, 0 => 0x340c02028201c950040000037068080a080709dc0037068189002028201d000068180408498384000800035a806410080a08004000000d031f8040504001c000d0328004050424c0100006ca40c02028385c008002481a0601014100e004000300d030080a083a0020000601014100e100b0010000381804050403858008005181a0601014380e004001500d030080a08070020000d03014b408070c001000000dc1a06010201c207
  | 8, 1, 1 => 0x1a0901014100e0038001a12030080a080880200090218340c02028200100006819047e01014100080003404050424c1c270040000006010141c2e16001c0000032080405040b000e00068180405041d0580080010c1a06013540a080040001a06410080a1c040020000d03009ee050403801000068180405078201c008000340c2a010201c200040001b48030080a1c07002001460681804050424c01000020340c02028201c008
  | 8, 1, 2 => 0x20340c0202c98100e00480008c7030080a080700200079068180405040380100006abc0c02028201c00800000860d030080a080038018e0d030080a0e170020000da0818040807080010000681804f00282022008000340d5315014100e0040001a0601014c208388020000003014100e180b000e00068a80405040384e008000001a060102022200038001b48030080a0849802000040680c04050403801000068180a1c0403860008
  | 8, 1, 3 => 0x31c1a06a2014100e0040001a06010141065160020000da081804050e03801000000340c0202820500070010c1a06410080a08004000000d030a80a0838801c00000681804050e04400e000c0340c02029f41c008000dc1a0601014b4080740001a03030080a08388020000d03579040202820010000c0340c0202820ca00800036ba0601014100e004000000d01808b40807001c0000068080a080889c00e000681890020282022008
  | 8, 1, 4 => 0x5200c02028201c2c0040001a0601016a008070020000d030a80a080708001000068185405040384a0080057c1a0601014100e0040001a0601014c20e170020000d03009e005041d0010000681804050424dd6008000368206010141093004000080d030080aa507002000000681804083a08000e070680c0c02028201c009000dc1b29030080a080740001a12030080a083a00200146030080a08070b001000218340c050403860008
  | 8, 1, 5 => 0x340c02028201d540040000c02028201c2cb0002000000681804050e1d000e00068180408070804e008000340606010141c2e0040001a030320804050400200092218340c020282001000000340c0202820f4007001101a0601014100e004000300d03008100e10002000001b81804050403858e000681aa602028201c008000001a0202820e8270038001a06240080a083a002000a8218340c0202820010000001c1a0601014380e7
  | 8, 1, 6 => 0x1a0601020ca200038001b4103510040507002000180681804050e0380100006d840c02028201c0080003424060101410650040000c2a01014100e160020000d94818040504044010000680c0c050403860008000340c0204038402c0040006ec70681804050403a00018068080a080709c01000030080a084983858008000001a06150141c2e003800000d03208540504001c000d030080a083b080010000210c1a060101410008
  | 8, 1, 7 => 0x340c02028201c25004002820601014100e1600200079218340c020282001000000340c881501410007000001a0202820ca270038001a06240080a08328020000d030080a1c070b0010000c0340c0202821260080010c1a06012340a08004000000601014101116001c000d03008100eb1080010001b90c1a0601014100e8000340c02028701c270040001a06013c00a08328020000d01014100e138b0010000003516060101410007
  | 8, 1, 8 => 0x1c1a060101438080740001b29030080a083a0020014606818540504038010001b8340c0202984100e8000340cd5028201c300040001a0601014109316002000b00681804050e0380100006819402a028201c0080010c1a06408080a080040018e0d030080a0808802000000681804050e19400e00000340c970101410007000340c02028201c200040006e0d0351004050403a0000d030080a084989c010000681904026a81410008
  | 8, 1, 9 => 0x3404f0028201c270040001a060101438ae070020000006808100e1009c00e000681890020403840008000340c027801410d6004000080d030080a08388020000d090185402028201d000068480405040384e008000000c0202820e82c0038001b63030080a08070020000da4018540504038010000681804f00403840008000dc1a03030080a080740001a06630a80a08070020000d0300810760708001000068480c020403840008
  | 8, 1, 10 => 0x340d49010201c20004000000d01014380e13801c00000681804084988000e00068189002028701c00800001240d030080a080038001b29030080a08328020000601014100e138b001000069200405040384e00800035ea0601014100e0040001a0601015460807002000c7068180405041d0010000680c0c15028201c008000600c02028201c2c004000000d03220040504001c000d030080a610404401000000340c020e03840007
  | 8, 1, 11 => 0x340c022d0201c200040001a06630080a08070020000da0818540504038010000003404050424c4e007000340c0202868100e004001240d032080405040020000d0312004050424c01000000180405041945800700000e00d030080a080038001a06010201c208c002000000681854050404400e001b8340c026a814100e8000340c88410080a08004002c80d030080a0807002000000681804050425400e000680c0c020282022008
  | 8, 1, 12 => 0x340c82012340a08004000000d03204040504001c000d030080a5a0e038010001b8340c8201014100e8000365206010201c200040001a0601014100eb0002000003c8340c020282000e00020340c050403860008000340c02029841074004000860d030080a0810002000c706818040504194010002181c1a060101410008000101a06010141c2e004000080d032080405040020000d03208040504254010000681804050424cf0008
  | 8, 1, 13 => 0x601a0615014100e0040001a0202870100e138020000d9481804050e03801000068180405b30701c0080001804f0028201c2c0040000043068180a0818001c000d030080a5a0424c01000068191a050403860008000000c0204038402c0038001b2901014100e138020000d0300838080708001000000340c2a02820e8007000480c02028201c2c004002ca0d030080a080700200000218340c02028b800e000680c0c0202820e8008
  | 8, 1, 14 => 0x35620601014100e0040006e040681804050403a0000d0181804050419401000638340405040384e008000340c2a028201c2c004000000601014380e16001c0000068180405042d400e0006cac0c0202821260080003652060101410930040001a0601016cc08498020000d6d01854050403801000068185405040384e0080031c1a06010201c200040001a0601014c208328020000001014100e138b000e000312004050403858008
  | 8, 1, 15 => 0x1804052d0201c2c0040006e0d030091a050403a0000d0359c0405040380100021836900601014100080031c1a060101410930040001a0601014386b0700200043068080a080709c010000681a88020403840008000340c0202820e2200040001a06990080a0807002000c70681804050e038010000001804050424c5800700518860d030080a080040000e0d030080a0838802000000681854050419400e00218340c020403840008
  | 8, 2, 0 => 0x340405308201c27004000860d030080a08498020000d0351004050e03801000000340c05041c460007000340c2a82014100e004000000d030080a0862801c000d030a80a130403801000b40340c02028201c008000101a06010141011004000300d030080a08070020000da20080a080709c010000680c0c02028214c008000006e430681804050438001a0601184100e1000200000218340c020285c00e00218340c02028701c008
  | 8, 2, 1 => 0x601a06013c0100e0040001a06010141093140020000d030080a0e170800100006819040202820400080001804050e0201c2c0040001a0301014100e138020000403818040504038010000681a880202821260080001c1a06010141c2e0040000e0d032080405040020000d030080a610e03801000000340c2a04038400070010c1a06150080a08004002520601014100e160020000d018180408070800100006b680c02028201c008
  | 8, 2, 2 => 0x1a060101438230038001a03030080a1c070020000d030080a0807588010000681804053082126008000001a0601020ec200038000e0d03014100e18002000000681804050432400e00000340c020282190007000001a2a028201c270038001a06240a80a08070020000d0300a3c050424c01000580340c02028201c008
  | 9, 0, 0 => 0x680c0c02028201c008068180405308201c0080681a8802028201c008218340c02028201c008638340c02028201c00800018040504038580070681804050e0201c00806ca40c02028201c0080681804052d0201c008000340c020282126007000340c02028701c007000340405040384e007068189002028201c0080681804f0028201c008000340c020403840007068480c02028201c008
  | 9, 0, 1 => 0x6d200c02028201c008a30340c02028201c008068194002028201c008000340c050403860007000340c02028385c007000340c8201014100070681804050403840008038340c02028201c008000340c0202820e20070010c1a06010141000706818048d028201c008020340c02028201c008068190402028201c008000340c02028201c0070681804d5028201c008000340c2a028201c007
  | 9, 0, 2 => 0x340c0202820ca0070681804050403858008068180405040384e0080c0340c02028201c008000340c0202820e800706d040c02028201c008000340c020282022007068185402028201c0080681804050424c1c008000dc1a0601014100e7
  | 10, 0, 0 => 0x340c02028201c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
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
  | 0, 0 => 0xfffffffffffffc000000000000000007ff80001ffffe0000000000003f0003f0ff800fff03f8000001ffffffffffff8000000000000fff00fc3fffffffc0fe7ff8000007f80000001ffff800000000000000000000e000381fffffe0000000000000000000
  | 0, 1 => 0xfffffffc000003fe00000000071c71c71c787181cf19c719728000003fffffff0000000000000000000000000000000000000000000e000000038003ffc0000000007ffffffe1c001c700720000003ffc03f0fffff0000001f81f800000000783f87e079f3
  | 0, 2 => 0xe00e000000000001e038030e10000007ffffffe1c001c700720000000000000000000fff0000000001c0000000700000000000000000000000000003ffc0007ffffffff80001ffffe000000000000380003800e000e3803900000000000000000007ff8000
  | 0, 3 => 0xe0000fc038003ffc0fe0e38e3ffffffffff0fe3fe78f40000000000000007800000001fffffe0000000783f87e079f3000000fff00fc3ffffc0000007ffffffe0007e00000000000000000000000000f0000fc003e0000001fffffffffc007ff81fc
  | 0, 4 => 0xffffff000ffffc00003ffffff800000700007001c001ffe0720000003ffc03fffffff00003fe0000000000000000000000000e38e380000000001e038030e17fffff8000000000f01c01870b8e38e0000000000780e00c385fffffe07ffe07803ff8007e03
  | 0, 5 => 0xe380000039e3000000001f81ffffffffe1f01e07e1830000003f0003f00e000e380391fffffe00000007ffffffffffffffe38e380000039e300000007fffff8007f80000001ffff80000000071ffffff1873ffffffe000001c0001c00700071c01c8
  | 0, 6 => 0xfffffffffffffffffffffffff80000001e0fe00000000000003f0003f0f0000fc003e1fffffe001fe00000000000000ffffff03fff03fc7ffc71ff1b8000007fc007e01cf180000003ffffff8e000000e78c0000000001fffffe01fffffff80001ff
  | 0, 7 => 0xfffffffc000fc001ffc003f018000007e0007e1ff001ffe07f3ffffff803ff800e000fffff90000001fffffffffc3f8ff9e3d000000fc000fc038003ffc0e40000007e0007e000001c000703f03f00000000000780e00c385fffffe38ffffff8c39fffffff
  | 0, 8 => 0x3ffc0e07ffffff1c007181cf18000072bffffff8e3fc000e78cffffc00000001fffffffffc000000000e38e38fffffffc39e338e32e50000007e0007e01c0000000000000000003fc000000000000000000000000000000007ff81c0
  | 0, 9 => 0xffffff0000000000003ffc0e07ffffffe0007e01c0000000003fffffc7fffc0ff1fff000fc06000001f8001f8070000000000fffffffff0000039e3000000000000071f800001cffe0000003f03800000000000780fc0f385ffe001f81fff87fc007fffffc
  | 0, 10 => 0xfffffffc000000000007e07e00000000000fe1c01e70ffffffff03fc0fff800000fc07ffffffffe0000000007ffffffffffffe380000039e300000007e07e00000000000f01f81e70bfffffc7fffc7ff1fff000fc6fc70000001fe000000071c6400
  | 0, 11 => 0xfc000fc0000000000007ffffffff800000000000000038e38e3fffffff00780e00c3840000000000000783f80000000000000fff0000039e300000000000007e000001ff0000000000000003f0003f0ff800fff03f8000001ffe00007ffff8000000
  | 0, 12 => 0xfff000000ff00000003ffffe00000007ffffffe1c0000000003803800000000000780e00c384000001fffffff873c60000000fff000e00ffe0038003ffffe40000007e000001ff0000000000000003f0003f0000000000001ffffffc0001c00700071c01c8
  | 0, 13 => 0x1e000000007fffff8e3800e7e30e600000d7803800000000000780e00c384000001f8001f800000000000000000000000003c0003f000f80000007e000001ff001ffe0003fff8e0000000000780fc0f385fffffe38e000078c398000000
  | 0, 14 => 0xff000000000000007ffffff1ffff1e1cfffc71ff2c0000038fc00000e7ff0000000000001c700000073c60000000000000e38f0e30380038e00e40000000e3800e7e30e600000d471c71c71c3c73f18731c7346bc01c01fffffff803c070061c2
  | 0, 15 => 0xffffffe38f0e3039fff8e3fe580000071c000001cf1800000000000000000000f0000fc003e1c01c01f8001f8003c070061c2e38e38e38ffe3039e338e32e57ffffff1c7fffe1cf19ffffffffffffffffffff0e78ce38cb9400000038e1e39f8c398e39a35
  | 1, 0 => 0x1c70001c00f1c3c600071cd1a0000000ffff8ffe3ffe38ff8dc71c71c0000000f18731c7346bfffc700000000003c07e079c2000000e38f0e3039e300000007fff1c71c7ff181cf19fffff28000003ffc00000e78c0000000000001fffffff87c078000000
  | 1, 1 => 0xfffffffc3e03c0fc30671c71c000000001cf19c71972bf03f03f0003f0ffff0ffff3ffffe001c71fe00073c67fffe00e38e38ffff0e3039e338e32e571c71c71c787181cf19c71972bfffffc003fc0f00000000fc07ffffffc71ffc6073c67ffffca
  | 1, 2 => 0xfffe00000ff00001e03ffffe10000000007f80000000000000000071c71c0073f1873000006bffe001c01e1c00700071c65c8ffffffe38f0e3039e338e32e57fff1c7ffffffe1cf19fffff2bfffffc7fffc7ff1fff000fc6fc71c71fffffffffffff1c65ca
  | 1, 3 => 0xffffff03fff03c01fff803fe1f1c000700787001c001c719720000003f0003f000000e000380000001f8001f80700071c01c8000000fc000fc3fe0000000007ffffffe0007e01c001c700723fffffc003fc0f00000ffffc0638e38e0000000780380e01831
  | 1, 4 => 0xe38000e38f000039e338e320000000071c007001cf19c7007200000000000000f07f00000001c71c71c7fe1c6073fff1c65ca000000e0000e0038003ffc0e47ff8000e3ff8e7e30e7ffff8d7803803f0003f00e780e38c394000001ffe0000000000000000
  | 1, 5 => 0xfffffffff00003ffffff03cf980000000000001e0fe000000000000000000000fffffffffffe00000038e1e39f8c000e380341c71c70070f00fc61cc71cd1a8000007fffffffe30e638e68d7f1ff1c0000000f1ff3fc7f7efc71c71ffffffffffc67ffe5fe
  | 1, 6 => 0xe38e38ff8f0ff039e338e32e57fffff800000001cf19c7197280000007000070f18001c70069c71c71c700000073c60000000e38e38ff8f0ff039e338e32e57ffffff1ffff1e1cffffffff2c000003ffc03f0ff800fff03f9ffffffffffffff83f87e079f3
  | 1, 7 => 0xffffff000ff00000003fffffff1c71c7e0007e01c001c700723fff803fffffff00780fffff84000001fffffff873c60000000000000fff00fc3ffffc0000fe7e0700700007001cf01fffe72bfffffc0000000f1fff1c7fc6e000000001ffff800007ffffff
  | 1, 8 => 0xfff000fffffffc00003ffff007ffffffe07ffe1ff001ffffff3fffffc000000000780e00c385c71c71c71e006073c6000640200000000000003c61cc71cd1a8000007fffffffe300038e00d38e38e38e3c38c0e78ce38cb95ffffffc7ffe07873ff8007e03
  | 1, 9 => 0xe3fe3fe38f0e303fe3f8ff3e77ffffff1c7ff1e1cf19c71ff2c000003f0003f00e000fff0391c70001ffffe00073c671c6400fff1c7000ff003c61cfffff1affffff8007f81e00ffe001f80c0000038e000000e78c000000000000038e000078c398000000
  | 1, 10 => 0xffffff000ff03c00003fffffff1c71c700007001c001c7007238e38e3fe3c3fcfff8cfffcbfdfffc71fffffc67fffffffffcafc0fc0e0000e0039e038e30e500000071c787181cf180000003ffc003803ff800e000fffff91fffffe0000000073c671c65ca
  | 1, 11 => 0xe38fffe38f0ffc39e338e32fff1c71c71c7fffe1cf19fffffffffc000703fc70f1800ffffc68000001c7001c6073c600001ca000000fc000003fe0000000007ffffffffff801fffffffff8000000038e3ff8c0e78c0000001c71c71c7fffc7873c671c65ca
  | 1, 12 => 0x3c1fc00000000000fffff807ffff0fe00000f78e38e38e3c0000e78ce38c80000000038e1e39f8c398000000e38e38fffffffc3fe3f8ff3e77ffffff00007001c001ffe0720000003fffffffff87f1ff3c7a00000000000000000070001c0
  | 1, 13 => 0xfff000fc0fffc038003ffffe471c71c700787001c001c7197238e3fff8ffc38f0e7ffe38cb96001ffe38e01fff8c3980001ff000000e38f0e30000000000007e07e000000001e0fe1f81e7cfffc003fffffff0e78cffffc00000001f8001f87fc000000000
  | 1, 14 => 0xfffffffc000fc3fffc3fffcff80000071c787181c001c700723ffffffffffc0ffffff000fc07fffffffffffff873c67ffffcaffffff0000000001ffc003f01fe07e071c7871800f01c01870b8e3800003fc0000780e38cb85fffffff8001f87fc007ff81fc
  | 1, 15 => 0x3f0000001ffc00000071c71c71c787f81cf19fff97f800071c0000000f1873000006a000001fffffff873c60000000000000fffffffc38003ffc0e47ff8000007f80000001ffff803fffffffffffff0e7ffe38ff97fffffe380003878c000e38034
  | 2, 0 => 0xe3800e0039e33ffc0e400000000000001e0001ffe07c3fffffffffffff00000ffffc00000000001fe00000000000000ffffffe3fffe3c39fff8e3fe580000071c007001cf180000003fffffc0000000f07fffc0ffe60000000000000780007ff81f0
  | 2, 1 => 0xfc0fc000000003c1fc3fffcf98000007fffffffe30e6000000071c71c7000070f18001c70069ffffffff1e1fe073c671c65cafffe38e0000e0038003ffc0e471c71c71c7fffe1cf19c719728000003ffc03f00e78ce380390000000000000078c000e38034
  | 2, 2 => 0xffffff00000003c61cffffffffffffff1c787181cf19ffffffc00000380000000e0000000000000000380003878c000e38034e38000fc0fffc0380038e32e47ff80071c7f8001cf19ffff803fffffffffffff00780e00c385fffffe001fe00003c07ffffc2
  | 2, 3 => 0xe38e3fffff0ffc3fe3f8e32e77fffffffc787f9fff19fff97fbffc0038e3c0000e78ce38c801ffe00038ffe0078c39ffffe00e38e38fff0000039e300000007ff8007ffffffe1c001fffff23fffffffffffff007ff000fc0600000007ffe07800000000000
  | 2, 4 => 0xfff00fffffffc0000000000007e0007e1ff0000000003ffff00003c00000780e38cb85fffffe0000000783f87ffffff1ff1ff00000003fe1fc7fcf1efffffffffffffe1c001c7007238e38e38e3c38c0e78cfffcb95fffffe07ffe07f8fff8e3fe37
  | 2, 5 => 0xfffe38000ff00001e03ffffe171ff1ff1ffff1e1cf1fc719f280000038e003800e78ce380390000000380003878c000000034ffffffffff0e33fffff8e32e50000000e3800e1e30e638e00d3ffc003ffffc00fffffffffc00000001c000000070007ff8000
  | 2, 6 => 0xe38ffe3038003ffc0e40007ff8ff800ffe3ffe00000dfffc003ffffc000e78cffffc01fffffe3fffe3ff8fff8e3fe37ffffffffff0e3039e338e32e57fff1c7fc7fff9fff19ffffffbfffffc0000000f18731c7346bc71c71c7fffc7873fff1c7fcb
  | 2, 7 => 0x1c71c71c700003c61cc0000000e38000e387801e30e638e6803ffffffffffc0f007ff000fc06070071fffffff8700601c0408000000fffffffc3e0000fc0067ffffffffffffe1cf180000003f038038e3ff8c00780fc0f38400038fffffffff8c398000035
  | 2, 8 => 0xfc000fc3c0003f000f87e07e07fffffffe0fe1f81e7cfffff03ffffc00ffffffffffe7ffff80001fe00783f87fffff3ffffc0fc0fffc3fffc3ffffff8000000007fffe000000000003f03f03ffc0000ffffffc0f3e7fffffe0000000000007ffffff
  | 2, 9 => 0xfff000fffffffffe003fffffe00000000000001ffffe00000000000000fffc0f007ff000fc07ff1ff1fffffffff3fe7fc7dfb03f03f000000003e03c0fc3060007ff81f8001e00ffe000000ffffffc0fffc0f007ffffffc07c71c71fffe1c67fffff1c65ca
  | 2, 10 => 0x3f03f03fff03c0003c0003007fffffffffffffff001ffe07f071c71c01c3c0300073000340200000000001f8000007ff81fcffffff000ff003c1fc3fffff98000007e000001ff001ffe0003ffff03ffffffff07f0fffffe7fffffe07ffe07f83fffe07ff3
  | 2, 11 => 0xfff000fffffffffffffffff007ffffc71c7ff19fcff9fffffef8e38e3fffc3fcffffffffcbfc00007fffe01ff87c07800000cfc0fc0fff00fc3ffffffffcff8007ff800007fe0000000007fff03f03fffffffffffffc0f3e7f81f81f8001f8783f87e079f3
  | 2, 12 => 0xfff000fc0ff003fe003ffff007ffffff1c78719fcff9ff1f7eff03f03fffffffffff0ffff3ffffffffffffffffffff8000000fffffffff00fc3fffffffc0fe7fffff81fff81e00ffe001f80fffc003ffffff0fffffffffff800000000000007fc007ff81fc
  | 2, 13 => 0x1fffffffffffffff81fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffffff259ab6da8dfa492497ffa2001ffffe492b900924927f008bf0ff880fff03f9b6db6dffffffffffffb6dfed36db6dbfff66fc3fffffffd7fe7ff8002497fa404922bffff802cb2cb2db666df5a2a0ea0a3b7ffffff249112544a25492012c
  | 0, 1 => 0xfffffffe48892bff32adb40b671c71c71c787183cf19c71972a492493fffffff40220492a126924925b6c880056eaf924ae00249249f8022d82fe203ffc0b65b6db6ffffffffbe541f7d47fd24924bffd9bf0fffff6db5da1f81f80492224af93f87e079f3
  | 0, 2 => 0xf00f002491125549e83a038e9d965967ffffffebc541d75476db6c001249992024915fff5c00924925f6c88005feef924ae40249249d8022d82b6003ffc0967ffffffffe6495fffff6dabdb082082380083801e080e380390db6db7b6ccdb056eaffffaf2c
  | 0, 3 => 0x249249e0022fc078203ef80fe061861a49332414b0ae2be38934d34d2db666df5a7a8680e1a7ffffff6db336ffdbfd7f279ff6db6dbfff66fc3fffffffd7fe7fffffff2557f592895b6c06f2db6db6db666dffb2a0fe4a3ff6db6dbfffffffffd507ffd1ff
  | 0, 4 => 0xb6db6d000bbffc000036da8df924924fc0117c17f101ffe07b00000009240095522a000001a72492496db336fa01102405093e38e38a2890a3069e238830e57fffffdb6ccdbfb6fd5f49c7ffcf3cf2db666df5a7a8ea0e3b7b6db6c07fba07803bf8007e03
  | 0, 5 => 0x492492fbe44002fff7c92572001f81fedb776d41b01e07e1830924927f008bf0df080fbe03f8db6db600000005feefdb6af6cfffe38ebacc820fbe76db57a47fffffedb7fed55babfffffcb000000030cddb5608314d3b526492493e0041e04f84079e01ec
  | 0, 6 => 0x6db776d5daed5b6ff69ffffffdb6ccdbff6ff5fc9e7fc924927f008bf0fb080ff603f9ffffffb6dffb556eaffffff2cdb6db603fdd03c83dfc107f01a082087fc317e0bcf18d349343ffffffcf3224a9f7ceb2c4ad8001fff6da016fedb7500001ff
  | 0, 7 => 0x492492fc022fc10157d24974836db6dffb337e1ffbbfffebff3ffffffedbffeabfddffffffd8000000924cc901240a82d8e00249249fc022fc3fe203ffc0fe124924fe0117e1b6101f6c07f3f03f009244495d27e0f80e3e76db6da08377ffa00106db51bf
  | 0, 8 => 0x24920068022680da203ffc0e07fffffd964459d36d9524807bbffffffefbff6abffdfffffed9249249fffffffffd5036dd0d3f3cf3cfffffffd79eb3aebaed8000007e0117e0bc100d3403436db6db6dbff6aadd5f6dbfc00492493f0045f05fc407ff81ec
  | 0, 9 => 0xfffffffa4aafaaff32bffc0f67fffffff2557f5be995f7c07f36db6d87ff740fe1f7f041fc06492493f8045f86f8407df01fcfffffffffcc92b7dfbacb12b624924975fa20007dffe492b903f03c009244495727b0fc0f3a7ffe493fa5fff87fccaffffffc
  | 0, 10 => 0xdb6db6ffffffffb7dfdb6ff49fc07c01248892aa4fe1d01e74e492493f02640fff880249a086492493ffe880020110492012cfffffffbecc92afff7edb57b67e07e01248892be4fe1f81e7cf6db6d81ff741f4077f000fc27f7c000925fe901248af7dfe00
  | 0, 11 => 0x249249fc022fc3240036d80de7ffffffffe649592cd524804b3cf3cf3fffffff5a7a8eb2e3b7b6db6d6db336ffdbfd36078d3492492fff44003ffffc9257200000007e000001ff1004920102db6db7fb6efffffaa0fffa3ffb6db6dfffbb6ffffffb64fed3
  | 0, 12 => 0xfff249f92fff82fe657fffff65b6db6ffffffffbe541f7d47ff803800820408412780e00c385a69a69fffffffaf3d634d74d3fff208e92ffe80fa657ffffe42492497fb22001ffbbe492b900000003f008bf0400004920121ffffffe4951e54fa6579e01ec
  | 0, 13 => 0x492492fbe44002fff7c9257207fffffcb2c44b7928d524804f7c93c92db666df527a0e80e3a7249249fdb77ffa01102495093249249b4000b43ec203f900fe124924fe0116c1ff101ffe05b3fffcf2db666df7a7b8fe4f3b7ffffff3cf192574e3dcb28b2c
  | 0, 14 => 0xdb6000492ff48092455b6ff007df7df71ffef1e3cfffc71ff2d24924b8fd10001e7ff2085c80820821c7080000f3c61042440a28a28e38f0e3078a038e20e50000000208002280040000004471c71c71c3c73e18731c7346be49e49fffffffa93d074971d3
  | 0, 15 => 0xebaebae38f0e3079f7f8e37e524920875d220007df3a492b902d02d009244495f22a0fc0a3e7c01c01f9065fa293c074961d2f3cf3cfbefffb879e33aebae57befbef1c7dffe3cf19f7dd7fffffffffffffffdf7eefbeebfe0000001860e18b04188619a11
  | 1, 0 => 0x1c70411c20f1c38604471cd1a00000006dab86ac166a187f84c30c30c0000000a18531451449fffc7145133461d3cc7f279cac30c30e38f0e3079e318632617fff1c75d7ff587df3bfffff29041043ffd10005e7ac208488006c06db6dddb506c0780d8600
  | 1, 1 => 0x492664801201406c30030c30c000000003cb194509523f27f27f24cff5ffff0ffff3ffffe821d75fe901f7ceffffe40e38e38ffff4e3179eb38e32e575d75d7df7a7197ffbfcf3bf2a492490002640f00000000a007fffffff7dfff75ffeffffffee
  | 1, 2 => 0xfffe0069aff690dbe57ffffe14924927ffffffe80440925424c00071c5140053c1062000006bffe493e21f1e04f8c279e65ecfffffff3cf8f3a7df3bcf32f77fff9e7ffffffefdf7bfffff6f6db7dc5ff745fc177f000fc6ff7df7dfffffffffffff7dffdb
  | 1, 3 => 0xfb6fb623fdd23c49fff803fe1f1c104708787003c309c719720800803f008bf052080e9203a0410411f8045f82f04075d01d8249249fc022fc3fe203ffc0fe7fffffff2557f5be995f7c07f3ffe49124bfd2f24915ffffc0638e38e28a1229f08390e21835
  | 1, 4 => 0xe38410e38f040079e338e322030c30c71c307003cf19c7097236036009244495f27f06c0f1a7d75d75c7fe9c60f3fff1c6fca249208e8022e80fa203ffc0e47ff800269ffa62c926bffff847c23c23f24cff55e7a0ebae3b6000001ffe8800201100000000
  | 1, 5 => 0xfffffffffddb7fffffffb7fffa492495b680001f6ff4480a1000000000000000369952495c8028a28a38e1e39f0c100e390351c71c70070d00e861cc514d12c924927ffffffec14629a76a4ff0ff0c9244495f3ff3fc5f7efefbefbffffffffffd67fff5ff
  | 1, 6 => 0xe79e79ff8f2ff37de33efb2ff36db6d800000013eb9d65895b01041047000870e18001c70069c71c71c7181040f3c65142548e38e38ff8f2ff179e33aeb2ed7fffdf75ffff5e7dffffffff2c924927ffd9bf0ffaa0fff03f9ffffffffffffffdbfd7fb79ff
  | 1, 7 => 0xfff249492ff48092457ffff9679e79e7f2557f4bc911d740763fffc93fffffff76fb5fffffa7b6da69fffffffbf7deb6dfed30006dbb6d00b436dba80000fe7e4f0474419f487df21fffe72934d34c0000000a1d5f1455c4800000000066da800002495093
  | 1, 8 => 0xfff924fffffffd92cd7ffff49ffffffffb7fff5ffbbfffffff3fffffecb262ce9b7caf24c3dd861861c71a0060f3c6104644200000000000000820441045004b2cb2ffffffffc3440baf42dfcf3cf3df7e7df5e7aceb8ebb7b6db6dc7fba078f3ff9047e43
  | 1, 9 => 0xe3be3be38f0e307fe3f8f73e779e79e71c7cf1e3cf19c71d72c924823f008bf07e880fff03b1e78821ffffe902f3d675d7440fff0c3492ff4829655fffff126db6db0004c81e00abe001f80d24924bcf100009f7ce208488010410438e080070c398208a00
  | 1, 10 => 0xb6db6d0009903c00002492897f1c71c710507103c911c7007239e79e7fe3cbfcfff8cfffcbfdfffd75fffffd67fffffffffcafc9fc9f0830f127df03cf30f76db6db79e7c79d3ef9cc31930bffc927e4bffe0bf995fffffd9ffffff24911254fae7596256c
  | 1, 11 => 0xe38f7de38f0f7c79e338e32fff1c71c71c79f7a3cf19d75d76fffc10574bfd70e5915ffffc6800000041000420914000000c2249249fc000903fe202db40b67ffffffffffed5fffffffffdb36db0c3aebffac3ef9d6dbfd85e79e79c7ffbc78f3d671c75cb
  | 1, 12 => 0x492492fff44003ffffc9257200000ffcb2804b7920d400000f78e38e38e3c3081e78ce38ca9030c30c38e1e39f0c398619a11e38e38ebaf6eb07be378ef3e57ffffffd2557d57f995ffe07b000000134d9d31648350db3c2249249360001604d84079201ec
  | 1, 13 => 0xfff208fd2fffc1fa657ffffec71c71c718787103cb19c7197238e3efb8f7c38f1e7eee38cb960017de28a016fe083100001bf924924f3cf8f38008010420417e97e97ffaa92bffffff93ffcffff4d3fffffff7efbdffffda7b6db6dfc955fd7fe6536d80d0
  | 1, 14 => 0xfffffffedbbffffffebfffcffdb6db6f9e7c79d3e501e7907bb6db6dbfff740ffffff249fc87fffffffffffffffffffffffff492492000000000157c0017007f27f279e7c79d24f81e21878bcf3c01b6ffdb5567a4ebaeba7fffffffc955fd7fe657ff81fc
  | 1, 15 => 0x49249203f4400001dfc00170073cf3cf1c797f83cf19f7d97f800030c0000000810420000049b6db6dfffffffefbf734d74d3b6db2cfffffffdfaa83ffe8edfffc927ffffffec966bffffa4fefbefbfffffff5e7ffebaffb7ffffff3c9153d74e254f3813c
  | 2, 0 => 0x6db618eba66e80fbe77ffd7e4124924fe0117e1ff101ffe07f3fffffffffffffedf7ffffff7f249249b6dffb5000002495000fffffff3ffdf3e7dfffcf3ff7a0820871c307003cf18c309303f4bf489244495f27fffc0ffe6492480d8044d87b4407ff81f0
  | 2, 1 => 0xfc9fc9fc933fd7fffc3fffcffcd34d37fffffffc34e69a76a4c71c71c7102872e18421c70069ffffffff9f5ff6fbe77df65fefffe38ea0aaea0fb223ffc0e479e79e71c7dffe3cf19d75d76d861863ffd9bf05e7aceba4bb0082082000000050c000a28024
  | 2, 2 => 0x2cb2cb000000028614e59459673cf3cf1c787183cf19e7997b8924927c0002409f080b2c02d80000001800418304000618010f3c208fd2fffc178613aebaec7ffa497df7fa417ffbfffff903fffffffffffffdb7eafb6e3fffffffff7dfff75ffeffffffee
  | 2, 3 => 0xe38e3ff3cf0f387de3b8e32e77fffffffe7d7fdfff9dfff97fbffd24bcf3e1009f7cef3cc881ffe104baffe9072cbbffffe00f3cf3cfffcc92979eb28a12a47ffd967ffffffefd76bfffff6f6db6dbfffffff4077f492fd2724924807fba07801100005003
  | 2, 4 => 0xdb6b6d00b7f6dba80000698000007e0117e1ff100db60343ffff01863e184967c4f3ccbc5f93f92492224af93f87f279ff0db0db00000002b617c5b47167fffffffffffffbedd5f7d47ff9e79e7ee3cbecbff8cfffcbddbefbee07fba07d0fbf8a2fe27
  | 2, 5 => 0xfffe38ebaffeb0fbe77ffffe571f71f71f7e71c3cf1fc719f29b6db6fcf183c09f7cef3c4bd80000822800028608000000034ffffffffffcf3bfffffdf77f70618618e3830e1c30e638e28d3ffd24bffffd20fffffffffc80492001d0044901f4407ff8040
  | 2, 6 => 0xb6da28ebaffeb0faa03ffe8e50006fb8b6800bf82cd400000dfffd043ffffd207efbdffffc81b6db6c1ffbe1fb07bf861fe13ffffffffffcf3b7dfbbcf32f77fff3cffd7fff9fff3bffffffbfffffe492224aa9c5b9651659c71c71c77ebc68f3def1c7fcb
  | 2, 7 => 0x1c71c71c70c10b861cc5145120e38410e387841c30e638e68036db6dbfff740f4077f000fc06078079b6dddb50600601d040802d02ddb6eeda8360000fc0067fffffffffffffbefddf7dd7fff93883aebffac32790fd2f3852493cffffffffe093124950b7
  | 2, 8 => 0x240240fc022fc3c8203f480f87f27f27fffffffe4fe1fa5e7cfffff4bffffdb5ffffffffffe7ffff80db7fedafb7faffffff3ffffc9fdbfffd7fffd7ffffffc924920005dffe00000925424ff4bf4bffd5495ffffffc9ffe6492492000000000000492012c
  | 2, 9 => 0xfffb6dfffffffffeed7ffffffa49249000000017fbbe492b90000000006d540500335000fc07ff9ff9fffffffff3fe7fd7dfb01b01b000000003603c0b43060006db0168001e00cd4000000ffff6d92fffd2f24f7fffffc07d75d75fffe9c67fffff3cefca
  | 2, 10 => 0x36036036cc0280003c0003007fffffffffffffffdd5fff47fc61861801c340300073000340249249200045f8000006db01bcfffffffffffffffffffffffff9248007e011241ff101ffe0103ffff93ffffffff6ff5fffffe7fedfec4ffba4ff93fffe07ff3
  | 2, 11 => 0xfffdb6fffffffffffffffff69fffffc77dfff7bfdffbfffffefbefbeffffdbfcffffffffdffc00007f248012504805000000cfdbfdbfff77fd7fffffffffff8005b6800005be0000000006fffdbfdbfffffffffffffdbffe7f81f81f9267faf93f87e979f3
  | 2, 12 => 0xfff000fd2ff483fe657ffff207ffffffbefcfbffeffdff9f7fffb7fb7fffffffffff0ffff3ffffffffffffffffffffffffffffffffffffeefebfffffffd7fe7fffffc9feec9f12eff249fcbfffdb6fffffff0fffffffffff849249200000005fc405b6816c
  | 2, 13 => 0x1fffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 101 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 101 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 361 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 361 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 361 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 361 then wireAt i else 0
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
  | 5 => 2
  | 6 => 118
  | 7 => 1077
  | 8 => 831
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xec02ef2bdd9733f3
  | 6, 0 => 0x915510a08ff4e38b8f86f9798e2291118c6ca2ef886772bc882324b487924bcb86b108058573d64781474f61809fbd867f1426547b61ca0f79c15e5f78bdf46a77081b0f733468a56f96bc206ce96c3b6ab6432e694e8b3a688f37eb685d6971630250e15d953507545903ac51a655f951365f464fd564e74f8a455f4952e1bc4883663d4780496b432de64f3f45516a3e9368923adf37463add6534384c9156362c13cc338d46a22fc238392ae781322ae76e44297fb6502975f75c262a743325a086ef252c62dd2266ce1e1fa072d41b3345991856d96118121ba21714770815b7a10e11cc910d0e0dbc420dc085b70cc2b5480c3c65bc08e7c1750159bde8
  | 6, 1 => 0xffd28a94fe6bee6dfe6ae497fddeb004fbdeb920f602202df5c99b06f307fcc5ed0b9d53eafc7e66eaa3d4a7e8cb7c2ce76cbab5e617d1dde5dfbd34e2cf6dd3e29529a0e1a43d07dff65c76d69e9b40d5e8cc24d456a8ced229e645d05236c3ce9b8a79cc6d90d2cb987950c8ede397c53ab1d7c3e3d5a9c31d3b7bc19ddb00be28b754bb73fcddb97e363eb7da06f8b68b9f05b58494d5b48c300dadd41722adb525ccad7ca0a5ad374532acd3e508ac982308a831fda4a15e10c49f4e0fec9a5731a2995742a69928b3019893104297ef8ab2936d94ac
  | 7, 0 => 0x1297dbf81295148f12373fbc12344f22120d0f3e11ded80710e7060f10d0e74110b46cf90fd0eae90f6354fd0eda3acc0ed0b87e0e2613790e07e7d70df55ab60d5877940d3721ed0c3f7a660c0fd0530bf9682a0a91bd830a102759098867910909518d0908571508ff05a50897378e0891d3ec0854b33408496d180846faa1080d9ecc07f001d107a8ecb8079d593f077c0398074f51840703f3cf06c574c4069ee059067b72fa06702c4b057cac940531292b04c274a204bc7839046c56c70414915903e9481202f837d302dd727602d6b5970218019b0217f6ea01e3fbdb01dfd2d501701e9d0139acb000fc454700e3454100ddacaa00957acb00296a2e
  | 7, 1 => 0x20e5525020bfad6f20bf63c920a9d5a3207819f8205b4efb20404435202fec442014f6c61f83d1e61f39f1401e9b53ed1e99c3001e7eb14c1e2f2aaa1e01f7391cda30641cbc460c1caf01861c7cdbcc1c60800f1bcad3701bbca6341b697d621b61e0a31b37b0251ac9a5c51abab8251a8af6b41a10a4a219a372361935201219011df918c949bb18734bb3185335d2182d10ee181c0ca318110f5d17dbd64a17643bc316ff47ca16def0d516aed34e169dd27e16266467162174ac160187df15b7a10e158c7cfa158a5a4a157ca56d14e560e0149d587813ecef1313b8fb8513b0aa69137d159a13593a4e13468ffb134569fd130fd46b12dfbd1b12a578e8
  | 7, 2 => 0x2ee83a8a2d9f33e42d13142b2d121e5d2d054bb12ce16d0d2ccd9d472c76e7bc2c46766c2c0bc31d2c09cb8b2be875e42ba205482b986fc92ae907422a9d14172a6230c029ea602029e34875295b615629018c1128c9e06028c747de28b5ac2028a985ec2891e9e2284cfbd928124cda27e6dd3527a473212757f5d6274327e32719477c26dda5a62650a4c8262a7433260f2fa52604191425fb628a25dd33b025b64e9e25771f2b256374a1254f1657254d36b024fa38a2245a8f7724510b1c2433e4f42415a74623d89a0723c623d923c3d3e623aa1506233fc4e7231151c222ee679722e8322522bfdaee22776461226d89732239875a21fc0c0b218e6eda
  | 7, 3 => 0x3c1464d73be97a793bdd40a63bdc04213bc6ce883b8dcaae3b8770e43b56b80b3b161c453a98b8af3a6dfa2b399a680e399419c33990b6dd395d73d2393e29753926d0fb391876fc390a1faa38b4604b389f2402382406ff37ffac0337c081193798d1393786d8fd3757743e375409f436f1a53636e9b4de367e9fd2366f70bd362e5c2435b5916a359441ce35687935352f18a335179ab534ffb5ba342ef2dd33e5cd2933a2557d338cd1a73315346132c06a0632607e9c3229cf8a3204fa4d31ddb2e431d426d330f8a76830e893b330de91cc30c1874830be633530ba657c2fc63f272fc3c1782f97392e2f890e292f3605002f2b60ce2f2788eb2f24dae1
  | 7, 4 => 0x4aad0a2c4aa6d8864a80849f4a50ca2949dd75b749d14abc4982a83a495d7fa1494dc8ea48eba98648e27d6448d1af47481ce8154800850a479248a74763d512470492d146a7880d466fb4c245f9c48845c7f056459003fa457ec83c45553f88453a480944ea75fb44acb681449cab7f44902830446036eb43e3e15643c02be143beafb743258224430dda22429fb53d428814b9421b4828420c42fc417515c3412b806d4128b85840bf425e40be11f740b0f8cf4088dc534062af313fe620f33fd65ae43f9a5c103f66c5853f48fca23ea6761b3e9706b43e7b3bf63e64f3fa3e5d2e753e5784fc3dd4e5803da1925e3d79f0be3d6d90453d41f7523cdabede
  | 7, 5 => 0x5a9ace705a25d20559f643b959a76ea159328e7358a719bf5890981757e148c157070c4f56f9ffcb56996fef569187ca56650c99564a253056156b0c5613d8ca55cf1240555573fe5549304454d6228e5463fdb553ba1c825392541d536a91e253580fea526d246d521f59f751b27c0b5171bdfd513ee17650966fb150966779505c8c79503cfc324fad27fb4fa81e234f82f77d4f3dc68f4f07017e4ec86d5b4e8b8b504e6f646e4deb8f024deb255e4dd8066a4dab52544d9dd3c94d8ff10f4d3320ad4d2bcbe84cc975b84cbfb1264c9e3ebe4c87408b4c63f2f74c2ad3174c1affd44bc468224bb054c54b4b224f4b49022a4ad4bf8d4ac1297b4abd1714
  | 7, 6 => 0x6bf1dd566b71051d6adc270e6a49066c69fc764669cebe9e6981ab5c69031bbb68e334806861f12768619d0b683442a467dd3c0867a26e0d6770f194675cdf6967506bad67501ccf670bb15e66cbbb60661f6e2b6608295f65a3f96a655ad61764e4a61b64e1c78563e0daa363d7187c63714ac962fb681962ccf2c4624e870961c4ca096176ff9361509309612b9dd161109d0b60c1d931604d690f6024a0b25fe8db155fc5e48b5f57bf115f4c422b5f0aed525ef28c9d5e5e39bd5e2af37d5d637a325d448e255d2738d75c8581a55c6626a65c09abb45bf34b495be9bf4c5bcef71f5bc1c96e5bbbe13e5b938a5c5b5bdba75b3fd6e45b0364165ac5551e
  | 7, 7 => 0x7d2cd0197cff4c067cd451587cbb4c977c35fc257c23b9497b6994847b57b2a27b4e4f277b4e07a07b3f20127b0d64677af0fce87ab7df917a8977857a804b1679fe75a079a21aeb799c2c06795f62b8794199d578ab144578133988775abe1277454c1d77353d23772dadb277210dc976689af4763e52c075ae762f75ab53c2759330d2758401bd755246127513904c750eb978750cc31e74cef600744c28c073eb9fbf73dc9290737b8eb1731551ac72562a0c721ca432721be5d971483d0f708d871c703e554a703e3a6a6ff16d826f4287fe6e295eb96e0f47026e0351376def1a866dc9ac696d9e77176d1c5fc06cf6ca2c6cf2899a6c951aa06c895a61
  | 7, 8 => 0x890b0c58890870db88f3d1a288de689b88afa992882df267881bae09880948ff87f899fc87ef607b87e640478735070086a4b7d686a47f5d868e9052867a87588676cf71860495ee85c0b9b685bd055585ab3a86857d0f5785325e86848f9194847892e4846c584a8469c0f9846045eb84554d6183ff06fb83d55b4e8395fa128338b34d82f8a7a782f8317e82cf094782be731781f9df8781e18a5581ddb13e81c5efae81ae02be8159c9f080e6c36080b062338090e31c80761e0080722047806297bd804e43568028538a7ff077797fa104557f7740317f570ff07f0b25807ecb9a337ebd748f7e836c017e1641fe7e0913087df312cf7d996a0c7d6c15fc
  | 7, 9 => 0x993a630598e36a1298840e31983f724e97acbdb1979656a29752cf4796ffd3bf96e4dc7b962b3474960216b695dcf3a8957fab21957ad5039531e0ab94f64d1294f202d4946fe80a9430861d940676a093dbdd189346e5669329b468928f72799250f5f59163212f911ea9a89113a2ba90e33b3890e1406c90a06d219063591e9041c92b8fa43def8f6d02cd8f3b64ba8f15c2b78f0e14ce8ef38f198e2cdb3d8e112fb38dafcf868da15e9c8d9f7cfb8d5841f38d44168d8d37705c8d31ab898d289ce68c19c0bc8ba786738b96d4848b4deea98ac96ee18a93fed68a6c67b38a543bd98a35996589ba255089aeb17089a815928972a068896c9c9e893e6377
  | 7, 10 => 0xa8cdcb30a877353fa86b7947a84df81ca84c7657a7df69cca7a52599a6eefa16a6c104b2a6a4e888a637c91aa628c0c7a6076445a5efcd55a5b7b460a5b07493a56db6dba53e5d47a4dddfcfa4d3afe8a447af73a441a39fa408e3d7a3b43106a37e9414a31ddd0da2fbb8eea20951b7a1d88848a1c4a359a1808c45a17419bfa11191f49f6208409f25729f9ef5815a9ef1b5419ee8402f9ee672889ecfa8da9dfe9e7c9dede79d9d693aad9d6834e89d66ebda9d3f32d69d3006e09d16fe069c5cfa4a9c5450049c542b6c9bed21319ad50d409abc16a09a6c5c909a5731a29a383f6a9a1ae87b99ffa31e99f0740999beb85e996a544a995eda829944df5e
  | 7, 11 => 0xb665f7e0b655174ab5f12616b5c738d6b57cd63cb57b861fb55c4863b50de9bfb50ca888b506019ab4ccb289b4c678f3b4ac0da2b44b4698b3dc40a1b3c7197fb398956eb374fb76b34acaf8b30c7f63b2de4f3db2c32d25b2a1d77eb2547671b1ea7882b1cfdef2b18dea06b0e19e3db0e010e0b03607c1af9d1730af58abbfaf52cb6aaf4ae345af18598aaedefe89aecd5a69ae98a93cae96334eadc0bf04adadf519ad3ce00bace5c93aac9d4b7eac82173dac5bd2c7ac52b293ac523555ac1fcc24ac124d99ac013418ab5ee949ab53afa1ab267fe8aad8b033aa8805b3aa5ff9dcaa5f4975aa1d5a1ca9ea0ab5a9c4022ca9bdbe5fa99d8d6aa9005b10
  | 7, 12 => 0xc5baed76c5321e52c50b2570c506b13dc4f17584c47e3942c47709d4c45c655bc45af3f8c403b7dac3b68ee5c3a8c66bc3376a2fc2cd0c77c2c98d13c2a846c5c28f7a3bc27ba007c2033928c1ef4465c1e6d52bc1af5cdcc1ae50e5c19019f2c1609695c1275bc5c09d1c90c0984b31c047c27ec03691f8be47eddbbdfb7090bdd6c696bda6d551bd67066dbd339cbebd0e6ebebcaeb2babc9c0c5fbc1796e1bbd64e71bb9b624db9b0e6b0b9a197a3b999a188b966b376b954e260b9042b79b8f8d12bb8d73c9cb8c5fb2db8c43766b8b50851b89f86c5b89cf869b88b34cbb82f4b4cb7dc52c9b7a1f54db78e6097b777c4cfb7599c14b719b056b69bac16
  | 7, 13 => 0xd6324223d613055dd56ceadad544ecead4e71ac7d4a2d4acd4a27a0dd4501e62d44bf036d411b917d3eaf761d3c5372bd3bf3db6d3b75591d2f06e18d2ca58bcd2ba8ec5d28a48fcd27dc9bcd260198fd17678aed14c61b5d117f313d0343197d02833bacf92f234cebd5b67ce9ae0cdce860bb7ce50cfe5ce2061b1ce143b7dce09ffb6cdf784aecdd53e1bcdd1fc9ccda6858acd88a925cd679067cd3d5fe9cbaffdf0cb9fec7acb6777e5cb66181bcb159846ca413250ca3cff01c9e741a6c9bb2ccdc963e4c0c8c49cb4c8af9a56c8acd4cbc8a1fef6c8a1028ac8755623c87414b8c8677298c861f688c7ac80f8c7300d8fc71ad989c6ac3bd8c639282c
  | 7, 14 => 0xe51bf545e4a125cde42b15fce4107ca4e3e840e8e3d9d697e3a16ab6e2bad37ce267e2dce24d3f82e2443485e2326e0de1e14b26e182da1be17ae10ae154300ae12bb335e123dac1e0d10892e0c3e70de085d8abe02ea024e0277a65dff65c76dfc005fcdfa911c6df9f8c10df2f56a6df0df2f6dedfcd84dedefa8addc4d42fdda7b50cdd7ee344dd53bd86dd35b4f6dd29083cdd1950dedd0386cadc6b6999dbf4f892dbef145fdb93dfc7db792978db57c61adb2f55cddae8fa02dac79d07da208f12da117184d9ec8cf9d9c529f5d9521e35d90dbaecd8c02ba6d8ab8c6dd860e58bd82b1f97d7c9d0fdd7989f31d7885f1bd743ead6d6ecf6dfd633f60a
  | 7, 15 => 0xf6103414f5ef83e5f5cda1f4f4ffb16cf4f61812f494a606f48dc47df3f424f1f3e928d1f3c09ea2f342bbfbf31cbe89f2d50014f22a66b7f21c923ff1d30ec8f10f8f43f0efa983f0dd1ef9f0af8180f06eead0f06e3af4efd70c9eefac982cefa14a5eef237065ef18e4afeee682d4ee5d5774ee5c41c7ee573222ee545ea6ee42a838edb65947ecd6a87fec171f70ec0c0acfebbf6fd7eba62559eb5b6847eb28cc14eafc7e66ead7139aeab87239eaa74662ea724ce4e9f3e171e9f30323e9a35f3de995b463e898e48ee835be74e81538b7e7f61a17e7ed8c62e776ca17e74ea068e73c13c8e70ad82de668c321e65905a8e6422b07e5fd3d0de5d3c32d
  | 7, 16 => 0xffef333fffd52eb8ffa51c9eff8e117afeda9194fed01455fe6bee6dfe2600bafdf39789fde618fefdaf2c18fcef2995fc821ce0fc64b55cfc50582dfc4a3acdfc09642efc05117dfbc7885bfb97cd91fb3647f0fb15e084fae01976facff10dfaa106b5faa06856f9b12052f97bbcf7f9664453f9348253f90d2aacf90d0fe3f905cab7f8e60afef8d54773f8b10098f884a177f87247fdf86e9ce7f837bb85f7f40dc3f7db01daf7bc009cf78595cbf780c77cf75ce064f724aca4f719cb24f70f0a71f6fc0241f6e9a8adf6e335e7f64e45d9
  | 8, 0 => 0x13d5d67113753dcd13741cbf12afea6012859ef012621fea1203cd3d11f56dd811f2fca411aa665d10fb98ac0fd78a7a0fc3b1df0f3ad1d20f0eb80d0ebf39420dc84fe20d7d6c860c773f860c61d3620c0d30c80bfe0a830a944c7d0a7c280e0a79ceff0a39349c0a1fa6d60a165c0409cffd82091c8009090539cd08f35af2089092cb0833f08107c4f17b074f5184072b442106e1b52406d9ccff069910f8068a0226057b545f0542e9eb053879fc04d926380455b2390449746d039fa6b50335e21d02c61e3b02b569a2029f3d03025d084f02364b0c0207384501dbcf080177affb0163536b0149a9e5012c772401203cb5011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x29c14690299e18fb298a64c928e43b1e28c93b4a281f543527fb74ab27dc96a027b71d74277001772603f20d25cf8ed2254a64ef24ebbc0224b741472406283b2337f35b22fecb4122a83ace227957f7224ab55920fe59dd20e98c79209f67771fdf7d941f6c42e51f3737ef1f1de2f31e4a28f41da0ad9c1d6cc1251cca14431c726da01c4f9d401c4397801c21cf931bfa5e071b7a5e6c1b3c369e1b37b0251afe2ed51a9c5f011a8a871e1a80a4a91a512f1a19d9378519cec221191da05118f69717182316f117beeb92179e92531795e897175364fb16bebe4f168f19c1165c071915d5932115c9f8f4158a5a4a1526407d149d5878143b447a13e03d40
  | 8, 2 => 0x3caadeff3c82caf53c72e43a3c5548163c1a0eb13bef7fd43b7a38d33b772aa23ac240543ab903833a93fdb63a3de66b39def1f939c157c73958a0f338e1339038b59803386f3fd6375cae6736c21e2336b8da2f36a4a3bc36703f8936650291360eea82360b263135758c3a353ad8eb351f4ba5351a71ab34f24128343d60ba340a2dc33380ffa732f7a62632ebe777326090e2321af59831f62cad31e4c1ee31cd2cc231caa44b315793512f2788eb2efa42272eaf12402e8161812e4d59812e33970b2dc2dfc42dbc729b2d8692982d85324f2d5db3a82d4e2c012d3e919c2b61d0852ac29ecb2aa02e0c2a92cbe42a7f57d22a709c152a4383fa29cf964b
  | 8, 3 => 0x536d36bc52d9dbb35288adbf5259d3f651e8ca485169f3c25148bef55146eedb4fb656414f82f77d4f47666b4ee79c974ddd2f934d654bd94d4d1ae64d1f0d0a4c197ce34b8bd0864b7de2204b4f885c4b1a6c944ad6c4c94a65c9ba4979bcf248f2133348729a8747aeab82479b573f475dbbe84750e8494732c7a14719203d46710d20451cc42c44bce07c44a1f9124464ac9d440ef93743ef3faf43cc671743baff444328eb014319324342a966054273a13c41ee016441ce8a6741bedf3841a5e61041579f7d4127055140c24e17404f1c0b404bf1993ff68f7c3f3c68383f2081f13ea9d6383e70b6583dd5d1c13d79f0be3d4653de3d421e443cecc752
  | 8, 4 => 0x64bf7039649c97a1640b0b2163e0daa36379968f632cf89862fdb38362e4a82462df2e22628e8b8f623d59bb61ef8f4561da8d7c61ba2ea661acaf40619d587e616e6cfb615cecf9611f4c9560e2837260800df6606bdc575fdbcaf95faa0f485f2c42f95f0aed525f0070025efc72495d9313835d2578a05d220a4f5cd9d4965ccd19515c99a7b05c4f4d0e5c2d37a15be9bf4c5bc117205b642e405ab1743c5aaf22835a718fc25a659f51595bcad8586cdc5d5843cc14582c6ced5709eed657071c3856f6dacc56d70d6f56cab36256bc14ea55b0691a5534d3d154faa4b654e7127f54c439e754b439e854acda40547a381d5464510053af9a6d53a138d5
  | 8, 5 => 0x7656ba3b75846a7275799391756a51b37506df3b744b2fc67432ac4a73f5bfea73d6544572973ea3723112c2722f1a60716e180b712eded37124643070c409cc709f29e0709007b3706ee5426ffb47d66ff842d26fdeeb236fbcfbd86efb5b9c6ecbe70b6e9f6f316d9071996d7021b16ce1db266c7230226c6fb5386c3fb0cc6c3b3fd86c2af9786c0355d96be59fe46bdfc9916bd100ab6ba28d866aa615616a49ed7c69f7689d69f4777369a020e96992b6f76990f250698745fb694327da6905f1de67fd978d67372ecf670c27f966a83bea668492776673a3f36633c4bb65ac0cb865a9e554658d4dec6589e6d0653f8376652ae403650d018564fe0ced
  | 8, 6 => 0x887fc317873abcfc86f6d09986ca8c49862c0e7885e9baae8494356b847d64f5847427a6845f52cd84515c62843c7a3583a7510f838f1173834f786381a96b4a81825f168166b812813494a080f867438065600a805cdfa18059a2527fd0a08c7f4e6f717f3218677ee6df907eb1fcf27e66cd0b7e29b6107e1a41d17e1902957df89e587ddf8e827dc5044a7d7af2fe7cc8d37b7c5139427c35fc257c29ac4f7bf5a68f7be69e977be224367ba151157b9511f57b71e4607b34b1e67b0689127a915ed17a7d51517a73dcc57a72d59579fcbc3979eed83c78bbf1df789c2ad678684b4e781bbe8877cf2def77cb5356775fe21d76f5200b769239d8768099a4
  | 8, 7 => 0x99e605dd9980045f99601a5b99563c299953801d9856c76d980b978697a08bf0973ed5bb96d0746a96c7ac3d96bfd52d9625d4d496207c3895dafd7595b9b45395a5e4029570bdbb9510fdda93ed392e93676f2d92e0a5cc92b76c1d9292db5692271bc392251e769222e770913f15cc90bff9e990bdf7529073265d904481bd9016997d8fd5b8278f7e85b78f15c2b78ebcd71a8e8a72468e6174548dbd45de8dbb17a38d8d8c8c8d7050208d6196138d4cfa1f8d217f1f8cf9d90f8cf5db518cac0e998ca426748ca131358ca08ee28c564a1f8c2c63ac8bfe1f158bf9ac1f8bbd1c568b313f378af104c38a80765f8a59084f8a31c075896c9c9e896c6154
  | 8, 8 => 0xb0def860af18598aaec60e88adb40031ada2c284ad5b52d7ad59fbe6ad2b887fac6a2aeaac0707d9ac03c689aba72f48ab8343f3ab31a285ab24231eaa8f5ebaaa83b7faaa57ed2baa3c91deaa179779a9dcb0daa9b5990ba9167427a8cdcb30a8b166afa854886da8249728a7d6ccb2a7b45779a7451c10a707e295a6c36e48a69ea38aa637c91aa5e1048ba595d4a4a58c2264a4df4548a4219285a3bc95ada31aba40a2856c09a1f93924a1b7ccb9a11191f4a02f27be9fe86e8d9fabd1cf9f665d639ea809f79e9534d49e937c8b9e7fde839e2ebeaa9dfe9e7c9d99e6009d74f3089d1eedb49cf9dcd99c702a6a9c2db8489af4a6149a6fb1559a643424
  | 8, 9 => 0xc2838668c25b793ec24a4dcbc1d0a481c1c961a3c1a17268c1162fb5c0b1d38bc068b8e9bf604b5fbf203be4beaa9bedbe46a967be3cff8dbe351768be137c31bd29a123bc99bf6dbc61b383bc493651bc234ea6bc1bf5eebbe65413bb73ec4ebaf6b536bac7e909ba5dd02cba304ae5ba0fad65b9a9397fb94a71c2b91526ddb8fca74cb8df7cc3b8aa9a25b89f86c5b873dd03b777c4cfb6ec6992b6e1f9a3b6d8d75bb6b87180b6ad522db68da774b6074455b54ee1f2b4bc9425b428e0a8b3f98d29b3a73663b398956eb36f1e86b359fd8cb34acaf8b3294770b30751c1b2f317fab2de2e72b270e6dfb1c03c6db1b9b89cb1902a73b1835a13b12b8a76
  | 8, 10 => 0xd4faffb6d4f91132d4e71ac7d4950c5cd3360f72d2ef6187d2cc32a8d292fa8ed220727dd170931fd1300d07d12c9509d0a58c92cf2bfc21cf1e1ca8cee4c0d7cdfdc547cdf784aecd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77cd087d4bccf7257bcce12fccccb1442ecbf8a2e1cbf453a8cbc2a3a1cb82b72ccb56f0a8cb4cccc0cb078035caff024acacc134fca6bc390c9dc7472c9819739c93813c2c88e04d1c8056c20c7b2b977c77f12c8c74fc98cc749d4ecc6ff1725c6b13515c6961c3bc666052ec665ab70c6160ec4c5b466f5c56e85b2c520b378c51ebd74c4fea445c42f1e97c401c7bcc397ce49c35c2706c31a71ffc2f82f95c28895cf
  | 8, 11 => 0xe7529919e7484ecae6c9add1e6c5ad87e6b6c017e682d354e65117a9e62d067de605e7c2e5e6e061e5b9d19ce5b3348ae591dc4ae548998ee52a3fb8e4f1973be48b24f7e42de242e3e7eb29e3db6be9e39c45fae37423f2e2b31bb3e2699555e1daa23be1b418c1e18cd7c5e0ad28e6e079795be05891e7e052c65fe02ff8c6dffc3c88dff6d8e6dfae7212df7e4a35df752a01df632782dec9a6b6de2301cdddcd7784ddcd5c28dcdb46dbdccf8335dcae7700dbe4cf51db8f2f5ddb8df0b5db22e5a3dadfddefdac79d07da67937eda3e4308da3bba91d8a058a1d7202886d70629ebd6d9413cd6d774dfd64c5e49d5a17579d58cc4afd56e1b5dd54d50f2
  | 8, 12 => 0xff175aa7fea82cddfe27bbcafe2600bafdcbb131fdae81a5fcd07d12fbb07c3ffba4bd59fb97cd91fb8c9ad2fb7f6cb6faea3f8cfad91c3efa8ae9a3fa61561cfa15893bf98822def98187cef9305a69f8213c27f7e6f7f4f6ba45b7f6b1a46cf6775773f65a6128f61bebd9f50052a3f4ea3e47f4d53b27f498f3c6f4063ffcf3f7ad9df3481209f2d2750bf284aa95f2721ab8f1714c2bf1585dc2f110d2ecf0fd7c3cf0f93e04f0e506c5f0cb414af0ca0198f0c94cbff0af7675efa22a00eeeb9debee43f5cfed4cb68ced407379ecdca221ec49cb77ebbf6fd7eb94363ceb6e52dfea52f08fe9b0e5b2e98d012ee92179cde90c618ae7919837
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6cd087d4bbe137c31b2f317faaa179779a31aba409222e770904481bd7b9511f56992b6f7586cdc5d3f2081f13d421e44343d60ba31caa44b2eaf124019d9378515d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1002080050440c0000003000000030001420e0001840c0060881800401046c02a4089805481000000038000e10000192200002044000009080621412040000c2018850480c0005080460c12036c282408000084000002083620c1203000000000001041708a0901e110120400000004001444000000000a04c9200
  | 1 => 0x21a208004244100020083000121040018a20e00154410000b08180002104002022080020040c0004082000c0104002822080005441c000108180015104000242060003841c0020081800951070000000a00038410000b0838000a1030000c20e0040040c000b082000061040002420e0003840c00000020000a104
  | 2 => 0x2107
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80
  | 6, 0 => 0x21418c1e0480c0c3c70d182c38702282090e1c3880e083860a10182
  | 6, 1 => 0xa1488d0e2828c2804283221c78326309050a3c2020a148830610091
  | 6, 2 => 0x2a3c50b041c28d060c50e04507070a0c40e0e50095021c3881a0c80a
  | 6, 3 => 0x1872e583881c501870a1c3910e24a080e0860d
  | 7, 0 => 0x2aa4fa84e54e2628952230e88a9c0e1d087407cf1d2a70d953454c98
  | 7, 1 => 0x423069506cc19c6454e1c0e1d8b05eb96ab580d5a30e4531a5450c98
  | 7, 2 => 0x4070a9c28e03870ea4e1d5adc10a0ed8e353eb438738c41190ed0e9d
  | 7, 3 => 0x2a1c18f440c5074a74387581d903068188772846850e54114380c527
  | 7, 4 => 0x4105072a686b4321c11e4eec0a1760c39e2a8418314612aa64e949b
  | 7, 5 => 0x327d79c50713030635ca3600c19b025511c561d5831a3d636606543c
  | 7, 6 => 0x4e618033a541872a803a25e1ca874e1ce940e94e956c1c387346839b
  | 7, 7 => 0x14b908d060c387641ca153a795212a5531c2a781875c28aa90454891
  | 7, 8 => 0xe7019e60141832af03a634a54b1641d93642d021c62440a32af06ba
  | 7, 9 => 0x581c187067538702a56a914c409c4e710073a8039d2aa4a15443c387
  | 7, 10 => 0x3cc813a42b8aba3a610b71a043876cf4eae681d0aa0ee50aa426cd94
  | 7, 11 => 0x4645083040c3870e3521a6c8c3a70ec03b90674e833a692877229699
  | 7, 12 => 0x1aa94074e1c51a40ed7b22a1da265a0cab65828a215c6901936d4195
  | 7, 13 => 0x68de3278841075ae8e8f2a843a606997ae040d521541ca9d0470a87
  | 7, 14 => 0x1429403581c487240c3a33a78eab521d2993a0d82d46743882ae5b14
  | 7, 15 => 0x32dcd870eb97831a3c6af3a09a23421db2c6c1db340eb4f874ea5414
  | 7, 16 => 0x4e0c1831e5439e3c7510302aca0756f5e07649ce030ea158f728438a
  | 7, 17 => 0x4c0d72b645419d38a13870e1cd95381cfb9388d72b5e70395789d3bc
  | 7, 18 => 0x361d5a2303ce95421d7361e0d907561c39d04d13150eb17152a04a95
  | 7, 19 => 0x14b48b62ae0d836e1d607020d5870e6939522d9b9942099110e8c29d
  | 7, 20 => 0x2a0d78d38547874290aab2a54107620d4b2460d68702e4a1472a15ac
  | 7, 21 => 0x34ed1830e0d1ab021ca9552850ad2a74e113ab1381064410328acf0f
  | 7, 22 => 0x40a0a87061ccb86e0cd2a3ce5181060c38742a0aa62a1d2195c2542c
  | 7, 23 => 0xe1d7070e0c3aa0abd9a1221ce870e1ca9d4688d9532383af0e9d32f
  | 7, 24 => 0x72501ab140d1b13c0c19c581d5950e0c18204551ba2c547a14254203
  | 7, 25 => 0x627579f0e0ce8436557a838506ac6eac2a00e98387563c1374855828
  | 7, 26 => 0x7255087068089c0a1c38f7404e872ebc183261c5230ea5c155871583
  | 7, 27 => 0xed8c2b420d1813470e1e78e450306711031e7d59e14e51870665a0f
  | 7, 28 => 0x4a0c6a2061cd8242bdb1e42e121552dd2a86e7008d0e88a8a441c8a8
  | 7, 29 => 0x4ec938714442217255a0a3c54a1b22b839508510873ab43830e74895
  | 7, 30 => 0x429120702541955a1d70706b03831a98315726469f064531d0604e2f
  | 7, 31 => 0x621db07025128370287874c6cc1c065549b5684f07061c21c3ac4e32
  | 7, 32 => 0x66991d727468712981a83cad70322d03a8060ce2b28614bb6c1d68a
  | 7, 33 => 0x3465419c0e1c3a62abcaba1e1c38d281ca95
  | 8, 0 => 0xe1ca956c84e2e36710950e743ab3804e072a1ce83587969c3af1383
  | 8, 1 => 0x65488142ad407423d0872a5571c0e1d4950ee4383381de322a1ce95
  | 8, 2 => 0xea5f07621ce1c0e70e1d42701830e9979c0ee8aab3a54e1c0e1ce9c
  | 8, 3 => 0x5c0caa106556b70e44e1e46550a70eb00830e1ce0f4274a9d0e1d095
  | 8, 4 => 0x3870a95440c3832a850873884d153270a950e0ceb23870aa10e8c381
  | 8, 5 => 0x2a84f0742701870e7139d061d0875054aa10e55c912a70a956e54ea1
  | 8, 6 => 0xe48a8138b03b22a84a9570703830e0c3ab5c1d08338717952a1d087
  | 8, 7 => 0x42845210671bae70707872a8438f0e9d5870e0c9950e8df9c3aace0a
  | 8, 8 => 0x420ca9c421d3a106550ab2a34ab10e85b8338d8e240ec83a136dc195
  | 8, 9 => 0xec83952b00a912a552213878a9d0e857152a55b8338551952a1dc9d
  | 8, 10 => 0x61d083700c1952a74caa38694193a0d61b4c28ab90e860212a74895
  | 8, 11 => 0x381c5074284e07381c095700c1950e8439d46543b83a94aa2420c08d
  | 8, 12 => 0x2a5560706c439f3a712832a0c695381d0b8420ce9c3a7039542503ad
  | 8, 13 => 0x4aa0e15421ce152a1ca9c421c3a1481d08d2a743a33aa4e074884aa1
  | 8, 14 => 0x56741875864a95421ce952ad122f427019d2a781812a84a034270a9f
  | 8, 15 => 0x285419c38712b738555a138703820eaca870e1d1213884a876d00e1c
  | 8, 16 => 0x4a5439f2a745032a705262a84387561d61538550a53884c2f0ead0b4
  | 8, 17 => 0xe54aa02a543950e1cdb9421cf9c380cc071a081873ea60151a743b1
  | 8, 18 => 0x32701153a85d320e855b46c0ca9f2a743aa42855872a78e9538b4e9c
  | 8, 19 => 0x2a7141c52b8e2a381ca954e84e1544c109c38d13a140843830ed0d21
  | 8, 20 => 0x801ca9538c0c1c28bc3b23a0d3072a60a1c2a1da3234e973c0e1ce87
  | 8, 21 => 0x2a6109c2a54395780ce07066c39d3a5589c2a543872a703873054e03
  | 8, 22 => 0x34a8c9c2af0e1d0e555154055d95421ca9d4e810a02a5569c0e54a21
  | 8, 23 => 0x41ce95721ce0260e8da03a701294054e2242e91aa8084a876ce91a1
  | 8, 24 => 0x2a543c02a5531d2a0ce2138703b00ee8e2f0e54e9560a8a8342c10a8
  | 8, 25 => 0xb1e210e1c7870e54abc520c38738843874274ea1367109c480cab0
  | 9, 0 => 0x1c39c0e1ca872a54e153854e21428509c2a550a1
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 7 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_63 roots_63 8 s ws hint
  | 4 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 5 => checkCutEntry dom_87 roots_87 6 s ws hint
  | 6 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 7 => checkCutEntry dom_126 roots_126 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_87 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 15 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 177 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 177 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 870 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 870 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_544 : ∀ i, 544 ≤ i → i < 556 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 556 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 42 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 42 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938392351161844540047884288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101208__k11_aux

theorem PEqualNP.Outside.V_meta_101208__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351161844540047884288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938392351161844540047884288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101208__k11_aux.upper, PEqualNP.Outside.V_meta_101208__k11_aux.lower⟩
