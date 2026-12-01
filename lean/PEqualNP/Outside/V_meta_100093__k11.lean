import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_100093__k11_aux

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
def goal_108 : Nat := 0xfffffffff000f000f000f00000000000fffffffff000f000f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffffffcccc0000cccc000000000000ffffffffcccc0000cccc000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcccf000f0000000fcccf000f0000000fcccf000f0000000fcccf000f0000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffffffeeee0000cccc000000000000ffffffffeeee0000cccc000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffffff000f000f000f000f0000000fffffffff000f000f000f000f0000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xfaaaf000faaaf000f0000000f0000000faaaf000faaaf000f0000000f0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xfcccf000fcccf000f0000000f0000000fcccf000fcccf000f0000000f0000000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfeeef000feeef000f0000000f0000000feeef000feeef000f0000000f0000000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffffffaaaf000f000f000f0000000fffffffffaaaf000f000f000f0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffffcccf000fcccf000f0000000fffffffffcccf000fcccf000f0000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffffeeef000fcccf000f0000000fffffffffeeef000fcccf000f0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (32, 96), (36, 44), (36, 100), (40, 44), (40, 104), (64, 96), (68, 76), (68, 100), (72, 76), (72, 104)]
def r1sG : List Nat := [12, 12, 32, 36, 36, 40, 40, 64, 68, 68, 72, 72]
def r2sG : List Nat := [44, 76, 96, 44, 100, 44, 104, 96, 76, 100, 76, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74921615830112]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xea931af3
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11000000110000001100000011008080000080800000808000008084444000000000000444400000002000000020000000200000002001111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

def isoMv_114 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

namespace S_62
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (14, 30), (14, 46), (18, 50), (20, 28), (22, 30), (22, 54), (24, 28), (26, 30), (26, 58), (34, 50), (36, 44), (38, 46), (38, 54), (40, 44), (42, 46), (42, 58), (48, 50), (52, 54), (52, 60), (56, 58), (56, 60)]
def r1sG : List Nat := [12, 12, 14, 14, 18, 20, 22, 22, 24, 26, 26, 34, 36, 38, 38, 40, 42, 42, 48, 52, 52, 56, 56]
def r2sG : List Nat := [28, 44, 30, 46, 50, 28, 30, 54, 28, 30, 58, 50, 44, 46, 54, 44, 46, 58, 50, 54, 60, 58, 60]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [24250026175516, 41841943780396, 28648139795484]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbab571df
  | 5, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2a802a802a802a805050505050505050aaaaaaaa0000000155540001555400028002800280028004444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c3879870effff001f01fc000007836edc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbb7d9f3effff935f93fd68d9b7af6edc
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 6 := S_62.noCircuit

namespace S_115
def pairsG : List (Nat × Nat) := [(17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (48, 50), (48, 112), (49, 51), (49, 113), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (80, 81), (80, 82), (80, 112)]
def r1sG : List Nat := [17, 18, 18, 19, 19, 32, 33, 34, 34, 35, 35, 48, 48, 49, 49, 64, 65, 65, 66, 66, 67, 67, 80, 80, 80]
def r2sG : List Nat := [81, 50, 82, 51, 83, 96, 97, 50, 98, 51, 99, 50, 112, 51, 113, 96, 81, 97, 82, 98, 83, 99, 81, 82, 112]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [73817927004768, 53959021715506, 73878322962513, 88043362005586, 38565640757298, 72714118451552]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc390cc8
  | 5, 0 => 0xdb51fd8ed0c469f2ca06959dc3829f77796922926f441b574b59a25d
  | 6, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000000f000fe000e000e000e000e000e000e000ef000f000a000a000f000f000a000af0000000f0000000f0000000f0000f000f00000000000f000f00000000e0000000e0000000e0000000e0000c000c000c000c000c000c000c000cf000f000f000f0000000000000000
  | 0, 1 => 0x30003000300030003000300030003c0000000c0000000c0000000c00000000f0000000f0000000f0000000f0000000000000000f000f000f000fa000a000a000a000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x348c0534b805318a05934185418705346105534105
  | 6, 0, 0 => 0x341805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc00f8fd9f7c66fff3c0781f003ff0001807c780f3dff8000
  | 0, 1 => 0x1c3f86100000f0fe1f8000fffe336659
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a800abfdbf7ef7fff7d57a9f957ff5355aa7d785f3dffd575
  | 0, 1 => 0x143d0614a154f0aa1580005514736659
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 13 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 13 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 13 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 13 then wireAt i else 0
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
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x29fb77e
  | 5, 0 => 0xd568ac5a85190d11673f6bb03e6b0387
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_115 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_115 goal_115 := by
    have h0 : isConstB dom_115 goal_115 = false := by decide +kernel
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

end S_115

theorem low_115 : Lower dom_115 roots_115 goal_115 7 := S_115.noCircuit

theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x11110000111100001111000011110000, 12, 28)] (by decide +kernel) (by decide +kernel) low_108

def isoMv_93 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_93 : Lower dom_93 roots_93 goal_93 6 :=
  lower_iso isoMv_93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

def isoMv_94 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32)]
theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_iso isoMv_94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaa00000000aaaaaaaa, 80, 81)] (by decide +kernel) (by decide +kernel) low_94

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (17, 81), (20, 28), (21, 29), (21, 85), (24, 28), (25, 29), (25, 89), (32, 96), (33, 97), (36, 44), (36, 100), (37, 45), (37, 101), (40, 44), (40, 104), (41, 45), (41, 105), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (64, 96), (65, 81), (65, 97), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (80, 81), (80, 112), (84, 85), (84, 92), (84, 116), (88, 89), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 12, 12, 13, 13, 13, 17, 20, 21, 21, 24, 25, 25, 32, 33, 36, 36, 37, 37, 40, 40, 41, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 64, 65, 65, 68, 68, 69, 69, 69, 72, 72, 73, 73, 73, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [28, 44, 76, 29, 45, 77, 81, 28, 29, 85, 28, 29, 89, 96, 97, 44, 100, 45, 101, 44, 104, 45, 105, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 96, 81, 97, 76, 100, 77, 85, 101, 76, 104, 77, 89, 105, 81, 112, 85, 92, 116, 89, 92, 120]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [80509385059424, 14522447383580, 14522695573548, 92582538194272, 75923027943500, 76094158675025, 92415974263836]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x76139a483bdff38311bc19d1
  | 6, 0 => 0xcfc91526ab927ca78e6157f173bf584e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccf2223222322232223222322232223222c000c000c000c000c000c000c000c0033333333000000003333333300000000cccc0000cccc0000cccc0000cccc000222222222222222222222222222222220ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccf3333333333333330000000000000000
  | 0, 1 => 0x30303030303030303030303030303030cc00cc00cc00cc00cc00cc00cc00cc003030303030303030303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x743525436505432105
  | 6, 0, 0 => 0x43952067439a2604352054392806
  | 7, 0, 0 => 0x439a206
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
  | 0, 0 => 0x7fffffffc039cd99665b7f000000000000fc00001ffffe000ff0007fe007f00039cd99665b78ffffffffffff03ffffe00000000
  | 0, 1 => 0x701f01e0783bfe0f80781e070ff8fe0fe1f87c40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2a8aa366db7bddbb6edfff482942a8aa36fe4a52bffffe012ff4217fe007f24979cd99665b78b7d6bd5755c903fffff55d57264
  | 0, 1 => 0x170bf0be2f8fbfe8f947a9ea76fe8f40f41d07040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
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
  | 5 => 7
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x72b7a61
  | 5, 0 => 0xfd0be83fc0cc53cdbef7e376a0933f5e9899bd613db1c8aa26d5aeb4
  | 6, 0 => 0xf64b362cf476c5d5d61221bdce189fc0c3e03a507330ab095c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x40101841024010140100841028410240101
  | 6, 0 => 0x200001000000000200001000020000100001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_93 roots_93 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (12, 76), (14, 30), (14, 46), (14, 78), (18, 50), (18, 82), (20, 28), (22, 30), (22, 54), (22, 86), (24, 28), (26, 30), (26, 58), (26, 90), (32, 96), (34, 50), (34, 98), (36, 44), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 104), (42, 46), (42, 58), (42, 106), (48, 50), (48, 112), (52, 54), (52, 60), (52, 116), (56, 58), (56, 60), (56, 120), (64, 96), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (72, 76), (72, 104), (74, 78), (74, 90), (74, 106), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 12, 12, 14, 14, 14, 18, 18, 20, 22, 22, 22, 24, 26, 26, 26, 32, 34, 34, 36, 36, 38, 38, 38, 40, 40, 42, 42, 42, 48, 48, 52, 52, 52, 56, 56, 56, 64, 66, 66, 68, 68, 70, 70, 70, 72, 72, 74, 74, 74, 80, 80, 84, 84, 84, 88, 88, 88]
def r2sG : List Nat := [28, 44, 76, 30, 46, 78, 50, 82, 28, 30, 54, 86, 28, 30, 58, 90, 96, 50, 98, 44, 100, 46, 54, 102, 44, 104, 46, 58, 106, 50, 112, 54, 60, 116, 58, 60, 120, 96, 82, 98, 76, 100, 78, 86, 102, 76, 104, 78, 90, 106, 82, 112, 86, 92, 116, 90, 92, 120]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [92582689518176, 81544488954976, 24250026175516, 96818399693852, 41841943780396, 57270508609586, 92454341730386, 77026317966412, 61633488628764]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 30
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8f3a11bc
  | 5, 0 => 0xfc39dd02f66e3081e10d1e8cce3fffb5b297080a9ef62d97834d35ec5b19bc1556e9de2c535042815303eff1505163d844a40a15383fc68027a00c0e23aa2b391056f0aa
  | 6, 0 => 0xdfe5c9bddc369b03cbfd79a1c4b90b47c33c3175bfe287beb05481f6abe7c392a96cd5bea419e3219a1faa0e8870eb767e76b263795f86c06a1ec57e6554d6105751c3445137c268412bec662eee3eef2cc3c19825e0acf8233de51b22c988851c310e31175643130efccf080e5f896b0e146a960794ed70
  | 7, 0 => 0xf1c05751ef1d8f74d37497c9c9dcc0d1bfe287be63fab46e4900c2cb45cf79b53b20f4e134e3af2331348069183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888888888888888888880000000155555555555555540000000000000002aaa80002aaa80002aaa80002aaa8000444400004444000044440000444400000000000000000000aaaaaaaaaaaaaaab55555554000000015555555400000002a2200002a2200002a2200002a22000050005000500050005000500050005000
  | 0, 1 => 0x22222222222222222222222222222223555555555554000155555555555400000888088808880888088808880888088d4445444544454445444544454445444a888a000a888a000a888a000a888a001111111111111111111111111111111102aa82aa82aa82aa82aa82aa82aa82aa80000000555555550000000055555555
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a01540154015401540154015401540156aaaaaaaaaaaaaaaaaaa80002aaa800055555500555555005555550055555500aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142aaaaaaaaaaaaaaaaaaaaaaa8000000000005555000055550000555500005555
  | 0, 3 => 0xaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a155555555111111115555555511111112aaaaaaaaaaaaaaaa82828282828282855445544554455445544554455445544aaaaaaaaaaaaaaaa888888888888888955554001555540015555400155554002aaaaaaaaaaaaaaaa80028002800280055555555505050505555555550505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x98081940229126500c405414031140f5009498194022bd2650004101900328148503840219402281a6500c45601402604065008ab019405525065008a0399403114045
  | 5, 0, 1 => 0x222280866
  | 6, 0, 0 => 0xb45028cc0188b39118022e40a3344459c886706045028cc0156722198059aae83300622cc0a600c5392a0c00140a41940011580328045912c6600aa5028cc0150a05198022cc043300622ce4f6
  | 6, 0, 1 => 0x111140a33000228086500a60540cc0008aa4994022f00a330002281465008b303ccc0196725218022b00a33005355e06600040540ca01166fb998001140f32804506d466
  | 7, 0, 0 => 0x22cc0a33005392a066008b393ccc01166ab998001140a328aa59c946700c459c94c2f9672519fc22ce4a33c4459c9467008b3910cc22f272519c459f64a3380459c9466
  | 8, 0, 0 => 0x459c9466
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 34
  | 6 => 39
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
  | 0, 0 => 0xe730073980003ffffe000000000ff0007f8003ff000000000000eec0000007ffffffffc00001fffff000000000000003bb000000000000003f
  | 0, 1 => 0xff18cff8c64441ffc001fffffffc0ff18cff8c644400039cc01ce6eeff00000000003bbfc039cc01ce6eef8fffffffffffff03ffffe00000ffff
  | 0, 2 => 0xe3f83f1fc1fc3007c1fe3e0ff0fc0fffffff8003ff03ffe01fff00ffffe0f80707c03c0fc701f0380f80f3fffffffffffc000003ffe01fff003f
  | 0, 3 => 0xff07c7f83e3fffc039cdfffffeef8fffff8e03e03cff83fcdc1fe6fefffffff80739bbbe3fc001fe000fffffffff80000000fc701f1fffff0f3f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x25e7312f39b33c3fffff2529588a4ff4217fa10bff24950844a842eec80000036b5a9dd6e4a52bfffff44526d42136a10bff2520a5090528333f
  | 0, 1 => 0xda18ced0c64441fff5affffffffdb92108c908440001b7bdcdbdeeffff6d6b536b5abfffc979cc4bce6eef8b7d6bdbeb5f3301b5ad400000bbad
  | 0, 2 => 0xa3d03d1e81f03005c1ae2e0d70cc0fffffffeb5fffb7ffed5fff6affffe8f94747ca3ccfd70bf0b85f83f3ffffffffffff33d802f7a017bd0036
  | 0, 3 => 0xff6fd7fb7ebfffedfdeffffffeefafffffef5ff6feffb7fdddbfeefffffffffdbfbdfbbf3fdad5fed6afffffffffed5ef6eeff7affbfffff7f7f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 32 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 32 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 32 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 32 then wireAt i else 0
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
  | 4 => 4
  | 5 => 29
  | 6 => 47
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5ff03f9e5b19bc1555b9a4fd2f7b6978
  | 5, 0 => 0xe85583a2dc369b03c70638c8c4b90b47bfe287bebe1172cab673bd53ac7a44d9ac16f8d9a3be7d9e9a1faa0e9166379e8798a3fb833ddce17e8869457e76b263686cab096123566758b3d4b343268cc03beaeb7b2317170722c98885210791ba1fdc5c561cd10a301c310e310c5812f506bf2efb
  | 6, 0 => 0xf97f9fc2f8bc6304f696dadaf1c05751ef1d8f74eb8032d2e6641d04d9bdb7cfd760a4bcd37497c9c9dcc0d1b8444e32affe837badb1ba19aaa68ab39e39823790e8d0e17a2ebd1f78a8109f74da41bc721a0e6b71ceef966fbb5fb46972629060b214fe5ab254d2556cd20e51dd7faf4e0eddc44900c2cb47d0e34d449e8a5c427ffe9d416488743cefca9239d71e10313480692c81549620b6c2f51c041e2e195438b61640bcab14e06d240bb279f00b71a2b90a46a0310114de3f
  | 7, 0 => 0xc4b9451abe7047f6afb03a38a6db651591edaff88ed50376743552236b3ea21160b05f56407e18382ebb9d352cdfff6127880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100401004010040101
  | 5, 0 => 0x4010140102401010000000000000004010140101841034010140101401020000084104041014010204101841034010140102401014010284103000004010240100000004010040101
  | 6, 0 => 0x1841040000200002000004010084104401020000084103000020000000000000040000400000000020000084103401010000200001000040000200000481040000240102000014010200003
  | 6, 1 => 0x401020000100000000000000140101000024010200000000020000000000000000000100000
  | 7, 0 => 0x400002000030000000003000010000000004000020000100002000000000000002
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 3 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 30 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 30 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 28), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 30), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 28), (21, 29), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 28), (25, 29), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (32, 96), (33, 97), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 100), (37, 45), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 104), (41, 45), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 50), (48, 112), (49, 51), (49, 113), (52, 54), (52, 60), (52, 116), (53, 55), (53, 61), (53, 117), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 81), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (80, 81), (80, 82), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116), (88, 89), (88, 90), (88, 92), (88, 120)]
def r1sG : List Nat := [12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25, 25, 26, 26, 26, 27, 27, 27, 32, 33, 34, 34, 35, 35, 36, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 49, 49, 52, 52, 52, 53, 53, 53, 56, 56, 56, 57, 57, 57, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 80, 80, 80, 84, 84, 84, 84, 88, 88, 88, 88]
def r2sG : List Nat := [28, 44, 76, 29, 45, 77, 30, 46, 78, 31, 47, 79, 81, 50, 82, 51, 83, 28, 29, 85, 30, 54, 86, 31, 55, 87, 28, 29, 89, 30, 58, 90, 31, 59, 91, 96, 97, 50, 98, 51, 99, 44, 100, 45, 101, 46, 54, 102, 47, 55, 103, 44, 104, 45, 105, 46, 58, 106, 47, 59, 107, 50, 112, 51, 113, 54, 60, 116, 55, 61, 117, 58, 60, 120, 59, 61, 121, 96, 81, 97, 82, 98, 83, 99, 76, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 76, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 81, 82, 112, 85, 86, 92, 116, 89, 90, 92, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffffff
def pool6G : List Nat := [47343880772652, 92458653474898, 92420302524700, 78130407301196, 78293616451665, 82648312327264, 14539188744732, 62789541848114, 78164366466129, 92587001197152, 42979992280114, 42946574180396, 92582571748704, 78130141338700, 58338929941548, 29752502078492, 76025472888416, 78130644593740, 25354388524060, 58374096707634, 13418135106076, 25354388463644, 77189541482848, 78233086078048, 92522574729568, 57235391851804, 92424597818396, 25388446208284]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 70
  | 6 => 415
  | 7 => 514
  | 8 => 226
  | 9 => 26
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb22cbfae9e6e306a723ecaca5eca513a4cc09971
  | 5, 0 => 0xf5dcedd5f3e48a0bf2e1f139f23cbd04f0870ac9e60ccc38dcc8266cdbc7384dd92e80a1d30df51cd070275aced9ba9aca03d330c9d59434c3974295be7841f4bcfedc3eb8832ed6aea18b49aa70d15ba6708c56a463e034a2ceee5e9db945909ae2fc059a3a0a6194e70e95909ae7a48ffae5238f628eb08eea830c8a8804c58637cfd684d1b80c840abd9080d37ff77c525e147bf099e977bcaf5a665490e860b25ab05ca459675b0a44fc5662f48553a150b850fb22f94fd5f80d49983377498ba6d146efce0f468094cb414900203ad995ea38d98f90320bb20f31a112f52297ac2920ad85ff1ea2e8b2169b4e42164e53b51091b6830dacaa100d13fece
  | 5, 1 => 0xff29d2defcd3273ffb122526f9be532ff84457bbf76afad8
  | 6, 0 => 0x21c0fc1821bd482a21a904d42173df762129e1cb20cec55b20318ea11ff3fc931feee6931faa074f1f60973f1f24744f1d9f76db1d66e1891cf2ead41bb7cbe11a13894a19119d9c1755185416f556af160f5e921601b55a14e76f9014bf699f14b72d0d1359193e1356f8c91331824512e940a01268418111b7fe76115f762311209f0c10d11f6210a73caa1087750b104476a8103d6cfd0f22f9df0f108b810df74d720c3666700b7f9f4d0b535ae60b1016fe0969854508f640b5089c8d5808043a5907cf8dbb079f3376073a761f0712ec9306777c8e063305c805f5a9d904e88f8704c5b87703f06b6403c4a87e0227cd3001e4acf601347b1100732058
  | 6, 1 => 0x4a34eed649bdc5b048eaa5c148d7035248c74c5f488c2e26469adc8d46811ca84592eed745037f9644a5334143e43c61438a5fea42d106b342c8b615409e5ed5405a58cb4057c75b403be8413fddf9243f1aa18a3de5c7c23d4b2c6b3bd130f73b65c69339e5ec17397f0e5838cdfe833701c37135f7027435c9964035a6aaa633def67f3398c387328ea6da3209a56131f8662331ab9657308c1e203006ba492f9aad232f1947a02dd44dd62b942dc32b5ff1202b0d042a2a7951c52a5a89aa2a1445be2a04aedd29a85799293e07c02923eb9a28cee919289947d327f8f06f26b58e50268763d12481738c23dc3e6922b308e622756c7521fa6d5021db183e
  | 6, 2 => 0x7679ea0c753b8dc3746b778e74288d34734b809371d5d96671a834d6712c13017074a6cc6ffd56ad6fe6c42b6f6525f66c629afc6c102c7e6ba732506b8477406b444c1d6a6f719c6a1b9cef69fd2df369f87fda6883d4a967e9e1d066a253e0669e3a336644078b65f9912065e18828650019476403487c63d84bb9624b7c95617a0a0c60872b6b5fc66bd95f3f645e5ef4b2715ee118095d0c3bc95cbc5a395cb1910c59f59d4658a27ec156cfdc51548241ea5392cf4553155c7c529e87b65292adc451d2ef8f51abcf6151a063ae512147a34f5995804f3c531d4f1f152f4ec476ef4ebac1624e3b2d2f4d69671a4cf5de594b8891084ac67b7c4a82b703
  | 6, 3 => 0x976951a9974ab82f9740900a972e29f496a29ee4960f3e94958ff70d958aa8ad9579696f949a80429496a272946610a793c3b20293a581d7931ca6fe927fceb7920fb3a6913577bb8f7de7158f44dab18f19da108e9818228ddb5f6b8dbd9a3d8d463d338cdb9e198c66078c8bd75a4b8b260ff58a9938098a7131168a629e2c8a57f64789cf153e89856bf3885a0f3f87cc7e1d85dae13085bdba858575717b852a082084f55b8284aae51784079c6083166f7d80defc03803575e88031c1fa7ec4c5c57e0eb1307d63bf417d2d6ce17c8bce997c87615d7c48713d7c1a19847bd359cc79e7024d79dd73d67991a13e79045bb0786482cb77062a9476d954b6
  | 6, 4 => 0xbc64cbbcbc646d06bc3ed63bbc23820dbba37103b945f73fb880dcdfb5cd517fb553f2dbb5445621b3b396e7b3b06491b3605769b24f9a4db0ae800fb0814247b076e1a5affd3f64af099454aeeb3494ae54bfa9ae01b887ae013fc7ade1669fad5383fead43641facbc69b1acb59725ac6ba90dac409e32ac35ae1dab6de988aa764a26aa1bdfd9a9fae41ba9799238a913f223a85ece2ea70b6336a6dd6bc6a649b961a4bfad1fa40afa06a3ffe8b1a2f553d0a2ceee5ea1678c3ba12d60e5a11f5eada11eedaea0c84880a0c810d7a043a5329ee6c9df9ee315f19ecc412b9e8370829c885f949b9d4fa39a34ab40993391fb98708b45986ea7f2980cff9e
  | 6, 5 => 0xe7a8c82ee6373b90e5a9a270e5977d67e5464913e5135487e4dea7e9e4543c45e2c4cecee1c1f167e1b7b47ce1808c5cdfbd6606df4548b4dee9eca8deb852bbdd9348c9da4c8030d9ca1c5cd74aeb68d73817b8d72bb8fdd6a051ced6913274d5db67c5d59614f9d3f2b650d367c777d2f73a7ed225a75ad04820a2d02ef9e8d017c03bcfa08cd1cf881f25cf11eef4cee969bcce3bbc6fcda72531cc04d7f5cb6dbda8ca534a8aca3c9407ca15dc51c9322194c85e9148c83d9d4fc7c4b61ac6f84e79c6ced36cc683ab91c4605933c44946c2c3702d7cc3348b04c3128f58c3066085c2c08067c1635673c0105805bf175185bf024cadbdc39e75bd18aaae
  | 6, 6 => 0xffd803fcfed01646fecc6258fe359527fdf70588fdc4ed6ffd06281ffcf80ba2fcb49547fbefab3efb4e1beef9d18b8ff84457bbf7003c8bf5d3b416f5572d41f5544fa1f392d208f0fd3b4ef0cd173cf05a2a49efc0e986ef395f80ee51e0c8edc78585ed0c91f2ebe485a9eb46ccd0eb358d92e9fd6592e7e309f9
  | 7, 0 => 0x175e0d3115f453af14eaad6d14da2bea1326904111a46c271137a4fe10fd3fa710c44df2107ee145101c7be30f728f910f204cb10e9ae28d0e86e98a0bf89b9b0bb16cc90b65848b0b37ca880af939970ad49a560ac3c2f00a880c920a35e04f0a25bfb80a0e188609ecdd2d098f4acd097a662108b4e1c608a54ed6087b508f084e67f80718218606d8467d06a874ac069f6894068a3ee50662cd5a0608f21605f64e7405e4908505b0d54a05a413b305566afd05356f3f039d893d033c68e9030c386902b88940025e5c68024aad0a0217f6ea01e7c6d701e77f2b01d9bbc601bea0ad01b41d42019f49720184448500ed565700dc2c9a00c21074002a9b62
  | 7, 1 => 0x328181fc3193c220316603be3075099d2fd70cb52f2d41742f1222ac2ea2529b2e555e5c2bffecee2b5e959f2b3f4dca2adb17f52abb391d2a5860ab2a23f4e029e3487529c92c4f295c31792939cd2128e73446283efa692839bed8272ca486263d1374262406b3253b92dc25202c27251ff9a024a7126b2494033323daaaca230911bc22e550bd2226868e21be36b52174583620fb7101202f09601f17d5b11f0ffb8b1e40eba91dfb0b8b1cea1cf31ce133641c9de1971c26b5681bdd7a351b1c2f171ab9499b1a66daef19cc0b2119a6b2d41967a65a18e7007318cc19de189bc921189998821885cd5418602f2918001cf317f36915179f56e01779615f
  | 7, 2 => 0x4eee9d914ecd5d2c4e663a524daf738d4d9b1f0e4d7360134c37c6724bec6c984b2c0cb24afb74aa4ad8a16b4a03d2234991c11b498c6bec48471d164784e905472c79c246f04e6044e4184544c5664a44a572a64375b1e9436df6ca435fe46b434e2aa4434637cf428bfec14234e40241ee1c4e41359f464119c4e04080d4374078f83c4019330d3f8ec7693f53da343ee05d573e62b5d93e4078ba3e1bb1053dff59f23de22c653d1c3c493cf23fa03cbb17803be0edd63bd130f73bcca42c3af7f12a3aebbc62395095303901ac9c38b4c606380b06f536e71fec3683f20d35afe23d3504a78034dc0e5934607c32345e14163382ae1f3315346132bdc416
  | 7, 3 => 0x6963b28869379fe56931d89668c92214674f68716747949566e9484066bb3af5668de60a668d3bb565daa78a6567f17a63b720a76356c69d630a18df6308b0bc6247a8cf6211386261d0cb9261b207b261ab994b616d90ec616ce1a360f6c544604d1754603b449c5f368a445d9bc9335d6b78765d27264b5ccfcc485cb8db565c9731065b8875b95b1b67dd5b128f205a9addfb59d805be59a9db3f593190ac581a808b5806d12d57ef206b57eebc4c57a3a34e5774567b572a36625648ceef560888f4556ef3b354c5c3a154b8d3b153fb3716530a146a530846765246ebbd523ac7af52169b00514ae52350c3284a506eadc5506ca4244f7074f24f265d94
  | 7, 4 => 0x8717da9e86992ff0865e7ab2859514ce853f3a0185388ea18509170684c1b164848f9194847892e4845e76be8443bf11840ce7d483b00cac83337b93830c0e62825f0c5581ebeb9e81c1eef5802b22d27de7de3b7d84755b7c4d1d2a7c1ccc6d7c1001cf7c0a59c07be9c3cd7be4db9f7b81203f7b11d3257af7b6ff7a88fc1c79d964707994591679684988795a8138792dc36b78a16cad785b2f36776d562d76f25705766a6605763607fb75f9d607751052f0737cd0397327865f722f97e571e2d98b71e04ffb708c04e0706445e56f34d5396ee9ef3d6eaa68496e93a4626dfd889e6dd8e5f56cf2899a6ccae0fc6badf6026ae9cd9e6a96310a69891e1f
  | 7, 5 => 0xac5bd2c7abc968abab05ec51aa9420a4a9ff0213a9e134e3a975b853a830697da73eb1aba6eefa16a6d99ac7a6c5ca76a628c847a60106a0a5f962d5a52c9915a4f850d4a4e281b7a401d783a1e95fcca1d567b1a1c7fe0ba1c2e9a3a09d3f959f7181e09f00e7a19edd591c9ec9a9be9e2668449e176ecb9e0341399d1af7489cac72839c35c9529b92527f9b7673659b29ae979aa4855f9a552cae99ab23cd991274c097df1762961a9478949c817a93a9a2d9931ca6fe93096aab93032081926ace6391318d988f1981a38ebd54238dd1499b8dc931fe8d32f1478ce27afb8c54985a8c0fcc978ae2192a8a091060883da61f882953f08815067f880cee86
  | 7, 6 => 0xd7e14dbed736ac0bd6fdd385d5be1c44d539b277d3907fd4d240b5b8d209414dd2058d5fd2008fcdd1d8f090d1b47530d13d4462d11a29b7cfce2b98cee971b4ced8bfb5cc669e25cbaf31f0cb214f4fcac966e9ca24ac6fc8ad201bc89be0ddc775d033c6e41e55c6e1bd74c537b917c5330afec4aab6ccc383e23fc3246cf4c23d428ec1dcdf04c1d8c557c1ba8f90c19b8a6cc19756eac17e92afc03aa46bc018a7d5bcb49530bc64072fbc495fd8b912eac0b8a5b21cb8761f45b84c7f8eb817d2f0b7cd5c85b5a1662ab594bcd3b530286ab4fb1c6eb4dc7c21b4cbe86fb3dd09e5b20a6775b0b93f4fafcb7e0daf0fa9fbada8762bad39eb6bace65a85
  | 7, 7 => 0xfef6fea6fe903516fe097982fd756171fd41b4edfc5978d2fa06cc4ff9bdfba6f81d84c6f7c863c9f6c15adff65963b8f61271eff5e22132f46e1d1ff44b04c2f3be4e90f3a93316f22083fbf0a00c90efa586caef45f97beefe3d26ed9b3b85ed8a13acec0d5c84ebef71a6eba55a48ea851b9be9d2a346e8766a49e7d6ba80e6609b19e61d1459e5ef5827e5d3c32de592816be468506de45521bce3ad0871e3995913e3362b34e2f17fc0e22c0bc2e21d07f8e0e5c152e02fe6a6df8e207bdf7434b4de5c6d4dde50faa1de152d90ddd12aa2dd3e5747dc366991dc198727dc0618d4dbd68d27dbd33bb2da2ddaa4d96c30cfd8d29febd8582afbd8467483
  | 7, 8 => 0xff3a73d5ff274f63
  | 8, 0 => 0x3878e26b379bce513758d8c13740a3f83580d3d6356d24783509f69935099d5034a6bbf33415ef493380ffa7331bd8e23271372f326090e2316461b03158e5f73148001930f8a7682eeb9d9e2ecb0af82d137bb42c54b4db2b3ffc342aaf2f8a2a23fcd82a134ad92603f20d25050bbd24582c8423d4433c2276c64522643afd20d44a1520ac8b1a1f7a0c981ebe6d631e7a9e281cf51ab41a69146e19056fde1783eafc168f19c114e4c638144d75e413e03d4013b0aa6913525e1412413e1112034bf410cf47f7100673930b0609310a7263da0a204af309597507085d45d507fc0dbd072f7f9a0703f3cf039fa6b5021425eb01701e9d0163536b00672439
  | 8, 1 => 0x7a4a86af7a12c5ce7824a8177761408c7718055973d65445739aba4d7202d4c57014b70e6d7021b16a33fa8e67bda4716633c4bb65c297b665a3f96a6252acaa61c4ca0961437d3a60de9ed75ed814615e46c38d5e10b92b5df314645d85382e5d220a4f5cf92bd15b4e31865b104e755a4f1bf45a3189ca598a107858afec95587c4011585e0a4a5759a0dd53580fea52f4ce405193eedc511cac564f492cd64ef8d9b44d5b0f1f4d2c78994bda97b44b7de2204a80849f48c49ed0488128734747e7a84729fcca451c491b446905d6431145a44210a9cf416b83fa4129e34b3fa2db913ed3e4373ea9d6383e70b6583c9cdd8f394fb8b43918c5e238b59803
  | 8, 2 => 0xc8056c20c5d0bc2ec4c3a943c289f395c1c7c6d9be9eac61bd0b56b6bb377dedbad4500eb8a6039ab861b16fb7f3667ab7d1bc2ab6d2841ab655f301b4e46663b3415c51b3294770b2de2e72b2aee19fb10a55a9af6f9498af3f43dbaea397adad512624ac857047aba72f48ab7da6a4aaab0016aa2928b5a8adeb37a676e48fa6132c8fa53e5d47a22ad9849fdffdca9e80c2f39cac6cd09c702a6a9c5450049a1ae87b99afb323999d40fd9856c76d971b78fa96793e0b9533afd0948b2054943c37c093ef512a8b1197d98a4cadd0869920c384554d61838f1b928379858d8292ec6082912c538248d502815e91d780761e007e439ce07caee35a7b699484
  | 8, 3 => 0xfcfd74c7fbd7cab9fa3b72c5fa0434e2f855826cf4e5aef1efd70c9eee573222e5439b84dffc3c88df7e4a35deea97d0de2863bfdd999779dd2676c2d8bf007fd7575791d74a8cf3d7244ef1d64c5e49d6324223d583d811d513864bd4a2d4acd3bfb703d395ba5ad134612bcf5840c0cd6a2309cd1d64afcd1adb1fcb9ed109cb018ed0ca6f605d
  | 9, 0 => 0xf7e6f7f4f4ea3e47dec9a6b6ddcd7784cd3d5fe9c56e85b2c2f82f95b398956eaa83b7fa90a7af9c904481bd8e70a8f4867a87587be7163e4328eb0136c21e2330be63352efa42272a92cbe419d93785120d0f3e0ebf39420c51f0e90a79ceff08a64f7f06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfeeefeeefeeefeee0000000000000000cccc0000feee0000cccc0000feee000000000000ffffffff00000000ffffffffffff0000feee0000fccc0000fccc0000ffffffff00000000ffffffff00000000feee0000feee0000fccc0000fccc0000f000f000f000f000f000f000f000f000ffffffffffffffff0000000000000000
  | 0, 1 => 0xfffffffffeeefeeeccccccccccccccccfffffffffffffffffcccfcccfcccfcccccccccccccccccccccccccccccccccccfffffffffeeefeee0000000000000000ccccccccfeeefeeeccccccccfeeefeeefeee0000feee0000feee0000feee0000ffff0000ffff0000ffff0000ffff0000ffffffff00000000fcccfccc00000000
  | 0, 2 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafeeefeeefeeefeeecccccccccccccccc0000ffff0000ffff0000ffff0000ffffeeeeffffeeeeffffcccccccccccccccc00000000111111113333333333333333ffffffffffffffffcccccccccccccccceeeeeeeeeeeeeeee0000000000000000
  | 0, 3 => 0xfffffffffffffffffaaa0000faaa0000faaa0000faaa0000cccc0000cccc0000cccc0000cccc0000ffff0000feee0000ffff0000feee0000fcccf000fcccf000fcccf000fcccf000ffff0000ffff0000f0000000f0000000fcccfccc00000000fcccfccc00000000ffffffffeeeeaaaacccc0000cccc0000
  | 0, 4 => 0xfffffffffcccfcccfcccfcccfcccfcccfffffffff000f000f000f000f000f00001110111011101113333333333333333ffffffffeeeeeeeecccccccccccccccc0fff0fff0fff0fff0fff0fff0fff0fffffffffffffffffffffff0000ffff0000fcccfcccfcccfcccfcccfcccfcccfcccfffff000fffff000f000f000f000f000
  | 0, 5 => 0xfffffffffaaafaaafaaafaaafaaafaaafcccf000fcccf000fcccf00000000000ffffffffeeeeeeeefcccfccceccceccc00000000000000003333333333333333eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffffffffeeefeeefcccfcccfcccfcccfffffffffaaa0000fffffffffaaa0000ffffffffffffffffffffffff00000000
  | 0, 6 => 0xffff0000ffff0000fccc0000fccc0000ffffffffffff0000ffffffffffff0000fffff000f000f000fffff000f000f000feeefeeefeeefeeefeeefeeefeeefeee000000000000000000000000ffffffffaaaa0000aaaa0000ffff0000ffff0000faaafaaafaaa0000faaafaaafaaa0000ffffffff0000000000000000ffffffff
  | 0, 7 => 0xffff0000faaa0000ffff0000faaa0000ffffffffaaaaaaaa0000000000000000fcccf000fcccf000fcccf000f000f000faaafaaafaaafaaafaaafaaafaaafaaa03330333033303330333033303330333fffffffff000f000fffffffff000f000feeefaaafeeefaaacccc0000cccc0000ffff0000eeee0000cccc0000cccc0000
  | 0, 8 => 0xcccccccccccccccccccccccc00000000ffffffffeeeeeeee0000000000000000feee0000feee0000cccc0000cccc00000111ffff0111ffff0111ffff0111fffffeeefaaafeeefaaa0000000000000000000000000fff0fff0fff0fff0fff0ffffffffffffaaafaaaf000f000f000f000ffff0000ffff00000000ffff0000ffff
  | 0, 9 => 0xffffffff000000000000000000000000ffffffff0000ffff0000ffff0000ffffffff0000f0000000ffff0000f000000011111111111111111111111111111111ffff0000aaaa0000ffff0000aaaa0000fccc0000fccc0000fccc0000fccc0000ffffffffaaaaaaaaffffffffaaaaaaaaccccc000ccccc000ccccc000ccccc000
  | 0, 10 => 0xfffffffffaaafaaafffffffffaaafaaafcccfcccfcccfcccfcccfcccf000f000aaaaffffaaaaffffaaaaffffaaaaffffcccccccccccccc00cccccccccccccc00ffff0000ffff0000ffff0000f0000000ffffffff00000000ffccffcc00000000aaaaaaaaaaaaaaaaffffffffffffffff33333333333333333333333333333333
  | 0, 11 => 0x11111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaafffffffffffffcccfcccccccccccccccccccccccccffccccccffccccccffccccccfffffff000fffff000fffff00000000000ffff0000ffff00000000000000000000feeef000feeef000feeef000feeef000ffff0000ffff0000ffff0000ff000000
  | 0, 12 => 0xffffffffffff0000ffff0000ffff0000ccccc888ccccc888ccccc888ccccc888feeefeeefeeefeeef000f000f000f00033333333333333333333000033330000ffffffffaaaaaaaacccccccc88888888cccccccccccccccccccccccc8888888805550555055505550555055505550555aaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 0, 13 => 0xcccccccccccccccccccccccccc00cc0033330000333300003333000033330000cccccccccccc0000cccccccccccc0000faaafaaafaaafaaa0000000000000000fffffffffeeefeeefffffffffeeefeeeffffffffaaaaaaaaff00ff00aa00aa0000000000055505550000000005550555fcccfcccfccc0000fcccfcccfccc0000
  | 0, 14 => 0xffff0000ffff0000ff000000ff000000fffffffff000f00000000000000000000333000003330000033300000333000005550555055505550000000000000000ffffffffffff0000ffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ff00ff00cccccc00cccccc00cccccc00cccccc00
  | 0, 15 => 0xfcccfcccfcccfcccfccc0000fccc0000ffffffffaaaaaaaaf000f000a000a000000000000000ffff000000000000ffff00000000555555550000000055555555aaaaaaaaaaaaaaaaffffffffaaaaaaaacccccccccccccccccccc0000cccc0000eeeeeeeeeeeeeeeeeeeeeeee00000000ccccffffccccffffccccffffccccffff
  | 1, 0 => 0x555555550000000000000000ffffffff00000000f000f00000000000ffffffff00000000fffff0f000000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaccccffffccccffffccccccccccccccccaaaaffffaaaaffffaaaaaaaaaaaaaaaa03330fff03330fff03330fff03330fffffff000000000000ffff000000000000
  | 1, 1 => 0xfffffffffcccfcccfffffffffcccfcccffffffffcccccccccccccccccccccccc00ff00ff00ff00ff00ff00ff00ff00ffaaaaffffaaaaaaaaaaaaffffaaaaaaaafeeefaaafeeefaaafeeefaaafeeefaaafffff0f0aaaaa0a0fffff0f0aaaaa0a00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffeeee0000ffffffffeeee0000
  | 1, 2 => 0xffffffffeeeeeeeeffffffffeeeeeeeeccccccccccccccccccccc0c0ccccc0c000000000faaafaaa00000000faaafaaafffffffffffffffff000f000f000f000ccccc0c0ccccc0c0ccccc0c0ccccc0c0feeefeeefeeefeeeaaaaaaaaaaaaaaaaeeee0000eeee0000eeee0000eeee000000000000555500000000000055550000
  | 1, 3 => 0xfcccfcccfcccfccc0000000000000000ffffaaaafaaaaaaaffffaaaafaaaaaaaffff0000ffff0000ffcc0000ffcc000001110111011101110111011101110111ffffffffaaaaaaaaffff0000aaaa0000fffffffffffff0000000000000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 1, 4 => 0xfffff00000000000fffff00000000000fffffffffaaafaaaaaaaaaaaaaaaaaaa05550000055500000555000005550000aaaaaaaaaaaaaaaaafffafffafffafffccccccccccccc000ccccccccccccc000ffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccffff
  | 1, 5 => 0xcccccccccccccccccccccccccccc0000fffff000faaaf000fffff000faaaf000fffffaaaaaaaaaaafffffaaaaaaaaaaa00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafcccccfffcccccfffcccccfffcccccfffaaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000
  | 1, 6 => 0xaaaaafffaaaaafffaaaaafffaaaaafffccccccccccccccccccccccccc000c000fffffcccfffffcccfffffcccfffffcccfffffffffffff000ffff0000ffff0000aaaaaaaaaaaaaaaaffffaaaaffffaaaaffffffffffff0000fffff000ffff0000aaaaffffaaaaffff0000000000000000fffffffffaaafaaa0000000000000000
  | 1, 7 => 0xccccccccccccccccccccccccffffffff33333333333300003333333333330000fffffafaaaaaaaaafffffafaaaaaaaaafeeefeeeaaaaaaaafeeefeeeaaaaaaaaffffffff00000000fffff00000000000ccccffffccccccccccccffffccccccccfffff000aaaaa000fffff000aaaaa000eeeeeeeeeeeeeeeee000e000e000e000
  | 1, 8 => 0xfcccfcccfcccfcccfcccfccc00000000eeeeeeeeeeeeeeeeee00ee00ee00ee00ffffffffaaaaaaaaffaaffaaaaaaaaaaffffffffffff00000000000000000000feeeaaaafeeeaaaafeeeaaaafeeeaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa33333000333330003333300033333000fffffffffaaafaaaffffffff00000000
  | 1, 9 => 0xfcccfcccfcccfcccfcccf000fcccf000ffffffffeeeeeeeeffffffff00000000ff00ff00f000f000f000f000f000f000ffffffffaaaaaaaafaaafaaaaaaaaaaa33333030333330303333303033333030cccccccccccc8888cccccccccccc8888fffffaaafaaafaaafffffaaafaaafaaaffffffff00000000ffff000000000000
  | 1, 10 => 0x111111110000000011111111ffffffffccccccccfcccfcccccccccccf333f000f333f000f333f000f333f000fffff000fffff0000000000000000000000000000000ffff0000ffff0000fffffcccfcccfcccf000fcccfcccfcccf000cccc0000cccc0000cccc000000000000ccccccccccccccccccccffffccccffff
  | 1, 11 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0030303030303030303030303030303030000ffff000000000000ffff00000000fffff000fffff000fffff000fffff000ccccccccccccccccccccc000ccccc000
  | 1, 12 => 0xffffffffccccccccffffffffccccccccfffffcfcfffffcfcfffffcfcfffffcfcffffccccffffccccffffccccffffcccc000000ff000000ff000000ff000000ff00000000ffffffff0000000000000000ffccffccffccffccffccffccffccffccfffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ffffffffff00ff00
  | 1, 13 => 0xfffffffffffffffffcfcfcfcfcfcfcfcffffff00ffffff00ffffff00ffffff00ffffffffffffffffff00ff00ff00ff00ffffff00ffffff000000000000000000ff00ff0fff00ff0fff00ff0fff00ff0fffff0000ffff0000ffff000000000000fffff0f0fffff0f0fffff0f0fffff0f000000000ffff000000000000ffff0000
  | 1, 14 => 0xfffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff00fffffffff0f0f0f0fffffffff0f0f0f00000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000ffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaa
  | 1, 15 => 0xff00ff00ff00ffffffffffffffffffffffffffaaaaaaaaf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3cccccfcfcccccfcfcccccfcfcccccfcfaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0f0000ffff0000ffff0000000000000000fffffffffffffffffffffffff000f000
  | 2, 0 => 0xfff0fff000000000fff0ffffffffffffffff000fffffffffffff0000000000000000000ffffffff00000000fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00aaaaafafaaaaafafaaaaafafaaaaafaffffffaaafffffaaafffffaaafffffaaafffffffffffffffffffff000fffff000
  | 2, 1 => 0xfff0fff0fff0ffff0f0f0f0f0fff0fff0f0f0f0f0fff0fffcfcfcfcfcfcfcfc0000000000000000ffff0000f0f00000ffff0000f0f00000ffffffffffffffffeeeeeeeeeeeeeeee0000000000000000ffff0000ffff0000fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000
  | 2, 2 => 0xffffffffffffffffffffffffff00ff00ffffffffffffffffffff00000000000000000fff00000fff00000fff00000fffffffffffffffffffffffffffccccccccfffffffffffffffffaaafaaafaaafaaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ffffeeffeeffeeffeeffeeffeeffeeffeefffffffffcfcfcfcfffffffffcfcfcfc
  | 2, 3 => 0xffffffffffccffccffffffffffccffcc00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5020020040482002074008180a00401810020040180802004
  | 5, 0, 0 => 0xc4421100594001f01878021d50000c38010680140009008540a0050000c361a0b0014000305064020050000c12010c00140017008342c0050000c02150a0014000304804260050000c12010900140009008440a1050000c1201078014000305038020050000c120106831400090082c0a005
  | 5, 0, 1 => 0xc62010e80140028048844c16500024020d0b0c140028048bc4c0d5018245c010b00180003048b4020050000c1201160414001f01828020d50002410011580140003048a802005000a406010e8014000a108040a005000a01227130594000300890280050000c120112801400030489046005
  | 5, 0, 2 => 0xc14011d801400361d06c2c0050000c1401088014001e008740a005000a04c0d0b0514000304804720050000c1201120014000304804700050000c12010881d4000304884020c50000c6e011580145228048041a006000d86a210b001400091a02002005000244c0d0b0cd40003190043a005
  | 5, 0, 3 => 0x182436010010d8001f018c8021d50007c060a1080540028048342c4250000c12111184140609208043a0060000c141b0080140003008342c4050000c7e010e801400030e08402005018243601000f9800030084c280050000c123d0b0014000a008340a0050000c68370080140003110f0400d5
  | 5, 0, 4 => 0xc1201089194000304838020750000c12012280140028048f04c0d5000a0122606859400031080488005
  | 6, 0, 0 => 0xc78012805000c002880c1201280018002804884021627b0000601068589c006000d89a010685800c000f80c12010693180049018043a14003000060925884020060002442011581400c002480c124a0080180003048ac2223003000123c008740a0060012406090092000c00018241a2300041800030091c2c14003000062b0688c28006
  | 6, 0, 1 => 0xa406090083400c000188842010b1698000304964020d003000060900834004660000cb0010685800c00108042c140280180057018041a1400300006092b0042c00600024020d2a81400c000182402540b001800031b8041a16003000060115844280060012406090d80400c0001888021a0685980003298041a160030001252008342c006
  | 6, 0, 2 => 0xc12010698c00c002480c12013100180036019280216003000060106984280060000c12340c80400c0001824020d30001800031a0840214003000060900834005f6000d806012405800c0001824020d2f0018000304804ba160030000609009702c0060196c12010685800e00018d014210080180009008342c3327b0006c030e85846006
  | 6, 0, 3 => 0x12406092808c00c00018240250001b18001f018f0020d0a3000d603048041a0060007c92030488402c0001824d40106801800030492c1a23003000060900834d20060000c12680085800c000199c42010b00180003048f00266003000122b0688c0a006000d8061b0085800c0001824021d000f98000304994020d003000060900858c8006
  | 6, 0, 4 => 0xce2720985000c00048045611028018000304884024c003000500106858284f60012406012805000c280182494010b001c0003049c40224003000120106814001060002478012801400c00008ac1a1402801800490182402700030000609009bc2c0060000c12163708c00c0001824780136801800031a8244216003000500906858464f6
  | 6, 0, 5 => 0xc12010e9f000c00048d04201028018001f3d80c120106b0003e03048042c3b60007c0609009e82cc000182402790680180003048f002780030000677008742c006000a0120106858ecc280182436010b001c0057048041a05003000060900858ea0060000c120106800e8c00018881a16119698000d0b08c28050030009273048041a006
  | 6, 0, 6 => 0x7c123c008340ac00018240250000f980003008350414003000060900859020060007c6c80008342cc0001824fe010b00180003048f04c0d0030000609130342c0060007c92030483446c000199c1a16118018000304804fc0d003000060910804000760000ce2720685880c00018043a163e80180003048342c420030001201069840a006
  | 6, 0, 7 => 0xc1201068010ec000000c1201088414001f0182402480b30000609108802c0060002402163701400c001d0250c0d0b0018001f01804f0160a30010a09008342c0060007c06090e85846c000182442014200180051018244201003000060906930460060007c06091a0041ac000182402830b0018001f2480c020d0a30000609190041a006
  | 6, 0, 8 => 0xc128e0b08c00c000f80c121b00859800490182402780030000609390911a00600088020d0b014b4c00018041a8c0a0018000304a2c36010030003e03191c4e41d60000c12010893000c0001a28120106801800510f80c12010eb000060938845121060007c06010e85828c000f80c124a008598008801824020d00300074030486c2c006
  | 6, 0, 9 => 0x7c9209008340ac0004878020d0280180009008340a95003000060906a10460060000c129406858ecc002880c120d118018000900a4c2c05003000060910805240061d00c12014883400e00018051c160a0018001f018041a550a3000060900940f80060000c123c0091c00c0001824020d480018008f04864021600300006010d0742c006
  | 6, 0, 10 => 0x7c0609009c02cc0001824020d0b26980028048050c0d0b30000609008353200600024020d2601400c000f80c12162808d80003048041a98003000060106a10280060007d2e03048041ac002880c020d0a00180049018840214003000060900a582c006000d806014883400c00018244e010b001800091082002160030006c80108042c006
  | 6, 0, 11 => 0x1400c12014883400e000182402110b27d80000018240215002800069e048041a0060000d3a010685800c00049c4e4110284180003048041a9c003000a21f01824025060007c060900834f8c00018253601068018001f018042c500a300006093d058460060000c120a1080400c001b00c78010e8018001f048043a1602b0000609008ac76006
  | 6, 0, 12 => 0xd94e010685800c0014024e2260685980003048f0026e003000060910804003e6000a0123c008349ec001b2001a161180180003048041aa60030000609008354a0060000c42012a85000c0001824020d5200180003049c4e412003000060900a8c2c0060000c12010685944c0001a841201068018000304805401600300006010b0ec28006
  | 6, 0, 13 => 0x7c0609009b42cc004b80c12210080180000018284201002800063400834280060000c4420008342cc00018d014010680180003110f0020d2d3000060900aa82c006000f0020d0a01400c0028824020d028018004904884020500300006780b08c280060000c120106aa400c000182402165400180049018344614003000060106850006c6
  | 6, 0, 14 => 0xc120106a0800c00018245e010680180003048055e1600300006091f8041a0060000d5c090083400c000f82402162801580003048042a0d003000ae03048043a0060000c12713906000c000b9c4e40d0b0018000356824020d00300006091a004220060000c1201158b000c00018041a165616980003048041aab003000061d0b08c28006
  | 6, 0, 15 => 0xc120d118007cc000182436940b001800035a0041a160030000609138982c0060000c36010b05000c0001834aa230a00180003048043a6100300012010b0ec0a00600024027a0b01400c0001acc12010680180003338f0020d00300006b2008342c0060000c020d0a00162c000182442013e00180003338041a1600300006090083400b06
  | 6, 1, 0 => 0xd72090083400c00400041a163e8018003a14025280d0b3000060900ae01a0060007c06091e0043ac00248241a230280180009008340a00363000060106850003e6001240609009b800c0001824020d5b80180003048056c1600300006091a004760060007c060900a441ac0001ad494010b0018001f0182402780b300006211b8042c006
  | 6, 1, 1 => 0x7c060900834aac00009e02c14028018001f01824640106b00c129400a441a007000243a161181400c0001825782100801800091a0041a050030009203110041a5a600124020d0a01400c005d824020d0b00180097018241a2300300006015d058280060000c14210083400c000000c1201120014001f01824420115b00006090083518006
  | 6, 1, 2 => 0x43a160a01400c000182402bf0b00180009250042c050030012e0304804220060000c12010b2f800c002887c0609108058006b01824420100300006090688cf80060000c2c501185000c00018247801470018001f0188402160a300006bd048041a0060002402480b01400c0001824020d0001d80003389c848140030012e030083428006
  | 6, 1, 3 => 0x7c06090091c2cc00018244201488018000304804480d003000020d2a8500a0060007c06091583446c00018248201068018000304804a061003000060a1e0041a0060002436010b01400c00018041a143e00180003048d09401003000060961884020060007c06c2048041ac0001824021660801800570182402500030018003048041a006
  | 6, 1, 4 => 0x7c060d0b08c28c0001b241201068018001f01824022b08b0000609178981a006000d990010685800c00018258e010b0018001f0182478012830005009130041a1660007c06011583428c36248a0120106801c001f2480c12010eb000060900b181a0060000c120e008ac00c00018258a010680180003048f0400d0030000622008342cc46
  | 6, 1, 5 => 0x7c06091a08402c002887c06010685180003049c402110830000609660041a0060000c12010b32c00c001b0d4020d0b0018000304884025500300012162808c0a0060007c1221008580ac000f95c060900835800490182402ca00300006091e004f4006001ec06090083400c000182442260b001800510f80c120d11b00006093685846006
  | 6, 1, 6 => 0x61e0087400a28018243c0106801c00ce01824020d0030001208008342c006000d9003c0083400c00018241c010b27d8000304a441a2300300006c204884020060000c12780b08c00c0001b341a160a0018001f1b00c021d0b30000216280500a0060000c1271390b020c000f80c120106985800361d0043a1600300006090083524006
  | 6, 1, 7 => 0xc12210080020c0001884022b0a0018001f048342c2302b00006090083400b160007c060900858dcc00018f0021d0a0018005101824021d0030003e4901824025060007c0609258041ac3a14024021d0b001c001f04804560d02b000060900a44220060000c12016805800c00049c4e40d0b0c18000304b3c0216003000063c009e028006
  | 6, 1, 8 => 0xc12d60085800c0001825aa010b0018000311005220d003000060141858280060000d84090688c00c0001888020d0b35180003008342cd30030000609690042c006001443e09008340ac0001824680e008018001f008342c1402b000060900b442c006001240609008ec00c002480c12013d00180003130342c1400300006090695446006
  | 6, 1, 9 => 0x2480c02780a00180049018243a23003000060900874006c60000c122100a7000c000f80d6609008358003601804f4160030003e0304878020d600000060a0083400a0004805220d0280180009009e02c05003000060900b602c0060000c12470b08c00c00000a012260685940003048041ad7003000060900ae82c006
  | 7, 0, 0 => 0x7c0609008342c1470000c120106859b6007000e81201068580a0070000012010e8580a006001240622389c81a5a7000000609009c02c0060007c1201068580a0070000c1272238591a0070000c120106858580070000c127100858dc0070000c120106859b400700124e272068500a0070025c06093883512007000a01271008342c4f700124060938804a0007000d806d9008342c007
  | 7, 0, 1 => 0x3800609008742c00700000060900834f8006001240609390751a0070025c067139034280070000c1226008342c0070000006010b140280060000c12df008342c0070007c0609008342c05700024e21d0b2240a007000a006094a0041a1670007c0609389c81a557003780609008342c007001c4e4780b0500a0070007c0609191c4e40d70000c12dd008342c0070000c12dc00858a0007
  | 7, 0, 2 => 0x1c4e41d0b0500a0070000c120106859c80070000c1271392fc2c00700024020d0b01400e37000d80672008742c0070000c127106a24f8007001240609710041a0070000ce21628224280070025c0609389c8220070000c4471008342c5a70000c127206a34001070000c1271390597c007001c4020d0b0500a0070000c12010d0342c0070000c12e1668342c0070000ce42b06a3428007
  | 7, 0, 3 => 0x1c4e40d2a8500a0070000c12ea008342c0070012406e9048041a007000003e0304804560d60000c122100858009f71400db209008342c0080000c120106859d00070039c060906858460070000d4e09008342c0070000ce27206850f80070000c122100858005a70000dcc09008342c0070000dca09108042c0070007c06c2049c4e40d70000c128006858460070000c1272158451a007
  | 7, 0, 4 => 0xc12010685800ec70000db20900858a00070007c9203049c4020d70015c06091e0041a0070000c124b390041a007000d806720e8591a0070000cce71008342c007000003e03048342c2360007c0622048041a16700024e401158340a0070007c0609388ac1a8970039c060106858280070007c0609108041a1670000c12eb390342c0070007c0609389c88e1670000c1271390901a007
  | 7, 0, 5 => 0xc12ef008342c0070000c12710083498007000d806091e0041a0070007c0609389c85611700000a21f01824020d6000000609009b42c006000003e03008342c1460000dd209008742c0070000ddc0900858a00070007c0671390ac1a1471b1245009389c81a0080000c12ed008ac1a0070007c06096e0041a1670007c9203049c4e41d7000a01201068580a0070039c0609008442c007
  | 7, 0, 6 => 0xa01272068591a4f7001240609391411a0070000dca0906858460070000c1221008580a00700024e216282240a0070000dda0106858280070000c124b390351a00700024e42b06a340a0070000c12210085828007003c09203048041a0070000012010b1400a0060000c1294008ac1a007001443e03049c41a8970000c127136859120070007c0609388043a1670007c06710685912147
  | 7, 0, 7 => 0x1c81a16468500a0070000c127100a382c0070000de609008342c0070000d2801068582800700000060900a441a0060007c6c03389c83a167000000609009e02c006001c4e416280500a0070000d6a09108042c0070000c12f2008342c0070000de209008342c00700380060900858a0007001443e03389c81a1470000c12720b1b91a0070000c120d0b08c005a70000c12713905996007
  | 7, 0, 8 => 0xc1271393402c0070015c9203048041a007003d40609008ac1a007000d80609009b42c0070007c06ee048041a16700000060910804560060000006091e0043a0060007c06091e0041a0070000c120e008342c007003380609389c81a0070000c120106859e80070000c1234008ac1a0070007c06d9048041a1670000c127148835120070000c4472068591a5a70000c12713c05912007
  | 7, 0, 9 => 0xc120d0b08c28007001440609389c83a0070007c9203049c4e4507003e00609008342c007000003e09008342c056003dc9203048041a0070000c127100835080070000c12010685800e370007c0609259c4e40d7001440609388041a0070007c0609008441a1670007c1271390ac1a0570000c12713924422007003d80609008342c007000000609130342c0060000c4409108042c007
  | 7, 0, 10 => 0xc1271393f02c00700025da01068580a0070007dc003048041a1670000c12710695512007003d4060106858280070000c120d0b08c0a0070007c9203049c81a8d700000062100858280060000c127139035f6007000d89203048041a0070007c127106859120570000c127106859f40070000cce72068591a0070000c020d0b05000f9700000060900834aa0060007c0609389c82c6e7
  | 7, 0, 11 => 0x3f89203048041a0070000c4471392441a0070000c1271009e82c0070000d840938835120070007c0609390742c8d7000d80609008742c0070000ce27241858280070000c1272069311a0070000c122100858004f70000ce27206859a60070000c020d0b0500a0070000006c2048041a0060000c12717e8342c007001443e09389c81a0570007ce27206858280570007c0609388042c507
  | 7, 0, 12 => 0xc440906858460070000c127139036040070007c0609389c9261670000e02091e0041a0070000e0009008342c0070000ce2e106858280070000006090091c2c00600000060915834460060000c127139035ae0070000c4409008ac1a0070007c0609710041a167000a006091e0041a0070000c120106859fe00700024020d0b014005a7003941201068580a007000252801068580a007
  | 7, 0, 13 => 0x1400c12ea008342c008000d90071008342c0070000006090083400106001240671391e0280070000c1272470591a0070000006091e004a000600000060115834280060007c06b3049c4e40d7000e89203048041a007000009203048043a00600024e272488340a0070000e0609008342c0070007c9203048041a0070025c0609008ac1a00700024e2723c0580a0070000c12c8008342c007
  | 7, 0, 14 => 0xe80609008742c007000001221008580a0060007c0609008742c0070007c0609389c81a4c7004180609008342c00700124067139074280070000e0a09008342c00700000ae03048041a0060000c1221008442c0070000c6a09008342c007001240671008342800700000060d0b08c280060000c44010685828007000000609008ac220060000c420106858280070000e0809008342c007
  | 7, 0, 15 => 0xce2010e858280070000c12801e0041a00700024e272069540a00700000060900834c20061b0a00609008342c0080000c127206a111a007001440609390351a0070000006091a084020060000ce272158442800700024020d0b0500a0070000c44094a0041a1670000c120d0b08c004f70000c12010685a0e007003d41201068580a007001440609389c8a00070000ce2013c05828007
  | 7, 1, 0 => 0x1245003048041a0070000c1201858ac1a0070007c060939058a08d7000d8060900858a00070000c4409009e82c0070000c130a008342c0070000c122100858760070000c127139034bc0070000c120106858010970000db209008ac1a00700024e27206858664f70000c020d0b050004f70039c06091e0041a0070023c0609108042c007000006c03008742c006004200609008342c007
  | 7, 1, 1 => 0xdd20900a4c2c0070000c1271870342c007000000609258041a0060000c120106858010d70000db20106858280070000c127139074003e7000001201158340a0060000c12723d0591a0070000c127139058c80070000c127100834003e70000c130c008342c0070000cce09008342c0070000ce2010695428007000003e03048f0020d60000c120106858007670000ddc09008ac1a007
  | 7, 1, 2 => 0xc1311008ac1a0070000c02110685828007001c4e42b068500a0070000c1234108041a007001241271008340a0070000ddc01068582800700000120d0b08c0a006000881201068580a007000a00609008742c007004400609008342c00700000060900858dc0060000c12010685a1e007000244201068580a007000005009008342c4f600000920304804a00060000c12110685846007
  | 7, 1, 3 => 0xc1220008342c0070000c120106858009f7000d87409008342c00700124e609389c81a00700024e272158440a007000e8060900858a00070000c123c00834005a70007c060900858a0007000d90072068591a007000a0e27206858284f70012406713914028007000000622008342c5a60000dca091e0041a00700000020d0b0500a00600024e27206814001070025c0609388041a007
  | 7, 1, 4 => 0xce41d0b234280070000ce2720e858fa0070000c127139074f80070000db222008342c0070015c7403048041a0070007cf603049c4e40d70007c0609389c8f41670000c127100834f80070000ce2010b140280070000ce4780b234280070000c13131e0041a0070007c6c03048041a16700124067206a34280070000c1221250042c00700024e2010e8580a0070000c1271890342c007
  | 7, 1, 5 => 0x1240609768041a007003b81201068580a0070000c127139140003e70000ce27206a08280070000c123c00834280070007c060938804560d70007c6c80389c81a167000a006090091c2c0070000c124d008342c007003641201068580a0070000dc4010685828007000003e4901824020d60000006090f0041a006000000667008342c0060000c12010685800f970000c12341e0041a007
  | 7, 1, 6 => 0x609389c8221060012406094a0041a00700024e2720b1b80a0070000db209009202c0070007c0671391e02c1470000d6a09008342c007004500609008342c007000240211068580a0070000c127206a34003e7000a0060900858a00070007c7403048041a167000003e03048043a1660000c123c008340a0070000ce40d2aa34280070007c9203389c81a1470000006090083498006
  | 7, 1, 7 => 0x88e272068580a5a700000060900a382c00600024e2010b1400a0070000ce27206a30280070000c127139044980070000c12f20685912007001443e03049c4e41d70007c0671390742c147001443e03049c4020d700124127206a340a0070000c12ed008742c0070000c1271009b42c00700124060900834005a7002200609389c81a0070007c0671008342c1470012406e5048041a007
  | 7, 1, 8 => 0xa203048041a00600000920304884020060000c127100a441a0070000c120106859580070000ce2724705828007000e85009008342c0070000c1271009e02c00700025c401068580a0070007c067139034aa1470000c127139140f80070000c44091e0041a0070000c020d0b051b40070000c1294008742c0070000c1201430342c007000d80609108042c007001240609389c8f0007
  | 7, 1, 9 => 0xc120e108042c0070000ce27206a10280070007d2e03049c4e40d7000003e03048042c5060000c1271130342c0070007c0609108042c0070014406713903428007000d80671392441a0070000c123c00834004f70007c9209389c81a0570000c12010685800c470012406090083428007003d49203048041a0070007c5003048041a167000000609008350800600000063c0083428006
  | 7, 1, 10 => 0xd806010685828007001443e03049c4e45070007c0609389c81a7c70007c067139058a01470007c0705048041a1670000c12010685a2a0070000006090085876006000000609009e82c006000d8060906858460070000c127100834aa0070007c1271390742c0570000c1271390353200700024e272069300a0070007c1271008342c057000d80609008ac1a0070000c12713903530007
  | 7, 1, 11 => 0x7c0609008ac1a0070025c9203048041a00700000123c008340a006000006c80008342c0060000c123c008441a0070007dce03048041a1670000c1271392802c007000009203048344600600000060900834006c60000c129400858a0007001240622048041a0071400c1271392441a008001240609108041a0070007c0609400041a1670000d8409388041a007001cc0609008342c007
  | 7, 1, 12 => 0xce20115834280070023c0609008342c0070000c1271390355200700024020d0b015d0007001240609388043a0070000006013c058280060000006090e858460060000c127139059500070000c4409008742c007000a00609108042c0070007c060906858460070000006091a0041a00600000920300834280060000c12710091c2c007000e80609008ac1a0070007c0609850041a167
  | 7, 1, 13 => 0xc1271390ac580070000c1277008342c0070000c120106858660070000ce27206859585a70007c0609389c8da167000d80622008342c007000e806094a0342c007000e8060106858280070000006010e858280060007c060106858280070000c1271008ac22007000000609250042c0060000c120106858760070000c12710083400107001441271390340a007000000609009202c006
  | 7, 1, 14 => 0x45c0609008342c0070007c0609389c8f0167000a00609008ac1a00700000060900834003e60000c12010685800d4700000060106954280060000ce2720685000b170012406d9048041a007000d81201068580a0070000c120106858fa0070007c06e5048041a1670007c06094a0041a1670000c12210c8042c0070007c127139058a00570000006090d8042c0060000c1316008342c007
  | 7, 1, 15 => 0xc440900858a0007000003e030488402166000000609389c848006000a006010685828007000012e03048041a00600200e27206858fa0070000ce27206850003e7001240609389c8dc007000009209008340a0060000db209008742c0070039c0609108042c007001240609008441a007000a0060906858460071400c4409008342c0080007c0609389c9220d70000c1280108042c007
  | 7, 2, 0 => 0xce2725d058280070000006090b14046006
  | 8, 0, 0 => 0xe3009389c81a160040000609389c81a165600200009711c4e40d0b01401000019c4e40d0b051b40080039c0609390041a1600400000000182478010680180003049c4020d0b000b500001b941271008342c0080000c1280390041a160040000003049c82c5046801c000001824e2724705800e0070024e272068580a0080000c12ed389c83a16004000000304bc8e40d0b001c004901824e27206800b50002480dca09389c81a008
  | 8, 0, 1 => 0x3e03049c81a1646b800003601824020d0b001c0003049c4020d0b050010001b00c1271390ac1a008003d40609389c83a16004000001f01824e2720b141c00e9049c4e40d0b014010007380c1272068591a008001240609389c81a140040000609401c81a164680200003049c4e40d0b464010007a9240609389c81a0080007c5003049c4e40d0b40000003049c4e40d42001c00002880c12713903400e000007c0609390041a167
  | 8, 0, 2 => 0x60938804560d0038000036401c4e40d0b001c00002480c127106a2400e000fb9c0609389c81a168001240622049c4e40d0040003e0304a00e2720685a000000012406090083400c000000c131a008342c007001cc0609389c81a160040006c03389c81a160a0020001f01c141271390342d00001825da7139058a0008000d80609388342c8900400006ee049c4e4700b00200003049c4020d0b014010007000c12ed390342c008
  | 8, 0, 3 => 0x671391e02c140038000609389c81a168e00200003049c4e40d0b46c01000018881271390742c008000007403048041a16003800000001824021d0b001800000f80c12010685800e00018881271008342c008000009203389c81a1400380006718d1c81a160a0020001f018261471390342d0000f80c1271390ac1a0080025c9203049c4e40d0040000609390342c8d0016a0000372824e40d0b234010002480c12716e1c81a008
  | 8, 0, 4 => 0xc1271390342c7d0040003e0372824e2720685a00003049c5c272068580100001824e20106858004f80000c1316389c81a160040023a03049c4e40d0b002000f501824e2720b1400100001824e2720685866008000d80622389c81a160040000003389c83a160a001c001f01825da71390342d0000f80ce2720685828008000000671008342c140038001271390342c05740020000001824e21d0b22400e000f80c12710685912008
  | 8, 0, 5 => 0x12e03049c4e40d0038000000018240216280018000377024e2720e85801000001241271390340a007000a00609388342c890040009203049c4e411068020500311024e2720685801200000a00609008342c0070045c0609389c81a160040005003049c4e42b068020004901bb8127139034010000000c127139034003e70000c1272068591a050040000003389c81a550a001c0036049c4e40d0b0140100001824e40d0b23428008
  | 8, 0, 6 => 0x67139058a0140038003e03049c4e40d0b016000de01824e272068580100001825ba71390342c0080007c0609389c81a160a40000622049c81a164680200003049c4e40d0b36c0100000024e2720e8580a0070007c1271390342c050040000609389c81a161600200000049c4020d0b01400e000fbd40609389c81a168000000609390ac1a8d0038000622049c4e4162800200003049c4021106858010001400ce2720685828008
  | 8, 0, 7 => 0xddc09389c82c50004000000304bb4020d0b001c000304bb4e272158340100014024e272068580a0080039c0609389c822160040003e0311024e2720685a000e7019c4e40d0b05001000000003e03048041a166000003e03049c4e42b06b8000609390342c8d0013e000007380c12010685800e000000c1280008342c00700024e272068580a0071c000920304b88e2720680200000019c81a164685000e000000c127139034f8007
  | 8, 0, 8 => 0xd80609389c8da160040003e0377024e2720685a0000001824e2724883400e000000c1271391e02c0070000de209389c81a160040000009390342c8d02801c000001824020d0b000b4e0001bb4e27206858280080000006e5048041a160038000609390441a1646802000000182528010685800e00781240609389c81a00800000127139058a005003800060938bbce40d0b002000002887c0609389c81ae000007c0671390342c147
  | 8, 0, 9 => 0xce272068582805004000000361024e27206801c0009769c4e40d0b014010007a80ce2720685828008000d89203049c4e40d0040000003048041a1602801c0003389c81a160a001f30000000c127139034aa007000003e09389c81a1602b8000003048041a160a001c00f72480c127139034010000f80c1271390441a168003d80609389c81a1600400000f501824020d0b001c00000000c12210085800c007a80c1271390ac1a008
  | 8, 0, 10 => 0x9203049c4e41d0038000703049c4e40d0b0020001f2480c127139034010004b80c1271390ac1a008000009203049c4020d0038000000018241a1611801800000188812010685800e000000c1221008342c0070000c4409389c8560d0040003e0304b88e2720685a00009389c81a1602800b5000000000609008ac1a006003941271390342c05004001fc4901824e272068020003601824e2720e858010001b00c1271008342c008
  | 8, 0, 11 => 0xce27206858280027c0000036019c4e41d0b001c010801824e27206858010361400c1271390342c00900024e2720685828050040000003048041a160013dc001f01824e2720e858010000000c1271008742c0070007c0609388041a160040000622389c81a160a0020000001824e2721584400e0001c101271390342c0081400c12ea389c81a160048000000018041a160a0018000001824e2720680020e000000ce2721583428007
  | 8, 0, 12 => 0x609389c82c6e0038000028049c4e40d0b13dc00002480c12713914000e00000001201068580a006000a00609388041a1600400000030492ce27206801c00000182402110685800e0000024e272158340a0070000cce09389c81a16004000000377024020d0b001c000377024e2721583401000248a00609389c81a0080000c12713942c560d0040006c03049c4e416280020000001b6412010685800e00018881271391e82c008
  | 8, 0, 13 => 0xa00609389c82c50004000001f01824e2720e859c000001824e2720693000e001400c12713911c2c008000003e4901824e27206b8000003339c4e40d0b001c001f1b00c1271390342d0000f80c127139058a0008000000622389c81a162d38000071390342c1402801c000001824e2010b14000e00018262271390ac1a0080000ce272088342c1400400006ee389c81a160a00200022049c4e40d0b014010001400c1271390742c008
  | 8, 0, 14 => 0x11401824e2720685801000049c4e411068580a008
  | 9, 0, 0 => 0xf80c1271390342c0080000c1271008342c007001240609389c81a0071b00c1271390342c00801825c471390342c0087000c1271390342c00800024e272068580a00701824e272088342c00801bb81271390342c00801824e27206858004f80000ce272068582800701824e2dc390342c0080000c12710685912007018881271390342c008000000609008342c0060000c1271390ac1a007
  | 9, 0, 1 => 0x1824e272068580a00801824e272068582800801824e27206858005a801b941271390342c0080007c0609389c81a1677380c1271390342c008018250071390342c0080000c127139058a00071400c1271390342c0080000c1271390742c007
  | 10, 0, 0 => 0xc1271390342c007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0x1ff3fe7e0000000000000000000000000000000000000001feff7c003fffffffffc0000000000ffffffffe000000000000000000007e3f1e0000000000000ffffffffffc00000000000000000000000000001f8fc7800000000000000000000000000001ffffffffffffe0000000000000000000
  | 0, 1 => 0x1ff3fe7e0000fc3f0f3f1f8f7e07fffffffff80007e1f879f8fc7bffc007e0fc1e00003f0fc3cfc7e3df80003fe7fcfc0000000000000000000001ff3fe7e0000fc3f0f3fdfeffff800000000071c60000001feff7c003ff80000003fffc000000fffffe00000000000000001f87e1e000000000
  | 0, 2 => 0x1fffffffffff0000000000007ff800e39c73371c6719c665c6e3678e0007fcff9f80003f0fc3cfc7e3df80003ffffffe0001ffffff800000fff001fffffff0000fc3f0f3f1f8f7e07ff00600c0ffff81e07860703840fffffffffffc0003f0fc3cfc7e3df80003fe7fcfc0000000000000000000
  | 0, 3 => 0xfffffffffffffffffff800000000071c60000001c6e36400000000000000000000000fc7e3c0000000000001fffe0000007fbfdf000000000000000000000003f1f8f7fffff00000000000000000000000000000000000000003f0fc3c0000000000038e71ccc00000000007e3f1e000
  | 0, 4 => 0x1f83f0780000fc3f0f3f1f8f7ff800000000000000000000000003fffff80300607fffc0f03c30381c207e003fe7fcfc0001f87e1e7e3f1efc0ffffffffffffffffffffffffff8007fffffffffffff8000001fffffc000007e0fc1e00003f0fc3cfc7e3dfffffc00000000000000000000000fff
  | 0, 5 => 0x1c738e66e38ce338ccb8dc6cfff800000000000000000000000000000007fcff9f80003f0fc3cfc7e3dff00000000001fffe0781e181c0e103f001ff3fe7ee38cff3fcfbfdfefffc000ff9ff3f00007e1f879f8fc7bffc0000000003ffffffffffe371b2001ffffffffffffffffffff800000000
  | 0, 6 => 0xffe000000000000000003f1f8f0007ff00000007fffffffffffffffc0000000000003fffc000000000001ffe003fe7fcfdc719fe7f9f7fbfdffff000000000000000000003ffffffff80000000007fff8000001fffffc00000000000038e338ce332e371b2000000000000000000000007ffffffff
  | 0, 7 => 0xffff00000038dc6c800000e39c7330000000000000000000000000000000000000000000001ffe0038e71ccdc719c6719971b8d9fffffe07c0f87ffff03c0f0c0e07080000000000007fffffffffe000003ffc0071ce39980000000000fc7e3c000000000000000000000007e3f1e000
  | 0, 8 => 0x1f83f0780000fc3f0f000000000000ff9ff3f0000000000000000000000000000000000000000fc7e3c001fffffffffe38e7ffffff804020fff001c738e6600000000000000000007fffffffffffffffffffffffffc0000071ce39980000000000000001fffffc00000000001ffffff800000fff
  | 0, 9 => 0xfffffff80007fffffe000003ffc0000000003fffc000000000000001ffc018030238e60180608040200070000000000ffff00000038dc6c800000000000000000000001f8fc780000071ce399bffffffffffe371b3c70000000000000000000007e3f1efc0
  | 0, 10 => 0x1c738e66fffffffffff8dc6cfff800fc1f83c00007e1f878000003ffc007fffffff8e33ffffffe371b3ffe003f0000000001f87e1e7e3f1efc0ffe0000000ffff00000000000000000000000007e007fff8780000000000071ce399bfffffffffffffffffffffc0f81f0ffffe0781e181c0e103f
  | 0, 11 => 0xffe00c01810000000000000000000000e39c73371c67ffffffc6e367ffc007e0fc1e00003f0fc3cfc7e3df80003f07fffe0001f87ffffe3f1efc0ffe0000000ffff0000000000000007ff00000000000000000000000000000000000038e30000000ff7fbffffffc0000001fffe0000007fc000000
  | 0, 12 => 0xffe0000000ffff0000003fffff800000e01c0300000701c061f8fc7bf00007fcff9f80000000000000001fffffc0f81f0ffffe00000001c0e1000001c738e660000fc3f0f381c0c700000fc1f83c00007e1f879c0e063803ff8e31c66471cc731ccd1c8e4c0000038e7ffffc719c67ffff1b8d9e38
  | 0, 13 => 0x1f83f0780000fc3f0f3f00007e07ff00000007fff800000007038400000000000000003f0fc3cfc7e3c0000038e71ccc0000000000000000000001ff3fe7effffffffffffdfeffff800e39c7337e007fe0001c600038e3ff8e31c66400000000001c8e4c00000000000000001f87e1e7e3f1e000
  | 0, 14 => 0xffe0000000fc000000003fe000000000000000000000000000000000003ff80000003fffc0000000381c2001ffc718e3320000000000000000000ffe0000000ffffffffffc00000000078001ffc001f8001ff8000ff83fffc07ff00003f003ff0000ff8001ffe003f0000000001f800007e3f1efc0
  | 0, 15 => 0x1f83f07800000000003f1f8f000000e39c733000000000000000038e0007ffffffc0000000000000001fffffc718e33200000000000e47261c7001c738e66fffffffffff8dc6cf1c000fc1f83c00000000001f8fc78000007fcff9fb8e33fcff3e000000000003ffffffe0001fffffffe3f1efff
  | 1, 0 => 0xffe38c719900000000000000000000000000000000000000000000000000000000003fffc00ffc00000000000038e71ccdc719c6719971b8d9e38001fffffff0000fc3f0f3f1f8f7e0000ffffffff1c6719c665c6e3678e3ffffffffffffffffffff0381c20000000000001fffe000000000000000
  | 1, 1 => 0x1f83f078ffffffffffff1f8f7ff800fc1f83c00007e1f879f8fc7bf003f800ffffc0ffc00ffff007ffe0000038e71ccdc719fffffff1b8d9e38001c738e66e38ce338ccbfdfeffff800001c7007fff801ff81c6e3678e3c3fff001fff03fff003fff803e0000000000001ffffffffffffbfdf000
  | 1, 2 => 0x1ff3fe7effffffffffffdfefffc000fc1f83c0000001f801f8fc7bf000071ce39980000000000e371b3ffffffffffffe0000000000000000fff000003f0000000003f003f1f8f7e0000ff9ff3f71c6719c665c6e3678e000000000038e30000000ff7fbe001ffc000000000000000000e4726000
  | 1, 3 => 0x1f83f0780000000000000000000000e39c7337ffff19c665c6e3678e3ff80000003f000000000fffe3c001ffc018030238e6018060804020000001c738e66ffff00000038dc6c8007ff000000000000000000000000000007fffffff8e338ce332e371b3ffe0038e71ccdffffc7f1f9f1f8f9e3f
  | 1, 4 => 0xffff000000000000000000e39c73371c6719c665c6e3678e3ff8000000071cc0000001c8e4c0000038e71ccdffffffffffffffffe3800000000000000fc3f0f3f1f8f7e07ffffe0000000000000000000000000071ce399bffff8ce332e371b3c70003ffffffe0001f87e1e7e3f1efff
  | 1, 5 => 0x1f83f0780000fc3f0f3f1f8f00000000000007fff8000001c6e367ffc0071ce399bffff8ce332e371b3c7000000000000001ffffff800000fff001c738e66ff8ffff8cffffc6ff1c000fffffff80007fffffff8fc7bf000071ce399b8e338ce332fffffffffffc0f81f0ffffe0781e1800000000
  | 1, 6 => 0x1fffffffe38cfffffff8dc6cf1c000fc1f83c00007e1f878000003f03fffe0fc1e3fffff0fc3cfffffffffffc0000001fffe0000007fffff000001c738e66ffffe338ccbffffff1c7ff00000007fff8000001fffffc000007ffffffc00000000000000000000038e71ccc0000000000000000000
  | 1, 7 => 0x1f83f0780000fc3f0f3fffffffffff00000007fff81e07860703840000071ce399bffff8cfff2e371b3c700038e71ccdc719fe7f9f71b8d9e380000000000ffff000000000000000000fc1f83c00007fffffff8fc7bf000000000003fffc000000e371b3c70003fe7fcfc0000000000000000ff8
  | 1, 8 => 0x1f83f0780000fc3f0f000000000000ff9ff3f70007f80001fe0003fe00071ce399bfe33ffe332e371b3c71ffc00000000000000000000000000001c738e66e38ce338ccbfdfeff1c000e39c7337ffff19c665c6e3678e3ff80000003fffc0000000381c207e0038e71ccdffffffffff800000000
  | 1, 9 => 0x1f83f07800000000003f1f8f7ff800ff9ff3f7fffffffffe00000000000000000000000000000000001ffe0038e71ccdc719c6719971b8d9e38ffe0000f80ffff0000f000e07081f800e01c03000007e1f879f8fc7b8000071ce399bffff8ce332e371b3ffe0000000001fffe000000000000000
  | 1, 10 => 0xffe00c01810000000000002010003800fc1f83c00007e1f879f8fc7bf03ff80000003fffc0000000381c3fffffc00000000000000000000000000001fffffff0000ffffffc000007ff800000000000007e1f879f8fc7bffc00000000000000000000000000000003f07e0f00001fffffffe3f1efff
  | 1, 11 => 0x3f0003ff00000000007fffc1f83c7fffffffffffffffff03fffff00003f003ff0000ff8001ffffffffffffe07e0007fe0003fe0ffff0e07c0007fc0f03c000c0e000800000000000000007fffffe000000003ff80000003fffc000000ffffffffe003f07e0f000000000007e3f1efc0
  | 1, 12 => 0x1f83f078ffffffffffff1f8f7e07fffc1fffc7ffffe1fff9ffffffffffffe0fc1e3fffff0fc3cfffffff80000007fffe0000007fff800000000ffffffffff0000000000000000000780ffff83c7e007fff879fffc7bffc3c000ffe000fc000ffc0007fc1fffe03ff80001ffffffffffffc000fff
  | 1, 13 => 0xffffffffff03f0fc3fff3f1fff7fffffffe00007fffffe0001ffffffffffffffffffff003ff0000ff8001ffffffff800000000000000000000000f01ffc007ffc00ffc00fffe0007fffff00000007fff8000000000000003ff800ffe03fffc00ffc0fffffffffffc000000000000000007fffff000
  | 1, 14 => 0xf1c73ffe6fffffffffff8dffcffffffffe00007ffffffffffffffffffc3c000ffe03ffffffffff007fc1ffe1fc007fffe0000000000003fff0000000000000ffff003ff0000000000780ffe00007e007fe0001ff0003ffffffffffffffffff0fc3cfffffff81fff8e71ccdffffffffffffffffe38
  | 1, 15 => 0x3ff003fffc01fff8007ffffffffffffffffffffc6e3678e03f800ffe1c0ffc00ffc3007fc3ffe003fffe0fe0001fffe1ffe3f1efc0001c738e66e3ffe33ffff8dffff1c787ffe003ffe07ffe007fff007c000007ffffffc0000000000000000001ffffffffffffffffffff800000fff
  | 2, 0 => 0xffffffffff00000000003fffff8007ff00000007ffffffffffffffffffc0000000003ffffffffff000000001fffffffffffffe007fe07fffffffff01ffc0000ffffffc0003fe0007ff800fffc73ff1c67ffc67fc6e3678e3fff1ce399bffff8ce332ffffffffffffffffffffffe0000007ffffffff
  | 2, 1 => 0xffffffffffffffff80007f001ffff81f8001ff8000ffffffc3c7e0fffe000000000000000000001e00000001fffe000000003fe0000ffffffffffe38cff3fcfbfdfefffc00000000007fff8000001fffffc0003c000ffe000000000000000000001ffffffffffffffffffffffffff000
  | 2, 2 => 0xffffffffffffffffffffffe0007ffffffffffffffff8000000000000000007ffffffc0003ffffff000000001fffffffffffffffffffffe3f1efc0ffffffffffe38ce338ccb8dc6cfff878001ffc001ff801fffe00fffffffc07ffff9fbfe33ffff3effffbfffe1e3f07fff1fffffffffffe3ffefff
  | 2, 3 => 0x3c07fffc1e3fffffffffffffe3dffe003ff800fe0001ff801f8000000000000000000fc0fffc00fffe00f800078fc1fffc01f87e1fff9f8fffbfffc3fff001fc0000000000ff803e001ffffffe0f1fffffffe1e7ffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x777ff7fefe820892248aa4924ac923bb4909215124aa409029fffffc925ddb6d6daa80000000000b7dbeb6dbffd2424855fffe90240a7fffff24988924a4955ffffffffffd209052493bb490921577dea409029fffffc9251012524a0124809525402592c1fffffffffffff2495254955c92495924
  | 0, 1 => 0xffffffffffb6dffebfafff9fcfff27ffffffffffffffffffffffffffffc897e0fc1e09257f0fc3cfc7e3df81ffffffffff2495254955c92495924777fb7f6fa2495fc3f0f3fffffff6bbb490921577dea409029fffffc927ffa48490abfffd204814fffffe49311249492abffffffffffa4120a492
  | 0, 2 => 0x8884949280ffff481205120905492089e39c73371c6719c665c6e3678e1ddffdffbfa9a77f8fe3efe7f3ffc8002dbdb7aa00016fdbf5800000db6337fffffffa69dfebfafff9fcfff22200020040249000a028003018007ffffffffffedb7ffafebffe7f3ffc866ffe7fcfd0411244915492495920
  | 0, 3 => 0x6db56d5b551b6db536daa9410821175d62008021cfe7e492489240480a09255204814fc7e3c481ffd2424855fffe90240a7fffff249664d95b2a86db56d5b553f7fbf7fffff49092156db500000016fb7d49240048090141b6d7f5fd7c48241492577fef7deff6dbfb56d5fff3f9fa60
  | 0, 4 => 0xeedfdffbfdffffffffffff7fbf7ffe64b6f6deaedb55bf6fd64b2583ffe220020040565880701c10180c003777fff7feff6dbffd7f5fff3f9ffe0bbfb6b6d7fb6dfdab6aff69b4f8007fffffffffffffed5b57ffffffedb5997e5fcbe1b6d7f5fd7cfdfefdfffffdb6b6d55b6d44a92a05bedf5fff
  | 0, 5 => 0xddbeffdff7fbeef7fdfef9fcfcfffb326cad95436dab6adaa9b0d87b6daefffeffdffffffffffffff7fbfff4000000000092400280a000c06001b337ff3fe7ee79dff3fcfbfdfefffc7fffffffffffffffffffffffffffff76e9ad35dfffffffffffeff7f6db7ffffffffffffffffffffed369fdb6
  | 0, 6 => 0xffe921242affff4812053fffff924fffdb5b6bfffffffffffffffffdb6f3212524a03fffdb56d546db6d5ffeeeffeffdfddf7bfeffbf7ffffffff000000000000000000000964b0124889410821177dea409029dfefec92554e18c319baeb39de772e7f3f2db711249492ab249525495592c960249
  | 0, 7 => 0xdda8210422ffff4812053bfdfd924ccdf3de7bbc9254952557048246081993656caa1b6d5b56d54fdfefdffeaa79ef3dcdd759cef3b973f9f9fff99a0680d07924a0280a0c08040800664b6f6deaffffffffffedb6dabffdddf7defbba9a7728ca36fe7f3f6c977d24248556dbe90240a7f3f9f240
  | 0, 8 => 0x225f83f0782495fc3f0f361b0f6c05dfffdffbfc9254952557249256481dda48490aa9a75204814fe7f3e481112dbdb7aa20856fdbf5800000db6777df7beee8208822088a4924ac9219b4909215124aa409029b4da7c00376fbff7fdf6daadfb7eba7d3e3fffffd242485524944a92a0492495492
  | 0, 9 => 0x88924a4955924a92a4aac00000000444b6f6deac9255bf6fd60000036db3200000003fffd2048146db6d4493990018030230c401806080402000799a8210422ffff4812053add6d904332480901436daa409029fbfdf892666f9ef3ddfffffffffffeb75b7d74449b036050492ad8360a7e3f1efc0
  | 0, 10 => 0xddbeffdff7fffffffffffbfdfdfffb32fcbf97c36dafebfaf9fbfdfbffc44fbff7fdf8e33dff7fbe371b3f7c44bf07e0f0492bf87e1e7e3f1efc0ffe921242affff4812053fffff924c4492524aaffffffffffe90482924844f1ce399bbef7bdef76eff7f7df7bb40f81f0fb6d40781e181c0e103f
  | 0, 11 => 0xcc800c01811042008020400000002089e39c73371c673bcee5c6e367aebbb7f7feff6db7ffafebffc7e3dfc844bf07f2fa492bf87f5ffe3f1efc0ffedb5b6aaffff6d5b55369b4fedb7ff490921549250000001249254001ddb6d6daabbef5b56d54fffffffffffd2424855fffe90240a7fffff249
  | 0, 12 => 0xfffb6b6d7fffffdab6afffffff924912ec1d834124af61d869f8fc7bf01ddffdffbfb2ca2ddb76ab7dbebfffbb40f81f0fb6d405014181c0e102d99be7bcf77b6dffebfaffa9d4df50112fc1f83c124afe1f879f0f87be02ab0c218464514c62188d180c0c0002278e79eefc719c679ddf1b8d9e38
  | 0, 13 => 0x225f83f0782495fc3f0f3f1f8f7e06ed01002016db50000000070384024896c0d81e09257f0fc3cfc7e3cd80aa79ef3dcd0411044111412091924fffffffffffffffffffffffffffffccdf3de7bbffb57ff6fd7d6a347ae889040080200000000000100808000ccb606c0f0db6bfafebe7eff7e6db
  | 0, 14 => 0xffe921242aff6a4800003ff6fa924e64b6f6deac9254952556000002492668080100a4928000000020102001558610c2322084210844880404000fffb6b6d7ffffffffffff69b4fa4927824bffc025f812bff804bff83fffd07ff24a03f483ff2540ff92c1ffe44bf036050492bf8360a7e3f1efc0
  | 0, 15 => 0x665f97f2f86db5d8360f3f7fbf5b6ccdf3de7bbedb55bf6fd746a347ae80012524a000000000000000001248cc8308611000000000000a4524145113c738e66efbdef7bddbadd6df5d112fc1f83c124aec1b079f8fc7ad00cdffcff9fb9e77fcff3eda6d3fb6044bfbff7fa492bfffffffe3f1eff6
  | 1, 0 => 0x6641843088000000000004020208244492524aaedb55bf6fd600000124a2249292557ffffffffff482414925337cf79eefe79de779ddf1b8d9e38225fdffbfd2495febfafff1f8f7f2089f7feffbf1c679de777c6e367cf266c9a9355e492a4a92ab0201020011100000001fffe90240a24120a000
  | 1, 1 => 0xeedfdffbfdffffffffffff7fbf7ffd56fe5fcbedb6fff5fd7ff8fc7bf002f800db5fc0b7c00dabf006d3e000227cf79eefc719effbfdf1b8d9eba777df7beeeefbdef7bddbffffffffccd619e7917fffb6bffa9d6eb6faeac3eda001fed03f6a003fda003e00177f6d6daffffffffffffffbfdf6da
  | 1, 2 => 0xbbfffbff7fffffffffffffdfefffd112fc1f83c124afe1f879f8fc7bf0154b2d65a880000000000a7d3e36dbffffffffffb6d56fdbf5dbedf5fff224d83f02824956c3f053f1f8f7e03bbffbff7f71c6799e675e6f377cf0cda48490ab9e75204814ff7fbe490cc8200401000000000000a4524041
  | 1, 3 => 0x665f97f2f8000090240a24120a4926ede39c7337ffff59d66ddfefef9e7ffa48490abfffd204814fffffe4931100100202208401004080000000099be7bcf77ffffdab6affadd6dd147fffffffffc925495255724925649044f3de7b9b8e338ce332e371b3e782278e71ccdd759c6f1b971f8f9e3b
  | 1, 4 => 0x8880000000ffff6d5b551209052496edf7feffbf9e779de777c6e367cf2ab04008020514c200804180c0c0002278e71ccdcf3bd6759b75badbe38225f83f0782495fc3f0f3f1f8f7e07fffffffffc925495255724925649266f9ef3ddfffffeefbbfeb75b7c7044bf2fe5f0492bf87e1e7e3f1efe4
  | 1, 5 => 0x225f83f0782495fc3f0f3f1f8f7e06ed65acb517fffb6adaa9dfefefffe66f1ce399bffffbdef76eb75b7d74000000000000004a92a0000000492113c738e66e78deb38cdbadc6df1c112fe5fcbe924aff5fd7ff8fc7bf0044f1ce399b8e338ce332e7f3f3cf3bb40f81f0fb6d40781e1810081036
  | 1, 6 => 0x113e7bcf77e38cf3bceef8dc6cf1c112fc1f83c124afe1f879f8fc7bf03fffedfdbebfffff5fd7cfffffffffffffffffffffffb56d5fffffffb6d113c738e66efbdeb3acdbbfdfdf3cfffdb5b6bfffffffffffffffffdb6c44fbff7fde08224a92ab824123249bb7dffbfef2495254955c12091924
  | 1, 7 => 0x225f83f0782495fc3f0f3f7fbf7e4eed0340683edb501e078607038406e66f1cf3d9bffffbdfff6eb75b7d74227ce79ceddf7bfeffbf75badbeba88924a4955ffffffffffd20905249112fe5fcbe924affffffff8fc7bf4a66b0c6188bfffdb56d54eb75b7d7466ffe7fcfd86116e5b955badd5ff8
  | 1, 8 => 0x665f97f2f86db5fd7f5f361b0f6db19bff9ff3f73847f96e55feb757fe266f9ef3ddfffbbfff7fbeb71b3d75fff6d6daff2495254955c92495000777d73ae6eefbdeb3acdbffffff3cccde39c7337ffff59d66dd6eb6f8e37680d01a0b6da80501400381c207fbb7dffbfefffffffffffe5329bdb6
  | 1, 9 => 0x665f97f2f86db5fd7f5f3f7fbf7ffddfffdffbffffffffffffb4da7f6cb105b724a036482df25402592c1fff337cf79eeff7ddeffbfdf1b8d9ebadda0340f82db6a0140f000e07081f912f81f03c124afe1f879f8fc7bb0376f3de7b9bffffbdef76eff7f7fff11249492abffffb56d5fa4120a000
  | 1, 10 => 0x44000400800000000000002010002d56fe5fcbeffffffffffff8fc7bf4b7692d25a0b6da89525402793c3fffffdb6b6d552494000000492495924000494928000002549500000006db332fcbf97c36dafebfaf9fbfdfbffc89240480a09255204814d86c3c00044bf07e0f0492bfafebe7e3f1efd2
  | 1, 11 => 0x88924a4955dbfab7fffac009002497ffff5febfffffffffffffffffff6ffffff6daabfdabff2540ffdbebfffffffffffffb7f56ffff5dbfff5fff90a0680007900a028000c0800080000092524aa80005bf6fd600000124bffb6d6daabfffdb56d54ffffffffe44bf07e0f0492bf87e1e7e3f1efc0
  | 1, 12 => 0xaadfcbf97dffffffffffff1f8f7e97fffdbfffd7ffffebfff9ffffffffffffe8fd1ebfffff0fc3cfffffff9200000492aa0000004955800000000776db5b6aa000000000024924ac927b2ffff97c7edaffffaf9fffdfbfff3e5b7fff576feadfffeb25ffc1ffff93ffdb7abffffffffffffdb6afff
  | 1, 13 => 0xffffffffffffffffffffffffffffffffffedb557fffffedaa9ffffffffffffffffffffdabffb7ebffdbebffffffffb6d552495250000492495924f41ffc92d5fd20ffc95affe4b07fffff49092157fffa409029b4da7c003ffb6dffeabfffdb5ffd4ffffffffeeed242485400000000005bedf5249
  | 1, 14 => 0xdfbefffff7fffffffffffbfffdfffffffffffffffffffffffffffffffff3e5b7fff57ffffffffff6dffd5ffe06c002485400000000000024950008880024900ffff6d7ff51209052497e4fff6deaffb57ff6fd7ff2583ffffffffffffffffffafebffffffffdbfffef7deffffffffffffffffffefb
  | 1, 15 => 0x950012050009050007fffffffffffffffffffff6fb7fef93e925ffe1d2fe895ffc325ffc3ffe44bf97e0fa492bfd7e1ffe3f1efc0113c738e66e39de33acdb8dd6df1c18349000151202a400029b4007c000005b7b6f5400024a92ab000001249fffffffffffffffffffffffffffff
  | 2, 0 => 0x336921242a000000000024924a8007ffffffffffffffffffffffffffffc0000000001b6d5b56d54482414925ffffffffffffffffffffffffffffffc9ffc9280ffffffdb553fedb57ff889f3dc73bf1c679dc677c6e3678e3fff7defbbbffffbdef76ffffffffffffffffffffffffffffffffffffff
  | 2, 1 => 0x249548120512090500027b24bffd525f812bff804bffd7ffdbd7e5fffe009024092a89049292499f00024801fffe90240a36ffea249fffffffffff7dfffbfefffdfefffe000000000036daa409028db6da89273e5b7fff56492a4a92ab004901249fffffffffffffffffffffffffffff
  | 2, 2 => 0xfffffffffffffffffffffffffffffffffffffffffffed5b57fb4da7e490004929255400024a92ab000000001ffffffffffffffffffffff3f9fff6fffffffffffbeef7fdfefdfefefffa7824bffc025fa92bffa84bffabfffddfffffbfbfef7ffff7efffffffffdfbfbffffbfffffffffffefffefff
  | 2, 3 => 0x3fb7fffeff7fffffffffffffefdffe00249000aa00012500158000000000000000000240548000512000500037afcbfffc37fafebfff9fbfffbffcc1a48000a8000000000092002a001ffffffedf5fffffffebe7ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 117 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 117 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 286 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 286 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 286 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 286 then wireAt i else 0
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
  | 5 => 51
  | 6 => 664
  | 7 => 1174
  | 8 => 585
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffd5471bfcf80ba2fc8b5c04f7e9fa4bf089f733ddc7fcd4d8e7f2d4d67dc7e5c60cc01cb2f2303ba3c150bb9b1baee0909c8e9a9037f54a89856bf3882a474d845c8de28022ecef7c544d03798ed826792f6c00746b778e7186a1537010d6c26fac76f06add9a876a23b1d161598f116157d22458f0bbcb540afa7f5274ff3f4cafc66d47fc128642a64eb24238194b3c7a554d35750f0c304eb10c2cb6f1fe29bee09b267f99ef250b2cb41edca6281dacf3361b34bca71a52203013afc0f9137ae560100087720c2b73a4
  | 6, 0 => 0x195257a6193489c21912589e18b790811884cbee18682221180d486b17dac688171b9ee816e15ab515b1cca815714ba6154bb1de1525edf112eed395126745631105329f0f92672d0f2005dc0f063a930e69421c0e15c88f0d84800e0d6d882f0d4f554f0d2a3de00cc4e7840b925b000b8ea1e00ad0fb480a204af309479c7808da7d7b08aeb98908a64f7f082dda1007c00a5d079267a006f4af9d06cb60b4064dd4e305ddd76c05cc982e05882aa4042bb25e03eea71203ee970303c8590103b80179036e7a400361c24b02f068590284f13d0250c57101f2f46e01ecadb300df684000c6b2de00a8c08300a14ad7009ab06400873e4a0059f0ab000a308a
  | 6, 1 => 0x2f1222ac2ea8b0e92e55b0bd2dcbf0ee2d78927e2d2aba1b2c5456602bdb91d72ba6bd572b3ffc342ae1a2eb2a15f8682a0889e629e5956f27fed38027947e232769e05e274b3b6d272a0efc271b163626c1536326a83ef2260ce09b25df4c7a25d5bb5d25ac383c25a7219a2575d70f24f166de24e459bf23fa214b23c6975023a992f6234ad67d227713782270998b21d2a48b2175e1a521745836211ffbb720ca106420bcc1a12089b9ab2037032a1fe7bb701fe5cf081fda167e1f5cc3131efb88281e34ec511de92a4a1dd110121dad4b041d8d0e461d74ab9d1d5ccbf41cbed7cc1c212e051c1824c51c0cce741afb3c321a6f0e981a461552196720e2
  | 6, 2 => 0x4879a5e2483e299547d53f91478d163d469dfd244645d21a44d9dfdf44a19b8144970f654439506f442f47254408fbf443baf63643951db642d5b4114223f5d841f7b18b41d5d77441a100e3418f38da4119c4e040db3a133fcb375b3f7b645b3f187e283efdb4463e990f673e88bc563e5ae7d23d6c89b43c72328d3c5806b43c4e29e63c0160423bc0ec673b98fd2c3b6212a53a72e7f23a3a14ec3a2d19d638a90c32385792db3773b99c376f48c9375fabe2371976183703ff6b36f7f85036600cab35f3fe2335d9179635897ac3356d2478343b34ce340a49b833a7fddf3353281b330c47eb33060a5c32b7231931f7206531735f1a30077a2e2f31dc8f
  | 6, 3 => 0x632dad8d62cf49cb626c4a2d622c7b49622668a46161813b60f6c54460afff45607804b95ffa2f905f15c4a75efe09455eeddfe85e96a19e5e92edb05e76ef605e6addac5e2c28525dc9a0555d5fc0b15d51561f5c9de1ae5c1f10f05bff29b55b214aee5b0fd23f5a8f30605a645e025a4a51235a40fafb59fc91d6585e0a4a572aad305682d70156653b0255fcd12f55d4e1f453efb53153c5a4d05324856f52d77521518dadd351478c19512b5c8450d7c27550ce62b7508bb54f507a76115066975e4fc56f484fa68ba64f8db9a34e415ebe4e0882224d0704b44cf96fb84ca093c84b9beae04b472be34b415f374b05aa57499924c4495c7deb4924c62d
  | 6, 4 => 0x7979154b79684988795199b9793b799a7901e84878f24ef278e77e5a78ced27878a6f13d78972d65789573697861c6da77b986d37786d26e778003a1774fbdd876caa71c76c81578766a72d77631427575a1f32b748635eb743bc8137422dc8e7382d0437345d7697327b32172bcf98a72a1092872977178722be2087202d4c57054ff7d6f7665346eccc5eb6e0189986de099d96db398f56da68a216d238fb96c42d9fd6c3379d66b7338026a96310a6a0aa0f6696409c06943ae1e68c80a26689805f06861e60067928153676cb5af6765fec866ef7d8c66bb3af56673c5c16646dc6464fc06d46491e6b56414fec563f5d1d063d2a16c638cdfce638b33d6
  | 6, 5 => 0x91118c4890d17fab9084e4b3906b9a359058405d9038fdc79020dd238fc039c28f3faf628e73d43c8dba55168d2fddbf8c9eef748b95a0498b88ebc28b747add8b55bfbf8b2e37fd8a29423e8908aab388f550db88e5d06288ba8a1c88a0f10e889f4b738867cbf887f17d2287e23cd6872d71ed8705e497866eca4a865765948553a7d7850362e78491c3b883a0e517826577a081dec5ba81bf504d8197b5fa8188683e81374bce81077eff8103148180f71fbd80ddcf4080b4893b80909bbc8015ae6c7f8ec7807f5d83c97f3004c07f0dc0b67e32215a7dfe8caf7dc7189e7cb56e297cab51927c1cd8a87c1114a87be9c3cd7be9256d7a37a8cc7a0b38e1
  | 6, 6 => 0xac66914cac0e6d13abc968abab7da6a4ab1ce9c5ab18b961aad322a8a981ed15a961960aa8da0635a86300a4a80d9e94a7d8a81ea7c6e85ba6e8d603a6c90efaa6a547b1a63964bfa62f1e81a5a32186a5597a2fa52db63da522042fa4a51446a46826d9a402816ca3f0673ea3a21b34a2ab8ddaa261df7ca2396908a1fea688a1993aada13ea0e2a0ced90aa0aaaf12a070a4449ffbbccc9f65dd329f4243419f41efb39e825bce9e76952e9dab7fda9d7675749d45af929cafad619c330d4c9b8bf06e9b8390359acc80849a20e28399bb8cee996be988995a1ae29702c27f96688ea6963826659533afd09415cd119386d61d92e8e347926bb079916f24fe
  | 6, 7 => 0xc8050ddac7913233c738447fc6e67a8dc6bef28bc60c0b46c606fb23c5e96affc573ca1cc477ed23c3d2c826c3afc62bc35a6cb8c301d0afc2c76c15c1aa1c0ac1747662c17341a0c160f71cc1375964c0e638dcc0e0c3fdc0d4f99ec07077d2bfe37bf7bf802d01bf6cec7abeb46b40bea40ba1bd7d9522bcaba1afbc925d48bc1d7dccbb4b798fb9f3a851b97dd47bb91a7b1eb8bb9068b8428a76b817d2f0b7acf339b6f0b7e0b6d2841ab6b2dc57b5b653b3b5368d35b4878faeb459c33cb2eba313b22db3deb1faf50cb10a940ab036f347af6f9498af57325faf1cee2cae91561aae7078caae3cb49dadd60924adc47a81adaf8a63ad1a2810acf0511b
  | 6, 8 => 0xdeece9bdded44c0edea8881cde034150ddbf3cd2ddb06505dd3e5747dcca5495dc366991dbfa610fdbe9dfc0dbd271d4db180c1bdae6dbaada652483d99f1265d9533587d8f05008d7f03218d7c7393cd78a9e47d752c83bd6c08171d69a76aed683c37fd5e13b9dd583d811d5777008d46f8252d4025014d3fb79dcd3f5aa18d28a558fd24a66cdd1970cc5d04d5e4fcfe136edcf81591ecf57771ecf428504cf3b018ccf27a59cce7e4c1bce631560cdf73505cdf68dc4cd8a3971cd6efac8cd2f224fcd2acf7fcd038765ccc12c77cc6aa0dfcbfd44adcb3e799fcae70214cac98df0ca271b8fca1f3d7fc9e1cc41c9200453c85a8e8bc8279661c812ea01
  | 6, 9 => 0xf62cc867f62172ccf5df9d9bf57b3b61f56d57d8f5568265f525ffd7f5220155f496727af2a34d08f290af5df274c63ef24255a8f21c9c4df205b9eff1c6830ff1712c5ef0f7ae2bf0e58ffbf0bd33e3f0a00c90f0130ca1ef45f97bef163f05eea2ea93ee133dc6edd8f993ed842595ecd2b213ec3b8d68eb72806eea2d94ddea2d8d11ea292984ea1ab464e9ffbce5e9f065bde9efcd96e9995a58e9860168e8fc4199e8fa1ffce8766a49e7dc68a9e784a70be75f2a92e5c28fe9e57a5e67e53cf43ee51f759fe50fd27ae4270a7be3a60736e367be27e3615da4e3264741e31cf9d8e2d461c9e22c0bc2e1b324a6e1081befe0af830ae0533f8adfd53aab
  | 6, 10 => 0xff049381feeb46e1fec357a6fe48e726fe097982fd11a4fbfc792c44fc12752afbe4dbe2fb64fc8efa9c9319fa94871cfa83c5cbfa063c8af9297291f9121568f8f3d0b4f8ba4904f86405b7f857c8f9f83006bef7606824f70330a6f6c94dd7
  | 7, 0 => 0xa276a3609d2766109cbe13e09ab03ee09a236260975d7d20935c21c091a900408ff05a508a64f7f0891d3ec0854b3340832462107f26d7407aa1d000762cc870755b10d0755a6990748f8370703f3cf0702ce9706cb2c8606b831c806a0261f067fa38206795472060dadcc05e4c17105a7f84e05382aab04c432a004bc783904a13fd5049c212e03f27b3a03e5cfbb03c5e4de039d8bc8038a59fe0356ee20034829b803355258031333420301737f02c0323a0285c8da0258885f024fa1ae022361270217769f02039a1e01f15b0201db182601adefc00173efe301701e9d0169a9a5015f1c8c01352e9000e3454100ddacaa00868bfc00763347005c8f53
  | 7, 1 => 0x148cc499148270b41455064213bb39851399e5af137d159a13675ed81364e40d13525e1412dc451512b48f6212373fbc12344f22122b4304120d0f3e11f9f0211182d95111335027110525a810f0ded710f06e5410d0e74110a1038e1090d49310711859106802620fc21ad20f944e600f6311460f621b960f068b140ed635530ece68190ebcdd790e6fa2b50e6595c50e56672c0e3a65150e262e370e150fb00e02eb100d683f020d4159c70d0b51b30c88f8110c51f0e90c451f2e0c33e2950bfe21200bcb10bd0b6db0c60b4e86960b3918cf0af8f3070adc7d3b0a94fb960a91bd830a7a56d20a7485a10a7181940a6f5a300a5f9c550a5779500a52c2c8
  | 7, 2 => 0x1ffa26c21fdc4e6f1fb278471f83d1e61f5e04d61f56d3ad1f42c62d1f0d534a1eb44d181e94f7dc1e57d33f1e3357a31e21b4831e16855e1e01f7391d8166bb1d619fb21d2dc02a1d15235a1d1245041caf01861cadccc41c71e4881c5b2ca51c1b4f211bf5e1041bc909241bba94e71b8667f21b591b101b57aeb41b4ae3291b1e071b1abab8251a8af6b41a68ad2019feddde1931313f190d62d618fa936918ea05bd18e5a3db18b84a5018b8204618973740185335d218520fad17e62cd317dac688175808f017515d961749637516c6595516a4da1c166030cc15e9d90c15c9631715649ebc152e337514d59c1414bdb7ae14b534d614a8a98514a5494c
  | 7, 3 => 0x2a758cb02a6230c029ffda8d29f92632299da0842942d9d12931c0292916d13e29121a1b28a985ec2891e9e2286a00d028655aa3283e128927fb31a727b507022769e05e274327e326ccbca0266672b72647d3f22604191425c134f625bddc1f2584a40525771f2b256a43852559c8a32522547d251f172e251c576524c6d8da249ed59224961568248b0204245a8f772413e44d2409cb5223f78d43237771ce234d7525233f98fe23069e5c22ee679722e8484b22dfb6ad22cbbd57229214d4222105b121f97daf21d8c1b521c1a0cc219e67f1219737ef218e4857216f51192141864720dc0ae720bb1b6b20b34d1520ae554020a79912208cfc2520041863
  | 7, 4 => 0x370cfcf836facf4a36822ce13652973f35fff72035d2ac5935836c2e356d24783509f69934fde58b34d5f650349b2d033473bf233416267d33e92a4c33ae2f24328d535f32607e9c325301683237661f32270aef31bf4deb31bb502d3151dea3311bc6c1311bbefb30f1d88830e893b330c1874830bf20fb30be633530b1fb2c3058dfd1302cef5a2fb6799f2f3605002f30353c2ef735512ead271f2e4583f12e36f3962e2d98992de3004f2ddb96e32dc2b55f2db9ec972da63d392d84f1f12d4537f32d430f5a2cf997152cc663a72cbc75032c54f0dc2c46766c2c292afe2c05e9f92beec9102b87e9732b60a86c2adaf80b2ad81aa22aaf75172a7c64b4
  | 7, 5 => 0x446036eb4435f7fc4434ab2043c02be1434d48404330ac104316f3cd4316132142db84d742bf322f425cbab84243489a423a67e44221109241d2fe564124eedf40f32d2440d2088b40777f62405a00c33ff26ea83fec9e6d3f83c3f53f61959f3f3526313edb87b03ec585cf3eb2fc8a3eb1194e3eab7ab93ea2494b3ea0d5ee3e60d2653e5784fc3e18f4f93e16d9033e0eeced3d97b5fa3d6d90453d65a10f3d4283243c870a483c6600cc3c1464d73c044a973c01a6cb3bfcf4e93bdaeb8f3bb6beb33b8dcaae3a6b58de393dcc7438cdecb338b2ae0a3878e26b3804dfb937a61aa83784c68b377daa6b374e29cc3734ec3337246ae4371dd90f37118320
  | 7, 6 => 0x4f54d3964ef6cfcb4edfaee24ea8df604ea225b64e18899e4e08f5ad4e04f6154deb255e4ddbe9034daf51624d7ce0cc4d5727714d427c134d4045134d215bca4d19fd494d029df44cea0c044cdfb5ec4cdeec904c7ee8b64c79cc554c00269a4bf7cbe34bf7bf074bda97b44bda07ef4bd606374b6418664b4d97c54afd3df64af7ca634a80849f4a6df3f04a50ca294a07da0049dd75b7494dc8ea491503e0491384b748e36a4a48820a89480d3d3747ea749447b536f447824597474ae0e5471f10cd471b54c746c85112467d4195467018b6462d448b45f6af484574cd564561fc9545553f88453a48094516dcd344d3e57c44c812fa449cab7f447cce60
  | 7, 7 => 0x5d626d455d2738d75d1ecaff5cc82cfa5c6f7e7f5c6f06355c19f3645be5a1115bc1c96e5b9e4c375b79bd235a3f1ea55a25d2055a226af159fde2ca58ff7893586cab3f5852ae15584c301f58349362581f726857d39ac257b3b76857973c49578eef215736d5f457365bbb571f670657070c4f56d92d1d55d71e3d55cf124055be50ef556cdcc65561ece85540c7ae5463fdb55442c4755402e19b53f4d42853e2c52953d63a6953d021ab5392541d538b836453874a47536a91e2535d40a6533f520a533ed83d52e024045246ebc5517aeed2517358d0514e66365127d968512274e6511a28bf50cc7cb55097230b505c8c79505707c94fd0fd9e4f85a959
  | 7, 8 => 0x6b5b91176b2b204c6ac5c9a26a7147306a40c5b76a3bed8669d2eb7f69c4192169a3cd4068c73c9868b92df768a813536889e0736884795d68219be2681ebfe76809bf0f67ff72a8679e92206720ee1a66cac01b66c92d04668ed67f6666e744660932346606f8f365a0d086657748676482279c63e0daa363d7187c63af3145637010c96368653462ccf2c462750143626d134f62076e9c6205ebd86200c30661c4648d61c1c58d61760386610eab2d60c2b5c86098a15e5ff834195ff6bd325f2922275f18d7965f03f7c25f02e4255efe09455ef28c9d5edea54d5ecf5ffc5ea905645e2af37d5e0ed5125e0501665df7bb4a5ddd426b5ddd122b5dbf7c61
  | 7, 9 => 0x786cfde477ad235b7791a784775bb9297747599876e5e75976970e28764c925c7635c756762185d97609b9cf75a999bc7565c008754e146e74a70415748ce2ca747bc02e74534ff1744c28c073f21ba573aa35b373a2ad457347ed9b731dec597318b350731551ac72c33a2372b18b27729ddbc972878e6072562a0c724bde8f723aadea721be5d971f0a60171cdf22771cad3e971bb86d571bb68617176b90a717415c7714964a970ec57cc70abd6ca7073571e706079157012419c6ff9f4c36fd169ae6fccf5116fa7c9f76f7ac8ff6f731d596f28a6ee6ef10c6c6e6e7c276e40c3be6e295eb96da1d0876d5379ad6c782e536c1d2efc6c0f49c86bc2002f
  | 7, 10 => 0x86bd4df286a4b7d6867a8758861c2e0f8550838c8543150a85183b3b84f1a8d884deea4584bc4dc284b54a5f845a8e8b84289c5e840618e783c2d07683395ea482cf09478285c691828287ca82649a208255a15a8213d6b581e2ca168159c9f080ffbae480e6c36080b5e83c80b06233806b993a803888d780297c22801ee4e37fe80b8f7fabc36e7f9fbc537f34ac6f7e938ee87e36f1407e2821c57d0d2faf7cff4c067caee35a7c8e66227c049b887bc834537bb7c7a97b8cc1427b4e07a07b2246947b205a2c7acfa6757acc05217a81edc37a3dcc357a33903979cd94e079c0749279a807f8796f77757967704c7923b56e78c7996a78af36c178975718
  | 7, 11 => 0x94e585919484796a94679edc93e3975693921dff9329b46892e838f392ae44c09254013c923e8a8f92122b689205e85591e8cbe4919a97cf9189250d912e89479113a2ba9110daea910f405390faa97290c77b3890a7af9c9063591e9033c7bb8f0e14ce8ee289038eb7a4f68eb256cc8e765a8e8e70a8f48e591dee8e4095808deb1aab8d6cc8918d31ab898ce6217b8ccda7438cafb00e8cadea3e8c79e4278b8f22ad8b7c34f38b41456d8adad33c8ac5b7028aaf3be68a9d46c58a6c67b38a5751268a4cadd08a2850358a09ae4389bfb18a89b70c1789681db689648bb688b31da288ad60058895d6e7880948ff87935b7d878ee184872c744a8715f0ed
  | 7, 12 => 0xa4d3afe8a497090fa41f4463a4145d2da3fb9652a3b43106a378b4b9a36da1b9a30fcab5a2d4b0bba2c84752a1ff4b3ca1d88848a1805d3ea17419bf9fdc26a59fd19a899fc7932e9fafb4689f73db939f69d2499ef5815a9ecfa8da9e9673539e61534f9e5a14da9e103f359df5cf459da51ffd9d5e80fc9d56dcac9d4eed769d16f8909ce6b1039cdb8c079cd778ea9cac6cd09c5450049bd8e9f99b264c8e9ab5ef7f9a9081629a757b5a9a383f6a9a11f4fa99d39a8b99c5c77f99afb323999ab00398a714d8987ee8d7980d86e597f3397f9797e9e79735c7fa96facf8796adab44969a3d8695f2243b95bf77999590b626958f7674958ec19b9574a010
  | 7, 13 => 0xb5371cfab4a37832b49cff56b4051a6cb3d42ce9b398956eb37096aeb1cee371b1998ceab13cb462b0e9900cb0d2a5a4b0c37f5fb055f08bb01d9321afa095e0af78cf2faf59c159af53348eaf419ceaaf40f685af338c16af235959af0b9cdbaecd5a69ae7a00e3ade1f4e5ad7f6077ad5607a7ad5428b2ad3439d3ace7e722ac9c5b78ac82173dac65e7a8ac124d99abc6b1f2ab5e85d4aafffa6caac844c7aa06d6bfa9fdeed8a9430d46a91b2715a8b2df49a88b204ea833fadca7a8ad59a78b9317a7785c9ca764b1dfa704a12ea6fbbfe8a6dcb06ea6d67604a6ccad21a6a143e4a681b707a640357ba5e5b191a5c38096a56f79faa50d1fa2a4ee5bc2
  | 7, 14 => 0xc59ab00bc5395088c49e94e4c47e3942c47b72c3c431b7c1c39c7124c33aa791c30f9dd0c2cd0c77c25b691bc22a08b0c210a8c6c20e3427c1ae50e5c1816788c115121cc0e7446fc0bfd2e3c047c27ec03fd348c03691f8c01b8650bfcc71d9bfc3a3b1bf798c53bf461985bf0d2c90be9436fdbe6838b1be09d4efbde3152dbdd5606abdbc0bf3bda6d551bd816734bd5f690abd4bb9acbce88bcdbcb17961bc9c0c5fbb34bab4bb217bf5ba286b0cb9ebb559b9b17a84b9042b79b89b4b4db89a4bd5b88be143b85e642cb839919bb7f16464b7d86cd2b79c2eb0b7755f3cb7599c14b7437d1fb739b4d9b6d7c522b6bae2b4b5fa4e67b5c9bb84b54e096b
  | 7, 15 => 0xd346d65dd2ba8ec5d2a7c551d28a48fcd28854a0d270dac7d2646721d24aa72bd2232884d2053240d202a09cd1a46164d16bcd99d0dc7e4fd0db3226d0d23c34d0c7976bd0274561cfe54961cfa077ebcf765337cf5d67b2cf3610f1cf08f8d6cefd55cccebd5b67ce950b27ce86bb6ccdf784aecdf24a7ccdbcf0d2cd98b1b6cd679067cd65863ccd3d5fe9cc7c9250cc7b8a44cc357653cc057ca9cbf8cfc4cb37e1d1ca9503aeca0fd9cbc9f58700c9b130dec97341c9c95a9dd3c945605bc92a3de0c91b24fdc825abedc8205dc1c7fd6837c7acca24c7915981c77d6521c738447fc723cbeac7102a35c6fb6168c6adc326c676881cc5d0bc2ec5ae0772
  | 7, 16 => 0xe5116675e50187a2e4c862bae47b7a0ae44c29ade445ed27e4205b86e411e8c5e3d9d697e3bd7803e3b42d0ce39a517be36622a8e32cc6bae31cc7fae23f659ae20bc8bae1385916e10d18a4e0b4f4b0e08e32fbe048b1d0e03c9f7edfa25f33df87b530df7e785fdf035b47dd831a8ddd1950dedc71d6f2dc4a18efdc420a23dc3d9fa5dbef145fdb6a6ca6db503990db2a776ddac952a4d9ec8cf9d9e4c081d9e49dc3d9dd2421d8cfa29fd8bfff4bd8447b9dd8114532d75763ccd74b9fccd727c20ad72631afd7244ef1d723b091d6e06a74d6617c80d61d082dd545c405d4b3a06fd4a2d4acd46d8f6dd3e17c61d3cffe8dd3c294e1d39c51fed3931bb2
  | 7, 17 => 0xf9cc01a5f9bce6f2f9b12052f8fe0858f8e60afef8b10098f8750f49f74d98d6f6be1b59f6ae3f24f6604bd0f60c63b7f5a6516ef561c099f4f61812f494a606f4033b6bf3ad1173f3aa4532f2d71a2bf2a2a46ff23d4da3f2128fc2f1c98dd9f1b4637af0b3f493ef9c39a5ef66515eef505835eea97435ee573222ee426a55eda63b9ded380f63eceba0d8eca9b022eca04be9ec6ffb2cec64279bec4c176cec16da33ec0c0acfebf83c7debd44efeebbf6fd7eba62559eb65815aeab87239ea2c3c73e9ae5f60e9825558e9676deee93feb14e86a68e3e7d97a98e6e8c644e6904ae3e66b5aece668c321e635ffcce5ec7a2de5e5d144e563cd62e55ff241
  | 7, 18 => 0xffdf9f6aff3d0c90ff2af262feb761e9fe81d1effe5b5278fde618fefd9c6aa0fd1578cefd0a77ecfd0940f0fcd3c5d1fc792c06fc09642efbcf63b2fbcc9114fb9bf39ffb90283efb35616ffaa06856fa45a135f9e169f9
  | 8, 0 => 0x13172ba712afea60127e084312125046120c5b7311f56dd811aa665d1134d98b10c681c91088948f0fd78a7a0f3fa5900f3ad1d20f0eb80d0e582bd30e0815b50dc84fe20c773f860c6a0e1c0c5d09e50c0d30c80bfe0a830b907baf0ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a1fa6d6091c8009090539cd089092cb0833f08108132e7707db97c807d6e69c074f518406f85203069910f8068a022605dedabf053879fc04d92638048b09aa0455b2390449746d0437229603c5ab7203175a5902c61e3b02b2e7c0029f3d0302364b0c0207384501dbcf0801203cb5011ae94c0114c1ea00df684000ddf2a30028e6e600274461000825aa
  | 8, 1 => 0x28f77bf628e43b1e28d33cda28c93b4a28c111d327dc96a027b71d742770017727335ae8265163082629e4ba25cf8ed225b8ea7e254a64ef24ebbc0224adcced2417f12f2406283b23d66c012337f35b22cbe4a522a83ace2272cfa3224ab55921b1134020d53b2f209f67772073dbac205a86d11f6c42e51f598dcd1f3951a11f233dd11e4a28f41dedaf2f1d6cc1251c4f9d401c4397801c21cf931bfa5e071b7a5e6c1b5611741b23c1681afe2ed51afe09451a80a4a91a512f1a19cec221191da05118f69717188644d0182316f117beeb92179e92531796d8b6165c0719164f3e2815ecdf7b15c9f8f41526407d143b447a13d5d6711398ef5013741cbf
  | 8, 2 => 0x3eb9d19d3e050c1e3dfef4a93d79f0be3d5b38783d4653de3d421e443d156d413c72e43a3c47a3c83bef7fd43b833cf43b772aa23b6203c23ac240543ab903833a5d6d8d3a3de66b375cae6736e85c4c36b7a75736703f8936650291360b263135758c3a353ad8eb3539ee0d351f4ba5351f28e73517af4534fd8f9434f24128348ca959346df122340a2dc333fa8a6f337f06c132624d2e321af5983209bee4315793512fd2b83c2efd20052efb36e42ee480802e8161812e5ad0f42de250752dc2dfc42d85324f2d5db3a82c15bd4a2b7606152b745f432b6edaf12b61d0852b1fd4852adb030f2a709c152a4383fa29cf964b29c146902946da27292cd5a0
  | 8, 3 => 0x566fec9355802c5955229a35551bf51d54faa4b6547a381d5464510053c3176a53af9a6d536d36bc5288adbf528823fa51e8ca485169f3c25155cf115148bef55146eedb50cbe8454f67b15a4f47666b4f3dc68f4ee79c974edd0c554ddd2f934d4d1ae64d1f0d0a4ceeee9e4c976bcf4bc1e32f4b8bd0864ad6c4c94982a83a48729a8748262bfc47e02f1c47aa8650479eb2bf4745eed14732c7a14719203d46a00c7e460f732745d706d0455186bb454ab35b44cc331244bce07c44a1f912429c681a41a5e61041579f7d4127055140fbaa5140bb737440b45a6740656172404f1c0b404bf199403c12c63fb6052e3f565a033f4c73e93f3c68383ef80327
  | 8, 4 => 0x6c3fb0cc6c2af9786bc50eb06ba28d866a9ca6ba6a865dcd6a08f33d69b050426990f250698745fb687be4eb686b79bd6865a0126845dcd767d1ec9567c38335670c27f966a83bea6673a3f366337e2b65cf86ba65ac0cb8658d4dec650d018564551b28640b0b2163e0daa3632cf89862e4a82462d8f10d629d57ab6256236e623d59bb61ba2ea661aab76f611f4c9560e283725ffebdc45fe8db155fdbcaf95f0070025ec4e5225e9179445e6fdd7c5dd1ec855d9edc225d9313835d2be6265d2251fb5cd9d4965ccd19515c99a7b05c5a729c5bc117205b75e7395ad63cb15abc8ed05a659f515843cc1457b88cd65709eed657071c3856cab36256bc14ea
  | 8, 5 => 0x84515c628335bccb82fcaaae82ef922681a0fddb81825f1680f8674380bf2f2980a4cea9805cdfa18059a2527fd0a08c7fc58d287f4e6f717f3218677eb1fcf27e66cd0b7e29b6107d7af2fe7cd1c3137cc8d37b7c64df8a7c35fc257bf5a68f7be224367b4f81ea7b34b1e67a915ed17a7d51517a3dcc3579eed83c79925e6378bbf1df789c2ad678684b4e775fe21d77586f6a7703944876f5200b7656ba3b7610422374202eff73c806ee731551ac71df654071cdf227712eded371246430709f29e0709007b37088187d6ff842d26fefbffa6fe334a96fdfd4706fbcfbd86f96aa0c6e9f6f316def1a866dc9ac696db8b9526d9049156ce1db266c723022
  | 8, 6 => 0xa5aa05cea5131d6fa503ab16a44f8f04a3bc95ada2dc573ea2bcd0bba2856c09a1b7ccb9a1227608a075f11b9fb759849f7083209f665d639e87d3649e6b37349e4d97ba9d7dd3be9d74f3089d5b9bb69c5f7a039c2db8489bdba5659b2729919af4a6149abe4f1999eba47299e605dd99563c299953801d98a02c33980b978697c1956c973ed5bb95a5e4029535e3b293ed392e92e0a5cc92b76c1d92586433924c0e44916cbbed90bdf7529084e4b3904481bd8feaa4688fd5b8278d8d8c8c8d6196138cf9d90f8cf5db518ca08ee28c564a1f8bf9ac1f8af104c38a59084f8a31c0758916220788e0c85d887d9a7e882cc929878f7c0086a9c1b58533b156
  | 8, 7 => 0xcb0bf4d2caada87dcaa8a944ca247a61c9a9074bc7b2b977c749d4ecc665ab70c5abd254c57678aac4fea445c35c2706c25b793ec2054b3fc1c961a3c1a17268c17b955cc0b1d38bc01f313fbe46a967bda79e73bd29a123bcfc50b1bcb08eaabca76cc7bc493651bb4b2d4bbb314856ba193071ba09eb20b917cd8fb89cf869b83ab2a9b74b13ccb6d8d75bb5f3d32ab55cf615b4ca53c9b3a73663b38bd90ab36f1e86b2716118b270e6dfb1835a13aec60e88ae97cbcaae42d19aac88f15aac0707d9abd1ae2faa8f5ebaaa085ec7a9dcb0daa9167427a87d0737a85be6eea854886da8249728a81a4110a7b45779a7325707a7149313a637c91aa624e046
  | 8, 8 => 0xf54c801ef50052a3f4ea3e47f4d53b27f2d2750bf2355aabf0ca0198f0c94cbff02010b5efbf048eefa22a00ee43f5cfed4cb68ced407379ed235708ec49cb77ec02065ce8083267e7c5efa0e7b46f4be6c9add1e6b6c017e591dc4ae5443967e4f1973be4bc0458e3e7eb29e3e5f6cde3693597e29b469de1f7d916e052c65fdf632782df40a40bded08536dd82e64bdd4e61d9dcdb46dbd9ce1a0cd980a4dad962ace9d909a4cbd8a058a1d702bf77d6069045d56e1b5dd4faffb6d4a765cad2e7ae7fd2cc32a8d1d1994cd1866965d0a04b2ccfe18f39cee4c0d7cdfdc547cdd866edcdaa8891cd75390ecd087d4bccf611f9ccb1442ecba16045cb4cccc0
  | 8, 9 => 0xff59cf87ff4ee851fe02d276fd325139fb8c9ad2faea3f8cf889789af8213c27f7e6f7f4
  | 9, 0 => 0xf98822deebbf6fd7d292fa8ecd087d4bcbc2a3a1be137c31b2f317faaa179779a31aba40a11191f47b9511f563e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf124015d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x4a0824080037181210c08000000000001800840540e300000000008020c000000021042000000002008300015068843008ab3a8a1088000005484300c00000000000002048dc6048440000000000802020037181210c080000000420828000000084105001b8c0908604000000010040e2acea28422000000025041204001080a82c6000037181210c080000000200830000000084105001b8c09086040021119350c0000000aa08102374dc60484400001b8c090860400000000000100000000200808000000084107
  | 5, 1 => 0x46484300c08000012820902001c065484300000000008020c1637181211000000000042083b710d60484400001b8c0908600000000010040c0000000200830000025005204000000010820a0000080210810000a90809180000dc6048430000028c090860000000802108122acea28422000019d35084300
  | 6, 0 => 0x1c2080000000320424000000000002000000008410500000001822080021195314c00000030242101000000004010600182c09086000007981210c0000c01086a98000000000c8109000240d1086000000000210410008a90860180000d821002300000902a80460000000162108080000000420820008445115300000000010820a00000844348080000000000020008446415300000004202c40000000000384100000000200830000000006104000000000000800000162108080000000420820000000012104
  | 6, 1 => 0x420044040060084434c00000f1080118000000048842020022a0d108600002100e058c0000c009062980000002101220000000001902120000000320424000000020083000c521016300000006c908404000000021041c004221a8618000000000841080002c0d108600000001a210800006e9080b18000084434c0300000000010820a0007981210c00000000020882000002110d20200108caa18600000000e2108080000000420838000025041204001080901c60000000002104100000024421000000000040106
  | 6, 2 => 0x1bac0908600000000001841000000002088200000120c5202000000010820e000000000001000001080b10000000000000030001c42180600000018121080800608344218000000000801040001c4222a6000000000210414000000000001800dc60484300000004222a404000000032042400000004208280000000401060023a6c90860000000840548000009108011800005521016300003806c9086000021180324c000000034421000000000040106001086ca286000021019038c000000000090820001e210c0300
  | 6, 3 => 0x1080c81c6000000000000010000732a42180000000000a10400000809084040037181210c00000710801180000000488420200000c0908404000000e210800000000064084800000004010600000422024040000181210808000000042082800000004010600000000000080021019038c00000000042083800000004010600000000000080005884300c00000000020083001d9210d4300000004221a404000000010041800ec9086018000000000841050003c4200460000000002104140000000420828000000041104
  | 6, 4 => 0x6000000010041800e09080b1800000e60484300000000010820e00000002004100000212241010000006884202000000008020c000000010041800000004208280000000c110400000000000080004884058c000000108011000000000084104000004202c400000000021041400001080b101000000008410700000421aa404000000021041000cea28421800001d45084300000000010820e00000000284100000090629010001e210163000021a42004600000000021042000ca090629800008463515300
  | 6, 5 => 0x8020c000000e21080800000004208280000000000030018209108600000000021042000000000508200012210c030000108ca024600000000010041800869086018000000000000040001c42004600000000021041400421aa6a18000000000841080000042202404000000010041800001080b1010001e60484300000004201c400000001a21080800000002008300012210c03000030042192600000000010041800420248a980000dc60484300000000000820c000008405880800c2908609800001e21002300
  | 6, 6 => 0x8020c00000003044100000302421010001e210163000001c0d1086000037484038c00006a302421800000000000006000000d10840400210c0254c0000000004208400000000c8109000004201c4000000000304410000f3024218000180210d530000000000000080000000100418006010864980000004348420200000000802020000000100418000932a42180000002110120200000001082100021016434c00000000020083001802111530000024420046000005884008c000000000420828000012014200
  | 6, 7 => 0x420284040043484300c00000910801180000552100e300000000008020c0000012210800000023242100000000008410400000c090840400000003204240000000050820000006884202001aa421806000000000304410000000008082000000004010100000001902120060084434c000000108091000000e21016300000008a9084000000084300800004c8900a9800008405416300000000010820a000011930080800000002008300000000000070030209108600001200e314c000000000420838000e21002300
  | 6, 8 => 0x3b24218060000000000184100086b0242180000d406884300000000008020c00001192108080000034421010000000000004001080c81c600000008435480800001086a901000002110d202001b8c090860000000840088000000000420840000006884200000000010820a0000000210414000910801180001c036484300000000000000e00000122108080000302421000000021101202001086ca286000061484454c0000001080b1010001e210c030000000000000060000000100404000012820902000000000e104
  | 6, 9 => 0x42202404000008443080000000344210100000000401060033a8a1086000021012314c000000000000000000000010104000000019021200000000000100000000420828000000084107003a809108600000381a210c000000000200830000000084105000000010820a00000001004180000000208820000000040106000000010820a000481a210c00000000042084000d821002300001086c024600000001a2108080000000400820000004884200001b20910860000210c9008c0000000140a1000000e21016300
  | 6, 10 => 0x1902120000000100418004c8906a1800000000006104000006c9084040035484008c0000000000508200000404842020003cc09086000004884058c00006a908601800000043484202000000000a2080012012154c000000108071010000e60484300000000008020c0000084300808000000042083801c121015300000000d108404000000004841000eab0242180000000000e104000002418a40400700d9210c000000108809010001221016300000000008020c0003812210c000000000200830000000084107
  | 6, 11 => 0x4202c40400000001004180000108071000010d2100e300000000008020c0060084454c0000c2908869800000000000003000000010820800000840548000000000200830000000084105000000010820a0065084434c000000000420828000000004106001ba8a10860000000003204240009108601800010d068843000000000108208000000021041c00001080b1010000000010104000004202c4040060048314c00000002a0b1000000021014202001b8c09086000007884008c0000e09080b1800000000084104
  | 6, 12 => 0x8020c000000021041c004202a071800001e21016300000000001c2080036084154c00000010809101000000000000400302091086000045484300c0000000004208280000000c8109000004201c4000000000048410000000042083800006048420200000c09084040035484058c000007034421800000000000004000000010820a000541a210c0000000244210100016210c03000000000080206000481a210c0000073024218000084048d43000000000000006000000000000c0000108071010000000084108
  | 6, 13 => 0x10820800000843008080000000420828000006884200001baca9086000007919210c0000001080a101000d921015300000004201c4040060084434c000000000420828008403816300000000010820a0043484300c000000000420828000021016202001b80910860000000002104140000000200830018d211013000000000024208000000021041c000010809101000002101620000302091086000007514210c00000000020080801d436484300000004201c40000000001004180000000608820000006884202
  | 6, 14 => 0x3004222a600000000021041c000b108011800001206884300001b04200460000000d821080000422288a9800000021016200000000d1084040021019038c000007108011800000021115202000000019021200000162108080000000420828001221016300000000010821000000001004180000000000020000000040106001bac0908600000481a210c00004221a86180000840490d30000000001082100000000210414000000064084800000000e104001086a9a86000000000000004000910801180000c065484300
  | 6, 15 => 0x8020c0000000210420006e32a4218000000210c0202000244202c600000001a2108080007024421800000000041104000000010820a000000021041c0000108869010019d45084300000004202a40000000000284100000000420840000000084104001086a9a86000045484008c0000001086a90100000000c81090003cc09086000003812210c0000c01086a9800000000040106000000010820a0021012054c00000000064084800d560484300000240d108600000000021042000001088090100000054c0200
  | 6, 16 => 0x1ba421806000036084008c00000000000002000dd45084300003aa42004600000000000001000000000308200000000000030000086908404000000010041800000344210100000000c81090010886a186000000181210808000001c4210100000038842020000000024208000008405080000001080b100000000540e20000000c0908400000000010041800e0908071800000000000008000000010820a00000000184100000000420828000021002202000000008020c000001621080800c61088a9800000021012202
  | 6, 17 => 0x10820a00000001044100000000420828000000040106000000000000800000002104100042032071800000021014200000000d1084040005884300c000000000200808000e210c03000022a4202c6000060084454c00006e3024218000000650842000000000000008003541a210c00000000060882001c03648430000024c090860000000840508080000000208820000000000004000006c9084040000084038808000903442180000840640e3000003c4218060000001812108080000000200830000004884200
  | 6, 18 => 0x1822080000000028410000000064084800004308420000000001082080060412210c00000000020083000166548430000000000242080007514210c0000000004208200000000401010002c4200460000000002104140000000000030000e06884300000000010820a000000010041800000000000180084451153000000000108208000000021041c0000000200830000000040101001824202c6000000000210414000000042082000000000e10400000001082080076484300c00004201c6a9800000000040106
  | 6, 19 => 0x1822080007884300c0000001088a901000dd210023000000000000008000000000841000000004208380000211012020000000080202000001a21080800000000000180084434c0300000000010820e0021180354c00000000042084000120688430000382ca9086000047595210c00000030242101000dd45084300000004222840000000002104200000108071000000021101202000000008020c000000021041400000004208280000000c11040000042004400000001221080800000240a9000000000040106
  | 6, 20 => 0x1aa091086000005884008c000007108011800011560484300000000000001000000c81048240000000420838000060484202000000008020c000000000000c000010860100000846010d3000002442180600000000e2108080042024071800000000041104000000000000c0046484350c0000000000000200000000c8109000000008020c0007884008c00006e30242181001c121016300
  | 7, 0 => 0x18220800000000384080000090011000000060484200000000910840000000000000080000108869000000000084104000000702c400000008430080000000000000280000434c020000000000822080000000000008000002442100000000000e1040000000000010000000003841000000000b0810000012095200000000001c20800000002104100000000000028000000000009000000000000c00000844308000000000608820000000006104000000000000000000002104080000000420810000000012102
  | 7, 1 => 0xca90840000000840588080000000000040000000000005000000d10840000000000000100000000608820000000048102000006a9a840000000840088000000000050820000004802200000006c908400000008400880000001080b1010000000084102000000018220800000001044100000000600810000000000009000000000c208000000000001000000000000000000000000040000042202404000000004841000000000a081000002100e200000004201c40000000000484100000000640848000000000000
  | 7, 2 => 0x1082080000000304410000000009082000000000a104000000010820a000000000001c000000000004000000000a104000000000000a0000000000018000022842100000000008410200000421924000000006008800000000000003000000480a2000000000014208000008403880800001086a1000000000000006000002420a400000000010041800000000708200000000841050000086a18400000008405880000000002088200000210c1200000000000000800000003044100000024869000000012002200
  | 7, 3 => 0x108208000008405480000001b0011000000000012104000000000000800001144548000000000208820000000012104000000002c2000000084300800000002442100000000000e102000000000000000000190388000000004071000000021115200000000010820800000840088000000108071000000000000009000004202a400000000000001c0000000208820000000084104000000002c204000000010041800000000000280000048162000000000000008000008430080000001080b1000000000000004
  | 7, 4 => 0xa000001205480000000000000380000120952000000042182400000000000001000000140b1000000000000004000000010820800000844348000000108849000000000000008000000d108404000000000001c00002324210000000001011020000009108400000018045480000000344210000000000000090000000000008000008430080000000240310000000000401060000000014208000000021040800000040b1000000000000004000000910840000000002104080000000000020000000084102
  | 7, 5 => 0x4201c404000000012040800000000000380000000000090000000108204000000021041c0000000420810000000000002000004201c4000000000000000000009082900000000000e104000000d10840000001812108000000000000040000000084105000004202c40400000003204240000000208820000060484200000006a9a840000001150088000000000000048000000006104000000901c40000000000284100000090829000000004884202000000900c40000000480088000000108649010000000000001
  | 7, 6 => 0xc208000001221080000000244210000000000000060000000118212000000000002400000900b10000000000841020000000024204000000000001800000000000200000000061020000024082400000008432480000000000000400000000000040000000180204000001205880000000006088200000000c11040000000000006000008405880000001080710000000028c0200000000901c40000000000000100000000420828000000000004000000000000a000000004841000000148a9000000000000009
  | 7, 7 => 0x21a204000000000001800000000000280000210c020000000000000120000084204800000021a86100000002111520000000000000080000000038408000001460900000000000a104000000002820000000000000000000000420838000000084102000000000000800000000384100000000000020000000040106000000000c2080000000000014000000000000800002100e202000004201c40000000000000140000000420810000000000005000000010820a00000842048000000000010810000012095200
  | 7, 8 => 0x8000000032042400000244210000000000000060000000024200000000021041c0000000420810000006884202000000000000a000009503880000000906290000000210c020000000000000000000119210800000010860100000003600220000000000242080000084058800000001401100000000000e104000002ca284000000084454800000001c6490000000000000040000000108208000000021041000001b28a1000000000006102000000010820400000840588000000000070820000004884202
  | 7, 9 => 0x718040000000000000100000302421000000045416200000000002420800000063548000000108011000000000084102000004202c400000004805880000000900710000000000c8109000000000c20800000c0314800000000000002000000000000400000000282040000000000008000010801100000006048420000000421aa400000000001841000000002008300000018c0200000000001c2040000084304800000000060882000000001210200000000242080000000100418000002401100000000640e200
  | 7, 10 => 0x20000016304800000000042083800000000a104000000000000a00000003044100000000070820000004884200000000000000800000001004180000000608820000000006102000000010820e00000c015480000000000000200000000061040000000000008000000e3548000000108869010000000000006000000010820400000002104080000032071000000000000000000000010820400001952108000000000030820000006884200000000b180400000000000000400001086a9000000000084105
  | 7, 11 => 0x5004400000001221080000000328a10000000000000020000000108204000000000001000000000000080000120c020000000000000080000016008800000001c03100000000000e10400000001902120000084350800000000060882000000008410200000420aa404000000000001c0000000000028000000000001000008c90840000000000484100000000420828000045115200000000000000800000000000100000000000040000000041104000004201c40000000122108080000000000038000026514200
  | 7, 12 => 0x9192400000000003840000000000000200000001011020000000014208000000000001800000000000280000000c8109000000000000a000000002840800000002008300000000021000000000082208000000000001400001088a9000000000084107000000000000400000000384100000000000020000045084200000000000000a00000000000100000000420838000060484202000000001420800000000000240000000000000000006884202000000000000c00001812108000000000000000000000084102
  | 7, 13 => 0x19021200000000184100000000030820000004806200000004201c4040000000048410000030242100000000000000600000001822080000000100418000021a60100000000000000700000c01aa400000008405880800000000000400000210c0200000004202c40000000483508000000108011000000000041104000000912a400000000000000c0000108071010000000084104000004202c40000000d945080000000008a0800000000084102000000000000c00000000484100000000000040000004884200
  | 7, 14 => 0x91804000000000000010000000000001800000000e102000000901c40000000060088000000000208820000000000000000000000000800000840388000000000000040000000000009000004221840000000121208000000000000030000000084108000000001420800000d921080000001b2421000000000048102000000010820400000001044100000000200808000000000005000000002420800000000000080000108011000000021002200000000020220400001812108080000000000008000000006102
  | 7, 15 => 0x9108400000000000000000001b242100000000000e104000000010820800000000000180000000000000000000000004000000002c204000008405480000000000000200000048d5200000000b0044000000000104410000000407100000000000000500000001902120000000120408000000020884800000000a1040000000000008000000030441000000000000380000000c110400000000000080000084324800000000046084800000000000100000628044000000094104810000000000000000006010d200
  | 7, 16 => 0x2418a4000000000000014000000000000000000000000600000422024000000000104410000000000003000000008410400000001082080000000320424000000042082800000000000400000000000120000000304410000000020882000002110c200000006022a400000018121080800000344210000000360022000000000108204000005500880000001082a9000000000084105000000002c20400001144548000000000240810000002816200000000010820a00000844348000000014071000000000000005
  | 7, 17 => 0x420aa40000000122108080000000420820000021016200000008698040000000840588000000302421000000000084102000000000000a0000048038800000000007082000000010d102000000000000000000000484100000108609000000036484200000002421a400000000000001c0000000000020000000040106000000010820e000001203880000001080b100000002100e20000000ca9084040000048008800000000000002000000000a104000000000000c000000000000000000000000480000210c0200
  | 7, 18 => 0x4202c400000000000002400000000708200000210022000000000000008000008445480000000000000480000211012020000000000008000000000001000000000000300000058c52000000000108204000000000001c0000108011000000000000007000008a10840000000842048000000108071000000000041104000004202c400000018121080000000000308200000000c81090000000108208000010d4308000000000000040000004884202000004222a404000000a3008000000000200830000000000007
  | 7, 19 => 0x2402a400000000021041c00001080710100000600c9200000000000000c00000000384100000000420810000000040106000006ca28400000000000001000000146a100000000640e2000000000000008000000000002000001086010000000000021020000000000008000000000001000000000000280000000121020000000190212000000e0588000000302421010000000000004000000001420800000000484000000000640848000046484200000004218040000000122108000000000000048000012095200
  | 7, 20 => 0x80000048058800000000000002000000000000200000421a8400000000000001000001080110000000000000070000000182208000000005840000000240510000000038c020000000421a84000000000000010000000000002000000000a102000008a81c400000000000001400000000508200000210c120000000ca908400000001a210800000002442101000001200e200000004218240000000000000100000000000048000000041104000000000000a00000000000000000024011000000015416200
  | 7, 21 => 0x10820400000004044080000000000000000000000009000000000000c00000004044080000024421000000000006104000000008220800000000284100000000030820000000012104000000001c20800000844348080000000000020000000000005000000000000c00000190388000000000608820000000000007000000000000c0000114210808000002c60100000000000a10200000000902040000000000018000003442100000000000000500000001822080000084404808000032a421000000000000005
  | 7, 22 => 0x80000181210800000021a011000000000000001000000010820a000000021041000000000000400000211152000000000190212000000032042400000000000300000000000030000000108204000001a210808000000020882000000000000000000001902120000019038800000000000002000000004010100000c09084000000084058800000032a42100000000688420000000002022040000000210414000000009082000000000000900000000822080000002038800000000042082000000000a102
  | 7, 23 => 0x910840000000002104140000108809010000000000006000000000000c00000003044100000000050820000000000005000000902c40000000000000000000108071010000000084102000004201c40000000000584000000302421000000000000005000000002c204000000a434800000002442100000000000e104000004201c4000000000000008000000060882000000000a104000000500440000000194508000000000000020000012105200000000008020c00000480388000000024421000000000000002
  | 7, 24 => 0x2ca28400000000032042400000000b08100000000c110400000091084000000000038400000000000003000000000000400000091804000000000210410000000020882000000000000600000001082040000012454800000000024081000002100e200000004221a400000000000000800000242410000000000841020000000000008000008400880000000000000200000000841020000000000008000000000001000000000508200000120c5200000000000000800000002104080000108011000000000000002
  | 7, 25 => 0xb004400000000000001400001086010000000210d4202000000d1084000000000000020000000007081000000000e104000000000000a000000a03880000001086a10000000000411040000009182400000000000002000000140a90000000048c020000000ca024400000018121080800000002008300000000000060000086980400000000203880000000000000280000000121040000000000008000000004841000001aa6a10000000000000040000009090400000000000002000000004208200000210c0200
  | 7, 26 => 0x1082040000000000020000000000004800000000e10000000000000080000084038800000000000003000000010d1020000000014204000008405480000000000000100000000c8109000000502c40000000844348000000000808810000006884200000000008020c0000084354800000010880900000000008410400000422184040000181210800000002c8690000000000c8109000004201c400000000000001800000240110000000000c8109000006c908400000000000001c000000024081000002110c200
  | 7, 27 => 0xe00000000384100000108809000000021016202000004201c40000000160088000000090601000000000000004000000001c20800000840588000000000000020000021109202000000910840400000001004180000000000020000000006104000000910840000000002104080000000420838000000040106000004201c4000000084058800000000000002000002100e200000000000000c00000002104080000108809010000000048102000000910840400000000284100000000000020000060484200
  | 7, 28 => 0x8220800000840548000000024011000000000006104000008c908400000008430080000001080b10000000000841040000000024200000000000002400000000000200000300d5200000000010820400000000000040000000000000000000040106000000b01c400000000000000000001088a900000002101620200000241aa4000000000300400000000000002000000008410500000000000000000048254800000002a0b10000000450842000000000108204000000021041c0000000000030000000040101
  | 7, 29 => 0x10820e00000002104140000000010800000000000008000002401c40000000122108000000000000028000036484200000004220240400000120088000000000000020000000012102000000008220800000000000100000000808810000000000000000004202c400000008440480800001086a1000000000006104000004200440000000000000000000000200830000000016102000004218240000001952108000000000640848000000000001000000008020c0000000050408000021a601000000000040106
  | 7, 30 => 0x2c2040000000028410000002c01100000000008410200000000000080000084058800000000007082000002101520000000000000100000000210420000002442100000000000610400000422024000000000210414000003442100000000001210400000000142080000000000018000000042081000000004010600000001082040000000304410000010864900000000640e20000000421a8400000001a2108000000108011000000021016202000000000000400000001004180000000868810000000000004
  | 7, 31 => 0x8020c00000000000180000000420838000000000005000000010820400000843008000000302421000000000084102000000008020c00000000000140000000000030000000048102000000000000c000000000001400000004208100000000000040000009090400000000021041c00000004208280000210d5200000000000001000000d80088000000024421000000021015200000000002420800000d8048800000000042082800002100e200000000000000000000122108000000024421000000000040106
  | 7, 32 => 0x21a20400000000384080000000420810000000000006000004202c404000000030040800000000908200000000c1104000004202c400000001221080000001080b10000000210d5200000000010820400000001044100000000808810000004816200000004222a4000000000048410000000000001000000480e200000004201c40000000480088000000000000020000000000007000000020220400000004304000000302421000000000000009000000000000a00000002104080000000000038000000000004
  | 7, 33 => 0x10820400000843008000000000240810000000084107000008c90840400001812108000000000000038000000084104000000002c204000008405880000000000000200000000121040000000014208000001212080000000000a081000002110d20000000421aa40400000003204240000000420840000021016200000000000001200000002104080000108011000000000006104000004210240000000001004180000024421000000000000004000006a804400000001205880000000000000200000300d5200
  | 7, 34 => 0x1c20400000122108000000000420838000000000008000000d10840000000843548000000000420828000000016102000000001c208000000000001800000004208100000604842000000000000000000000e43480000000004208280000000000020000000108204000000005440000001086a9000000000040106000000000000800000000000140000000000028000006884200000006ca2840000000002104080000000000048000000000004000000010820400000003044100000024601000000060484202
  | 7, 35 => 0xca90840000000c04548000000000000048000036484202000000000001200000000384000000108071000000000040101000006a82c4000000000100418000030242100000002100e200000000d10840400000840088000000000000028000000012102000004201c40000000843048000000000070820000000000004000004202a40000000c005880000001088090000000000c810900000001082040000000000014000010886100000006048420000000091a8400000001a21080000000000000480000210c0200
  | 7, 36 => 0xb08000000065142000000000000002000000000001000000344210000000000841020000000000000000000000001800003024210000000000c8109000004201c4040000000000018000000000003800000540e200000008a10840000000840088000000000200830000000084105000000010820400000000484080000108869000000021016200
  | 8, 0 => 0x4000000000000800000000000200000000000040000000000004000000000000000000002a880000000000e100000000001420000000000000100000000000000000000000002000000000c20000000000000240000000000010000000041104000000021a200000000021040000000000000300000000d510000000002022000000000000008000000000004800000000e100000000000001200000000484080000000420800000000084100000000000c20000000004304000000000000020000000000004
  | 8, 1 => 0xc200000000000001400000004a8800000000114100000000010820400000000000080000000050800000000000007000000010820000000000000040000000808800000000000002000000000000000000000384000000000000020000000000004000000008220000000000584000000000208820000000000004000000000000400000000484080000000000030000000012100000000000000400000000000180000000070800000000016100000000001c20000000000384100000000808810000000000009
  | 8, 2 => 0x800000004044080000000000020000000000004000000002c200000000000001000000008088100000000d41000000000004200000000000001800000000000200000000c1100000000000000800000000000240000000000020000000000006000000000000c000000005440000000006008000000000161000000000014208000000000001c0000000420800000000000004000000009020000000000484100000000000038000000000002000000001c208000000000001800000008a8800000000016102
  | 8, 3 => 0x2420000000000000100000000000030000000000006000000000000400000003044100000000000010000000016100000000002a20000000003044100000000050800000000000008000000000000800000000484000000000000000000000000005000000009020400000000184000000000000010000000000002000000019220000000000000100000000000000000000002100000000000000c000000000001c0000000050810000000000005000000010820000000000484000000000050800000000000004
  | 8, 4 => 0x182208000000000001000000000b08000000000d5100000000000000400000004544000000000070800000000084104000000000000800000000000100000000000010000000109100000000020a20000000000000180000000000020000000000007000000000000400000000000080000000000030000000000002000000019220000000001204000000000000020000000000007000000000000a00000003544000000000090800000000015100000000000000a00000000384000000000000020000000012100
  | 8, 5 => 0x108208000000012040000000000000200000000000000000000000008000000000000800000000508000000000000040000000000012000000000002000000000b08000000000000020000000004200000000020440000000004088000000000000070000000000008000000004840000000000000000000000841000000000000008000000003841000000000b08100000000121040000000000000000000000000000000000000200000000c1104000000002c20000000000484000000000000020000000000004
  | 8, 6 => 0x24200000000000001c00000004208000000000d5100000000000000a00000001204000000000000010000000006102000000000000a00000001544000000000420800000000000004000000000000800000003244000000000000000000000000006000000018020000000000000080000000000030000000000002000000000000800000000000100000000420810000000048100000000001c20000000000000080000000600800000000000007000000001420000000002104100000000000030000000000000
  | 8, 7 => 0x400000004344000000000000020000000016100000000000c20800000000284000000000608820000000000004000000001c20000000000000100000000030810000000000001000000000000c000000000001000000000000200000000c1104000000001c2000000000000010000000020882000000000a102000000001c2000000000304400000000042081000000000000000000002022000000000028408000000000001000000000a104000000000000800000000184000000000860800000000006100
  | 8, 8 => 0xc2080000000404408000000003082000000000e1000000000000000000000000002400000000000200000000c11040000000024200000000043440000000004208200000000c010000000000000080000000210408000000000000000000009510000000000000040000000000024000000000002000000010c100000000000000800000000000080000000420820000000000009000000001420800000000000100000000070810000000084100000000022820000000000084000000000000028000000000007
  | 8, 9 => 0x1c20000000000544000000000000020000000000006000000018020000000000000100000000420820000000048102000000000000a000000000001000000000000000000000000040000000090200000000000000800000000000200000000c9100000000001420000000003504000000000000000000000000006000000000000a00000003044000000000010800000000016102000000000000400000000000080000000000000000000002100000000002c20400000002104000000000000010000000000004
  | 8, 10 => 0x1200000000584080000000000048000000000004000000010820000000004144000000000090810000000000007000000000000800000004344000000000000020000000012100000000018020000000002104080000000000030000000000006000000000000400000000000100000000420800000000012100000000000000400000000000100000000000010000000015100000000000000800000000484100000000090800000000000004000000000000800000000000100000000000020000000000006
  | 8, 11 => 0x1c0000000240800000000000002000000000000c0000000018410000000007081000000000e1000000000000004000000000002400000004088000000000121000000000024200000000000002400000000b0800000000000002000000000c20800000000000100000000000010000000016100000000001c20000000000000100000000000010000000000009000000002420800000000484100000000070810000000000007000000000000400000000000100000000070800000000105100
  | 8, 12 => 0xc000000000001c00000000000100000000481000000000000004000000000000800000000508100000000d5100000000000000a00000000284000000000010800000000084100000000002c20000000000000100000000000048000000002100000000000000000000000184100000000000030000000000009000000000000000000000000180000000090800000000000004000000000000e000000030040000000006008000000000161000000000000008000000045440000000002408000000000c0100
  | 8, 13 => 0x10820000000000000100000000000020000000000009000000000000c000000000001000000008a88000000000000070000000228200000000000001000000004208100000000000020000000024200000000000001000000000000100000000000040000000108204000000003841000000000000480000000d4100000000000000400000000000080000000000020000000012104000000000000800000000000140000000070800000000012102000000000000e000000000001c0000000090800000000012104
  | 8, 14 => 0x108200000000000001000000000a8800000000006100000000008220800000001044100000000000048000000000004000000001420800000003244000000000000048000000000009000000000000000000000000200000000000010000000000001000000000420000000000084000000000000048000000000004000000001c204000000000001800000000b08100000000c0100000000002c2000000000008400000000020882000000000e102000000002c20000000000000080000000000000000000048100
  | 8, 15 => 0x22820000000000584000000000000020000000000006000000000001200000000000080000000000030000000012102000000002c200000000005840000000000000100000000c1100000000000000c000000000001c00000000b080000000000e10000000001082000000000028410000000005082000000000610000000002022000000000000010000000000004800000000000500000000000120000000000010000000000002000000010c10000000000aa20000000000000140000000868800000000012100
  | 8, 16 => 0x1c208000000043440800000000708200000000481000000000000004000000002841000000000000000000000000040000000004200000000000001000000000000200000000d4100000000018220000000000484080000000000000000000048102000000000000e000000000000800000000000100000000411040000000000008000000030040000000000000480000000000090000000180200000000012040000000000b0800000000002100000000000000000000004044080000000240800000000002100
  | 8, 17 => 0x400000000000080000000070800000000000000000000000420000000000000080000000000010000000002100000000002420000000000000140000000808810000000000007000000001c20400000000000080000000070800000000012100000000001c20000000000000140000000000020000000115100000000000001200000000000240000000000048000000000001000000002c20000000000000100000000000028000000084102000000009020400000002104000000000000010000000012100
  | 8, 18 => 0xc010000000000000040000000350400000000042080000000000e104000000000000c00000003004000000000000048000000012100
  | 9, 0 => 0x10000000000000000000000000000000000000080000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000004000000000000400000000000100000000000020000000000000000000000000000000000000100000000000020000000000004
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 4 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 5 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 6 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 7 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 8 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 9 => checkCutEntry dom_95 roots_95 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 70 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 70 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_400 : ∀ i, 400 ≤ i → i < 415 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 400 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 415 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split z6_256 (range_split z6_272 z6_288))) (range_split (range_split z6_304 (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 z6_400)))))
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
private theorem z7_512 : ∀ i, 512 ≤ i → i < 514 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 512 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 514 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))))))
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
private theorem z8_224 : ∀ i, 224 ≤ i → i < 226 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 224 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 226 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 26 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 26 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366920608351174972286232374018048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [2, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_100093__k11_aux

theorem PEqualNP.Outside.V_meta_100093__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351174972286232374018048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920608351174972286232374018048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_100093__k11_aux.upper, PEqualNP.Outside.V_meta_100093__k11_aux.lower⟩
