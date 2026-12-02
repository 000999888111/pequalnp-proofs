import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130524__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0xbbbb8888bbbb8888bbbb8888bbbb8888bbbb8888bbbb8888bbbb8888bbbb8888
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_50 : Nat := 0x5000500050005
def goal_50 : Nat := 0x3333cccc333300003333cccc333300003333cccc333300003333cccc33330000
def roots_50 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xafafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0afafa0a0
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xababa8a8ababa8a8ababa8a8ababa8a8ababa8a8ababa8a8ababa8a8ababa8a8
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x3333ccccbbbb88883333ccccbbbb88883333ccccbbbb88883333ccccbbbb8888
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0fa0a0afafa0a00f0fa0a0afafa0a00f0fa0a0afafa0a00f0fa0a0afafa0a0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x303cccc030300000303cccc030300000303cccc030300000303cccc03030000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x303ececababa8a80303ececababa8a80303ececababa8a80303ececababa8a8
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x303fcccff03fc000303fcccff03fc000303fcccff03fc000303fcccff03fc00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x303fcecffabfca80303fcecffabfca80303fcecffabfca80303fcecffabfca8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(0, 16), (1, 3), (1, 17), (2, 3), (18, 16), (18, 19)]
def r1sG : List Nat := [0, 1, 1, 2, 18, 18]
def r2sG : List Nat := [16, 3, 17, 3, 16, 19]
def mpG : Nat := 0x3f
def pool6G : List Nat := [19868821753872]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000c000ca000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e06
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35aae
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 4 := S_19.noCircuit

namespace S_50
def pairsG : List (Nat × Nat) := [(0, 16), (2, 34), (18, 16), (32, 34), (32, 48), (50, 34), (50, 48)]
def r1sG : List Nat := [0, 2, 18, 32, 32, 50, 50]
def r2sG : List Nat := [16, 34, 16, 34, 48, 34, 48]
def mpG : Nat := 0x7f
def pool6G : List Nat := [55191169667088]
def xsM : List Nat := roots_50.map (· &&& dom_50)
def goalM : Nat := goal_50 &&& dom_50
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xc9888fdd
  | 3, 0 => 0xf523b4c6cfe3b105c0eca5b5a7e781e89d91fdab639ee085
  | 4, 0 => 0x639ee085
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000000000001400140002800000029000100010001a000a0000000100010001000128000000280004000400040000
  | 0, 1 => 0x4000400000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x128371231263325331433123
  | 4, 0, 0 => 0x3123
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 51 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf81cd99f19b264
  | 0, 1 => 0x60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe15555f4aaaaa
  | 0, 1 => 0x2a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_50 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_50 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_50 goalM u ys) : RunD dom_50 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_50 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_50 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_50 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_50 roots_50 goal_50 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_50 goal_50 := by
    have h0 : isConstB dom_50 goal_50 = false := by decide +kernel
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

end S_50

theorem low_50 : Lower dom_50 roots_50 goal_50 5 := S_50.noCircuit

def isoMv_21 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19

theorem low_23 : Lower dom_23 roots_23 goal_23 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc, 1, 3)] (by decide +kernel) (by decide +kernel) low_21

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 16), (1, 3), (1, 17), (2, 3), (2, 34), (18, 16), (18, 19), (51, 19), (32, 34), (32, 48), (33, 35), (33, 49), (50, 34), (51, 35), (50, 48), (51, 49)]
def r1sG : List Nat := [0, 1, 1, 2, 2, 18, 18, 51, 32, 32, 33, 33, 50, 51, 50, 51]
def r2sG : List Nat := [16, 3, 17, 3, 34, 16, 19, 19, 34, 48, 35, 49, 34, 35, 48, 49]
def mpG : Nat := 0xffff
def pool6G : List Nat := [56294993039376]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 15
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe48ad369e2dc9c9cd9ab9915d6f10ce6d619b687b6e75c009bf8988379940d0f750fbbe1621d603f41107ce13cc60ec62724ebdc1e5c48f3188a1269
  | 5, 0 => 0xe49a92e5cc3cd03a9e9958d1614609e04b5405dd4ae3d7b6459eb59a4213af5926366b0809277e36003c0f3a
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00030003a000a000a000af0000000f00000000000050005f000f000a000af000f00000000c000c000c000c0000f0000000f
  | 0, 1 => 0xc000c00080008f000c000f000cc0000000c0000c000c00000000b000b000b000b300030003000300000000f000f00000000c000c
  | 0, 2 => 0xf000f000c000cf000f000f0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x980941142f4139a641156a42b0ca4119404394ca40b0c04188aa41142b4299494284c84394264114244188204
  | 5, 0, 0 => 0x4445099405099280114ca40142c3208a1699602284ca2284c05008260209c50994450994a0188a14
  | 6, 0, 0 => 0x114264
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff87ac86f0e00079ff86ff80f0f80f1f
  | 0, 1 => 0xf080f0f8f0e0f080af870f07007f0078
  | 0, 2 => 0xfff8ffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff35accecae50021ffdeff1035da351a
  | 0, 1 => 0x35daffff00c03510eeefca2500ef00ca
  | 0, 2 => 0xffdafff5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 20
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf6bfc997f15dcd35c5df4773ba449fb0b18ccb36afd44010a2b3334a983bd00a7b86ee16752aceaf5ae8811959bdf02d587818bd4de376ad3bb6269237bc6cf029c5ac2a115b5682109027bc0d0f8b7c
  | 5, 0 => 0xdc4a32a1d90fca06a20b34f19e4f78d69c3a66817edf20c877ee626857b2db942e5ade2929c5ac2a2368236318e3986409463f30
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1000210006100000008010000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xae8084a0a118408
  | 5, 0 => 0x2482412490
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 1 => checkCutEntry dom_19 roots_19 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 16), (1, 5), (1, 17), (4, 5), (20, 16), (20, 21), (53, 21), (32, 48), (33, 37), (33, 49), (36, 37), (53, 37), (52, 48), (53, 49)]
def r1sG : List Nat := [0, 1, 1, 4, 20, 20, 53, 32, 33, 33, 36, 53, 52, 53]
def r2sG : List Nat := [16, 5, 17, 5, 16, 21, 21, 48, 37, 49, 37, 37, 48, 49]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 21
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcf406b4e8857f17e530e78d4
  | 4, 0 => 0xfbba17ddee0eeeade778cd88e593b895e52bd1c4e18823ecd6ebbf24d6b593fad0ea876fcf1e7bb9c5d3f559c3d1acaebf9d1296aa9ccb7fa00820199f9ae12e9f1a1b899f0353f59736108a8fb3988189e5cddf887918bb7a4bc2d077ec0a57701ec6ec63aac002614fedcf5bdd7c9751fd62b05103108550a540c0447c45c4442b869140f5afb83fdbe7603bcf05102c9735772b92d55b2ae61912296782a022d1617b16a4cebd14b2f2c31381a60711b997b00c431b6202503902
  | 5, 0 => 0xe28df28bdd81e049d6ebbf24c05d790ba7355e989f0353f59c09c6a78c308bbb8ae29d8277ec0a576f7e33ba63aac002531db19e4e565e094b506e3343ca2f9142547b26327f83aa218c661015d5e5000617c059
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc0000000000000003300000033cc0044004400473000000330000c000c000c000c33000000030000880088008800883000300030003
  | 0, 1 => 0x88008800000002000200020002000000000c000c330033000000008c008c008c008f3003300110011c000c0000000011001100110011
  | 0, 2 => 0xcc00c000cc00c30000000300000cc008800cc008a2000000220000c800c800c800cb3003300030003800080000000000000000220022
  | 0, 3 => 0xc0008000c0008000000003300004c004c004c004d000100010001088008000880083300330000003300000000cc00ce2002200200020
  | 0, 4 => 0x33003300330000cc00cc00c000c33003300220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20c131440cc20403
  | 4, 0, 0 => 0x317581410904043150d443044ce44840c14103391410305040c13c641070c8430420041033ce410304d43042c042840c8410324841c30464
  | 4, 0, 1 => 0x3040db468304643040c8410321943040cb41013c0430338646840c1430304640c119943040ce4107040410339941033c8430458e43040d84
  | 4, 0, 2 => 0x30100641070ce430438043047c140c904645c70c14304040410305e410324e410101942840c14303206448404043040dd43040dc4
  | 5, 0, 0 => 0xc103210c1035815315103054c1130c1500c0c119223040c1500c10339003040c1484c1030540103059480c103054c10304653040c1014c5c40c153040c1514010304f4
  | 5, 0, 1 => 0xc10304850041c3050030404040040c9050c10304e5
  | 6, 0, 0 => 0x3040c14
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe10078ff3e7870f1e3840ad18387
  | 0, 1 => 0xad0284000e3fc0af1fff9f1014b9
  | 0, 2 => 0xf1e3870edda840fdfbfc7a100006
  | 0, 3 => 0xe1c00305efd438a103fcf00feb40
  | 0, 4 => 0x3ff0ffe3fc6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xca00d0aca472f535ab295bdbb295
  | 0, 1 => 0xbc00d6a01abf80fffff913401091
  | 0, 2 => 0xfffc060fffe264bdbbf95340006e
  | 0, 3 => 0x35a8075ca54000bdbbf8a01fef6a
  | 0, 4 => 0x3ff5ffabfee
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 35 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 35 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 35 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 35 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 18
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf8c895d7f66b4e06ed66e698e7ce3358dd81e049c0632a3bc05d790bb3399fb69c7b160e6e3fb4f3600260f05efc6cf7531db19e4b506e332f79f1962aba6c681c0a27130617c059
  | 5, 0 => 0xefae9e0cc718bdfca9f456be34e74be6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

theorem low_54 : Lower dom_54 roots_54 goal_54 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50005000500050, 16, 20)] (by decide +kernel) (by decide +kernel) low_50

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 16), (1, 3), (1, 5), (1, 17), (2, 3), (2, 34), (4, 5), (6, 7), (6, 38), (18, 16), (20, 16), (18, 19), (51, 19), (20, 21), (53, 21), (22, 23), (55, 23), (32, 34), (32, 48), (33, 35), (33, 37), (33, 49), (50, 34), (51, 35), (36, 37), (36, 38), (53, 37), (54, 38), (55, 39), (50, 48), (52, 48), (51, 49), (53, 49)]
def r1sG : List Nat := [0, 1, 1, 1, 2, 2, 4, 6, 6, 18, 20, 18, 51, 20, 53, 22, 55, 32, 32, 33, 33, 33, 50, 51, 36, 36, 53, 54, 55, 50, 52, 51, 53]
def r2sG : List Nat := [16, 3, 5, 17, 3, 34, 5, 7, 38, 16, 16, 19, 19, 21, 21, 23, 23, 34, 48, 35, 37, 49, 34, 35, 37, 38, 37, 38, 39, 48, 48, 49, 49]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [60710286528528]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 137
  | 5 => 740
  | 6 => 1159
  | 7 => 324
  | 8 => 23
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6b9f98416774966a676df1d760ff3c2c5db090785bf93f6b5ad9a79f59b5fb465915b1f7567bd62f55d4b16453f40bc351ae78a850929914500adb2e4f8e12964d2be07b4c3688654a973ae64706e9d146fce48a458c2c36456b06fc44419f444379a23a4105fce4408325493d4c07c23b6b63063b07077e33d8a337339400bf2f1539ae2e7558442d029aa22ae504132a619b7729a4ff5b297b0bee28a81d56280769c62361ef2121b7939c1fcd40491d389d551cd6c3581a7e39381a036a1318c246131872032f133a4964113217c50e3a2e290da783a50d3782930a177a65095638b106fe606203f1b5d6038cc7940362bb490299564a027706d601e96bf4
  | 4, 1 => 0xe7312c3ae28cbbb4e26a9214dfe92232dfc61f91dcfc933bdc1f9f5cdb66be53d84a49e2d7b80b8cd74096f4d5cf225dd5c0a513d34ec796d2ddd0d8d1ee3556d1dcbf88d17c7608cbeed6dfc8217f76c39c5b17c005c030beceafc3bb7920f3ba07d3f9b66befc4b646ce5cb52d23e1b4b3eb0fafa52394add01417a989dd1aa93f1b96a3f49fe8a115dab0a07284769d7c07859bd54e6d9b5c926599347fb597ccbf02968605559577858294d0096593856284932ccc9f8d69c17f8b3992d989ca807588b15c3e80ec3928801c7eb97fa7e28d7d9379647c9e94307af526ff7a7a2ba079811355776d820d773dd12174c4da7874896ad373826bff710e7899
  | 4, 2 => 0xfb0f0cb3fa7e6bd7f8f73745f86de729f6fb2987f39d8e40ec9ac0bbebe8ce67e748bd08
  | 5, 0 => 0x176354e31749213e16f192a5169cdf5b166f716d15deb48015dda0e115c9d29b1595324f1551f2b61514056714c9e1ca14759a83141a941d141626df13714d151351ee2a12aeeaa1120fc3311195218d117896c9113028370fc825700f9d98e20f2ddde60e98fcd40e48fe4f0e483a6e0d3d09c00c8522bd0c4f03860bd6a9db0bab5e2f0ae7d5260abaa2b90a81dfec0a7cab1e097a8ddd09347cd208b7d81e082406460812d60307e9f36a075006ee074ab3c406b0cccc065968e7061e86e9060e746e0606bac305013c6f04e9fe4404a7ff9b0487cade044bafd904269ed103d9193203ba4fdb026e4ade020c25910075949200434a500042f5830035fbe5
  | 5, 1 => 0x2e597cc72d8e00362d7bb1612d6ea8cb2c8f848f2c5daaf22c5565c62b975ef12b4c755c2b4b4d792abef0842aaa594429c9548729bad65f297aed282923d25828e72ceb2889ca1727828969268323d326624df3263ccb26258f54ec253caaf7253b8b2524db182d24d4b7332302738b22cfdfdc2228557521d73da021c3b54a21c02ecc214f8053212ff40c2039b84d1feb96651f7244951efd4e951eb098041e653d821e463aae1dcc26681da159df1d758e7b1d1041551cbf92171cb85d7b1c82b8d61c504eb11beccf241bbe6de01b97dd561afed2761addf3dc1acfa5c91a43be981a2c3f9b1a23f8c719715964195f681f193c4fc7192ab80818c88e02
  | 5, 2 => 0x4522337844a42bdf4492cb00448ab18044759e8b445daeb743c34ee94311609642f873ea42998c5541f790de411569e840b6d1f840205d033faaf0783f0c3ea53e8319293e4624383d9286c63d1173f63d0edb103cb83de73c97e7893c1f995d3c1b3a1d3bdb8ccf3a1e0f1139e1485c39b9a9d039a05bc2398e09f839419440393e784a38fe54a738ac69de385fcc783843a148381b07de37f0891237291c4d36ef1424368dfa69364a669e36111df2360cfc0235feca4435c733cc34dc8a28348aaac5332a316d331f4a1232ffd2d832da3fd73220aac031ac13da3199c02c3178d95c31288522311dc2d03100224f30274ddc2fb3cfc12f78a8d32f157767
  | 5, 3 => 0x58af157158810179587d6b0757c8f46d57c79fe757b23f955718befd56c082b15617879955deb6ab55a6015b55918f3255714dee554eba69553157d1552684c15511519854d4e71354ac844054960026547f7157541860ef53f446a653900a9d5368265f5289307152486614518c533e51774bcc51223d8051064391507fd9ca4f43c0e24f1378664eecc3914ebb4f414e618d684e265b154d18e7c04d12006e4d112e154cc8bf834c5c21c74be6259b4bb272ed4b9acbdb4b18e3344ae9179a4ac68ad54a9750ee4a973ae649c150fd4978be3048e90ce848daa8a348c8aec1488a7201485b2519474d68d547379952460226e145e964b645e803b7453857c8
  | 5, 4 => 0x74430d5073e94b6673865065735fd9187262210b7255c0cb7142a20570c549b1707521747025802c6fda7e096fa7ccdd6f472dcc6f1db67a6eb3daf96e95798b6e8cfcbb6e8999fa6dafc08a6be992856bb605c86ae3fb4369c11b4f697e0d496968d01569481011694116786932c8c768f07cf568ce289c68ad611167d6ab4a677079be675646196747c50d671d4b44667b5bb564fa812964cbce4b648f1a7663bd791e634b6268630b6fa662e2baf562b17934628d28ec618613b6607bccb660330561602705125fefc5c85fde6b6b5f8d2e025f7b4cf55ee2584f5ec1bb0d5e9059c85e5fd4de5e1c9f3c5da752ad5d79e4bf5bc326f659b95df358f776bd
  | 5, 5 => 0x86ddf66486b3b89b86415a7b8559e84984e84a728451a506841be74883e286b183676e8d8349165b82e6002182d2e4988258eeba82455c528209d286815c6c6180aacf14805a7b7d800e35d77fc8c2187fb6dd307eb5f0f87eb04b857e63bc087e51b3957e36a1b87d65a20a7ce5968a7cb1a6217ca3d8ae7c7b10797c08d8d47bd5bb337bc658347b9df5617b52cd807b2d68637b1038477afdd63e7ab5a8fd7a9a3c1b79d197a0798b189c794fdb1a793df1237930f733792b1e127913663979099e0a789b0aec780a95a177c9625077a0a8977753ea3777476e7e76f0c43976ab2e2f7635320376352414762d7d5575b6a65d758f1cc274809d4e7445012a
  | 5, 6 => 0x9f821d249f2dfd1d9ef815869e9219b89e7cbe399e378dbc9e2ef1919d582bfd9c9c02849c9359289c1bc4ea9bb6f7929ba073789a9da9059a968b919a57f9a699b1df52994ae0e69914514998cab9a698961f22981a91f5978a4d1c976692959680030a963a767c96389eed95f736e395856fe394c4c40293e4de3492ad0017929403a89263bd3491f38aec91d56c6491214b9f90efdd6090ca1d3e8fb0f83b8f7358cf8f2fb7938e61eadf8e28f00a8e0ebc658daf5c9f8d9ac07c8ced78698ce791878cd0b5bc8c59c3028c44decc8a9b32468a3d3da08a1fd20a89bf1471896bed708912ba238899b2d0882ab3a4880df2648805b7b987ebbd6087d917d7
  | 5, 7 => 0xb49c3f51b43c02efb3fe0b54b3bacc56b3ba7789b351785cb34b3423b33744b7b31fe626b2fd94f1b27cb9bfb1cdc94fb1a5667cafb7d463af15a6e6af0e8b94ae22138daddfa81aad7ab919ad6038f2ad184f61acf18a8cab998dc8aa7fe79aaa55e9caaa55d5baaa537f39a9f5b7aea9b27c40a8bd35c1a8b28696a8908708a825a9cda80af308a78ee8a2a6e93d31a6d907e7a65b5498a5e1ef24a4fb404ea4433342a437040aa3de7348a39549cfa349d8bfa2a57650a25d2f5ea2527ac3a23eadb3a23d8ddfa2247a0ea1e908cda176c742a119c65ba0c816e0a0b04f57a0963636a07c89bda02f6244a024146da01542d09ffb0f2b9fde292a9fb53ac5
  | 5, 8 => 0xca6e2377ca146161c9e41abdc9dd57eac9301ed4c91af37ac851b51ec8236a94c73dc71cc6f74e7bc6d37577c6a6abe6c6376606c61f6e3ec614b691c609914fc5fa82ecc56e2f5ac491ef0ec45cb148c2d115bfc2a868b3c298c184c2924463c1ad00c6c19a1f1bc1158a25c0ff1601c060a7dac0486475bf9ae75bbeea9f05bec9719ebe6c0ba7be51e1d0be45b0b1bdf6c91dbd9bf453bd96f693bd51becdbd3be6b4bc5b684cbc258ab3bc12f9babbd068c8bb75a5f5bb6f7dc4bb4f747cbaf3beb8ba602fbdb9500cadb94ff640b91465a3b843f3a2b81f81a1b79c4ecfb74430beb73f4de8b6c61f8bb6aec94db69cca10b5f9ecbfb59fecddb57f83b4
  | 5, 9 => 0xdd95f0c8dd4bb655dcc0c794dcbe20d9dc2ecd82dbf1d182dbefbe77dbec1a76dba5a10cdb76c076da2dd552da242468d9d8f81bd9d2e930d99cbaead91c54bbd87cf209d8774461d7fa50b2d74d9ff0d74096f4d7225bbad71ef1a0d715711bd70f606cd6cf87fbd6c1b316d69da751d683fad8d636d35fd5e59a45d59fd77bd4eb67aed4ac1b7ed4998ad3d48ab1aad409c082d3643654d34f521ed2baed85d2b06703d2a168bcd254f4cdd22d43d3d216c1dad1d13639d0d01db9d060ff64d05f6ac1cfbbcf90cf1697ceced32d8fce8059c3ce06d4edcda074b5cd943504cd6e03b0cd274003cc2b602ccbcf59c8cb8e5bc7cb589dd6cad8985dca97292e
  | 5, 10 => 0xf4a42280f4657b0df40d6155f346058ef211a203f20f4972f1605d1cf15df28bf11d7fd9f06a133af05eb4fdefc7a913ef838717ef7780d6ef530ed5ef0599f4ef0288b0eee6ac6beee0fb76eec9c8b3eebcc07aee5fbf93ede25681edac97ebecfb0270ebcfcc85eadcd230eab52d73eaa3b06cea544c11ea26f389ea04857fe9e65aa5e952a53ee9346f65e8513050e81a157ae7f52a28e7eeb821e7cc954be7752d6ee739d596e6f204c1e6d2cf4ae69fe62be67754dee63ea654e55337a0e54f2ba2e500e094e4fa60a9e4a30fefe477a455e1a35caae0f45166e0ea218ae05120f8e0342285dfbf5babdf9710fcdf826e97dee9b704de52ba61de4ebcce
  | 5, 11 => 0xff3db97bff312660ff237debfef028e8fe8c053afe5944b6fe481222fe43b7c6fe4281fafe3f1111fe2de476fe2adbaffdbf9f96fc6c0d04fbbe5e61fba6b2a3fb8f1903fb7c22cbfaed1d8cfacebdabfaa55cc1fa802641fa55a775fa2a5978fa076a39fa04a2f3f9f4f7eef9ac5ea6f8bc2da9f8474e5df801cb53f73bb0e6f6881374f6201a38f6125b14f58fedd6
  | 6, 0 => 0xfdfbfd30fb03c9b0f7964290f663cfe0f60a4d10f1ac25d0e952c270e1a135d0e0e3cfd0e0315ab0de625890d8586aa0d6de2560d49c5820ce325ef0c8ccfdc0c52a1540c0b10c60b6366ed0b3c85d10afb9ab90a5f701309e8dd4d09840323093d78f9085d54140845f013083495b607b64b0307b10f010790ff9c073b86e90719d3fa070da8d306d081a106cb37df06b4daa40639c0760625d84e058ea7e60536c5c3051c921e04bbf4cb04b4d61803d692da03a1b719033abe2902f39b3e02d38adc02b4c9e202b28bc702a36f8502894b1c028316990267e20a024021a30188521001733b760138de81010370c600fd529700fc204400d1709f0093e0a1
  | 6, 1 => 0x1fe13c101fd0fdd71fa9edd51f3d119a1e7cf6c31e37fce31df32a5a1d57a5c21cfc4fc41cf088851ce7e8bb1cb2f15d1c497f741c46cc271c41ce671ae3feaa1ae17c581ad062871a46a9e719f681aa1966ede9191e146f191c954218c88e02183a90251816d9c117face1417ea05341728f8531721a7d116eecb76169c3f97167c7240158e7f771517936a14d60b1614aae80714a4c49314655b791464d753137fcc75137a3b15134ed13e1331619b1311a6fa12a4bac912a3f5031296e294128b312f1249c6e811d2ec6e11d05d1d11a9815111a9267b1127919310f1d9f410d7a64f10c6c47c10c257b210aca41e1093e5501040c136103d2b7a0ffabc5e
  | 6, 2 => 0x2e91394b2e297cdd2dbca9002d6b83d12d3cf34a2d2b31972cbe81932c7c9cd62c5a174f2c3f0cd82c31b47c2bbd0ca52ba428fd2b5eb6ea2b2b00ec2a7a319c2a613c952a48871629ff020229d0300429c4b64e29aa82a9288ef291285fc55b28174bb7280a2b5727f4cbf127f3be9527b801ee278e8b762730c64726f07dea26aa694a269b1308262538e425e043e425df3cc0258cc9872571b4e224e7f7a024b4692324af711e249a29d4246101f723d07d5c235805f52352f7d62326254b230c78d22307891c22dbc14a22bf515922b25769228afe4021bdf360219e42f521439958212208cd20d976f920956898208938622083a83a1ff9f7301fe6b5b1
  | 6, 3 => 0x3b5648743b3ad8373b06b7d43b05b7893aff7c4b3ac496573a9ca9563a2cd1e83a2728723a177d6d39fa50f839cd5e3039b45b9239a46209398853b53950343738c2aa6838be8a43389c43b5389af2723883cfef37fa4c6c37cf8283379f8a16379e153f379323e637855671374c65fc37323257372c2e66372bf1913727c9dd36fd3f8036a1adbc368dfa69366ed89f364a669e3629c27236029cd735db233835c733cc35b27355357f4e5f3571ae17356a32e5355dd7c334d9ae4a349d8697349cc1f03420cbf6341cf894341a53c53356f35232c7244e3221b3183216799e31a73326318595173142d1e93128538f311a444730efdd1b30a7eb2f2f250e2f
  | 6, 4 => 0x47383e2846eb685146c4ed4e46a001fc46998ff5466fd5244648b6604630f9ed462e82bb461cad2b453a8508453857c845223378451c04c144b2de0843fa037643af631b43a5387d43910b5e437553714358089143034f5e4287af7d420c8e5b41f2bad041e921ab41839c7b40fbfabc40832250406e0ea34057a7ab404fab7f4024898f3fcbd3423fc8f4323fb5d8a93f94f95e3f46036a3efbf8cc3ef5a9fa3ee8828b3edb76553e7b0acb3e6ed2d73e6a337f3e59069f3e4d612e3e4624383e3823683e1a537e3ded5dcd3dd209733d8db0b83cf994a23c8e92833c40c89c3c2972c33c2171963c09048b3bd9b31c3bbf7f773b973c6f3b6ddb433b6b9f68
  | 6, 5 => 0x535d14a6534efa54531052e152b83929529df5e05246f9235201ee0351f63a59518c533e5152adb6514153595139d39b512503d8511048d8510aa6c850f3509f50f0732350b6276f508ece4650525975502f504c5024a2fb4ff58a034fec8de84f7971a54f74c6f94f729bc84f25d8d34f14f9584f098cd14ebb82534e4969fe4e181c254dfc22b04de1ef0b4d79b3d74d146e994cfe128c4cbff9c04c991b384bed4f5d4bc00de94ba5da444b5072694ab359a94a938cd34a12513549e7c03049a574a3499f8f20499d135c494dec4049369afb490679a249037d5a48f0cec848af5d53488a720147fe1e6f47fa51b047df473947d12aa4476c3cb347685976
  | 6, 6 => 0x6554c3f1652ffe6c6491ca6f648ad8476476d770645bf5f163def33e63c41a1b637a109f62e99f1f62cb243d628e47cb6283f1066277442e626527af6234b6a46212cff6615568a7607bccb6602887c1601e2a465ff7477c5fa94c655f214d135ee0d3b95e9ec8ac5e5c605d5e1d9f875da6b2e95d36dd0e5cf2e9f65cee8f9a5cd779de5b8e33115b289d5a5b0e69b55a8a3fc75a71775f5a630e245a3bd4ed5a13cce35998bc7b598100db5979957f59503495591e1008591c232b58d42e5258a92b8457b8a3295777e70b5750106956ea33255699af97563e51f1562535af55b7b7ce55889b575558d2bb55557d3b5540561854bd32e8539899495394467c
  | 6, 7 => 0x74a3bff974898c54739521d3733c27ce7321b73a72c56bf172b7ae1a72593475723a450871fcc5fe714b0aa17122a7ce710c837e6f8fc4d06f8af1856f6a38ad6efe31e76ee0844a6e98fec86e913a6e6e72fd446e5fbb9a6e5dadd46dde2ab66d6cc1456d2caee96ce9b0126ce64ac26cb2db936ca91ed76c8104156c49f43e6c21b6ea6bb9e4706b2551fe6af9db5a6af7d4b269c9c4ab69b9ce0969935443697512a36955404c69428e056909d0f968ce956968c866b268b32052682929f767d0cec267be0671674918cc67302e556721b5626715fab067046a8266ebaf6266db712966795c2865e4eebc65dda23c65b9d90b6575d845655f3076655ba4a0
  | 6, 8 => 0x800f81297ff327847fcd1dba7f9da1597f9023447f5605327ee490217eb6d59c7e88cb217e7381b17e6c312f7e5bb52f7e41818a7e3ac4a57e36a1b87e1d1c697dac210e7da826697d1015567cf2d96c7ce5968a7cc178347c7c21697c5c37947c4c31b37c3c4dbb7c19a9e07bbb19297baa4fd47b63354f7b41f6237ae92cfd7ab17d097a9c5efd7a42b52a79fc9abe79d197a079a9aa4a792c266a792648047918028978ee966c78e6e9d878d7176f78b729af78900869784d236978300e5e781fdceb77e7279b77d759c8778e804e776b2282775339cd7744fb3a768e4207763754e5761ba381753ac5297538f6dc7520eb017519313374edcd6074c71c52
  | 6, 9 => 0x8ffb421a8fc35c1d8fc0068a8e9d82108e7f9cbc8e36e8ae8e1cb5098e01ad318df5dba38db0d2218d8500ee8d0c9a338ceb45028cd92be78c216f8d8bbd515a8bb4cc0f8b0b9d198ab9d66d8a97428a8a20eeb189f74d3089d06a0189676ace8940bbe188fd2e2288f8c18888e957fc889e160d888e0fcd8882a61588742c5b887421cf88457583878a28218772cb20875a1ed1873c77f586c04bfb86748fcd864227ca850fd91584a19f468498240a8487a46984748b418447fbcd83bb0f4a82fb3ca082d2e49882a68ba28287a9fe8283ff9d82112b26820f85b581d3b814817ab7b081260491811fdb768111c80480d31c5480cf0026809c91f8806b06a0
  | 6, 10 => 0x9d3b833b9ca6fc9c9c638ba09bcc3edc9ba073789b828abf9b70914b9ac611f19aa30c9b9a905cda9a90444a9a8c6ccd9a40ccc199f3937199d91053994aa596986ea395982c304c97f73cbf97ec6c1497e9501e97456303971b7d6196c5dfb296c1c38e9693e578967bcd3796703e2a9652494796013c2a95b414b1959c931f9599ebf8957b8cbf95512cbb94b8e56f9499093e9491b8bc94604c32942510a2941ee1eb9416cc2593ed4d1f93c0174c93a195a1938761fc9304d2c692e058eb92939d7d928fbc509281bf21925ae5bb9230f6c49216c31f921337459209533e91cfd76191ca21e691bdccfb909304c09092acb3902f3f059023b130901575bf
  | 6, 11 => 0xad421112ad0c653cad02d6c3ace8a31eacd132e9ac7656afac3a71beac1b7ddbac014a36abb3c16dab998dc8ab423644aae96690aab972bdaaad0435aa20f1beaa06e166aa06061ea9ecadc1a9bc9208a9639bf7a93f29f6a8cfe690a8c598eda8b28696a8865c76a86c28d1a8114c97a793e4bca753a14ba741542aa701bacea6e70f6ba692cb46a5f5cedba5bbe7a6a52812d9a4fe9c61a496bbefa4943c8aa492db8ba4501de1a3a39ea2a367dc5aa357d679a34da8b5a33da2d4a308868ba2ce948fa29b7673a28d6e43a260ececa16ac44fa028835aa0014f5e9fa6c84a9f5d15779f58c82f9f3e948a9ef2cc619e825a5d9e366c5b9e119aae9d8ec18b
  | 6, 12 => 0xbbe927ecbbaa5690bba81875bb4702abbb3c58f3bb106a39baa82ba7ba93a546ba9306c2ba700d75ba6dfecaba4ac349ba2312fbb9c7af9bb9c6fd4db9c2216cb9853ea7b9812d71b97a764bb9733042b944b85ab8e470deb8ddec2eb8b2f988b816f6d0b7841dd4b76c793db76c65d9b7448be7b72842dbb6d7cf3db6a7278bb69099a2b616f244b5bf9936b59fecddb5973638b56a2eecb52859cfb4a668b3b464fe6cb43c02efb429af41b3f9923db3f30cd6b2dd6c68b2c7a6edb2c338c3b261fdefb1bcd0a8b1b47f0fb1a5667cb14dad36b0ba74b7b095718fb066544eb05fb39eaffe97e0aff082dfafd21823aefb2d1aaed2d02cae51b7d9adbe503a
  | 6, 13 => 0xc98e72efc94157b6c8f0490cc852f5bdc8511717c83077e3c81b3d70c8134d97c722ba15c719f47bc7058da0c6dbb237c64c1f09c63f5230c60f036cc5eb6863c56e2f5ac558ad99c550e95cc52a458cc5179e92c4655ee0c3be3caec3a558fdc38cbe16c354fcc1c346c10dc2bdaffdc26a4363c26850f2c23305a7c228e0a8c15c5108c1393bc6c0a2954cc07f6a4bc05025cec030bb56c02275dbc00f60a8bff3b26dbfe4ab31bfc19d01bf0ca81cbef810dabee0e5c1bedddd35be89433fbe5dad1fbe4f6e8cbe4b4200be36d424be2da8a4be2624c9bdf68c99bda81d01bd6c92e1bd3b319cbd136788bc8e0440bc713771bc60e9b7bc304ad7bbf840b2
  | 6, 14 => 0xd477fa28d43ddd76d42ac0d8d3f447e4d3a5c74fd358be16d3539a75d33c3695d32be2dfd32b7522d3080b26d2ede524d28c9351d263e949d23fe7c0d11b23bdd11262dfd1010882d0e75936d0cd2591d0bfeb3ed071de20d0593c0acfed79d9cfd13db3cfb70a0ecfb1a4bccfaac634cfa1ef83ce9f8982ce90fc45ce8555ddce65d4aece1772e5cde9c24ccde5185ccdc88e4ecd54b970cd3471ceccb6212fcc9bfe6acc514012cbd81b37cbca13c3cbb97ae9cbb22a67cba498d4cba260b5cb90bd40cb882d10cb80bdddcb7efe93cb589dd6cb526f1fcb45bc1ccb1aa7e8cae44c50cad0e089ca9f3638ca66d00dca0b0550c9dfd9f7c9dd57eac9a230cc
  | 6, 15 => 0xe1fda2c4e1626cf8e1547ef2e13c346ae12eb7c1e0b4aa5ae0ac8e51e090e36de076afc8dfddf8c1dfa93682de9b35fdde5dea5ede2b20fdddb2cc51dd9e58cadd9898acdd8fb682dd7ab17cdd60c8ccdd5b2359dcab91a3dc5ba00ddc444255dc10eff0dc1079dedbe219bbdbc358c1db7670e9db4eb082dac4321fda48923ed9cf03a7d9b9180ed9a8ae12d99e10cfd98af546d95071c6d9252b6cd920b278d88fcaf0d85951fcd83f1e57d835f070d7fab2eed7e8c1d0d7d31f0fd7c6197dd7be3e0dd7abe5d8d71166d1d6b6569cd6a85004d6a4f1d8d68a8424d663c882d65eb217d64b806bd5a7f562d5322fa9d52de4f5d4d85529d4d02159d4bddfff
  | 6, 16 => 0xf01764b4f00df44fef311113eeea80a3ee1e30a3edc0be9ced8b8eefed1497f4ed00422decb00bb1eca0ae6dec84af94ec459850ec425a7dec234358ec0cc5e1ec090fb3ec03daaaec014b59ebd27d1aeb98503dea9d81b5ea359206e9f6972ae9e6352ee9a5e9c5e975e829e96b603ee95bb484e9149bb7e9094b3de869ec45e84b0199e8395527e793b512e786c5f9e767e305e7448aa4e71f098be718be02e7103eb2e70bc2b0e6969534e679e1e4e652ab42e6070a6ee5bb02fee5b40e41e59b5ebbe5812b16e5798e34e572aa0ae5722984e540dfade4dbb9e0e42d37bfe3d44b0fe3a3bce3e36dfef2e3428134e329e9f6e31ed5eee2c2f476e27fb4dd
  | 6, 17 => 0xff419536ff276191fe8e9126fe564749fe2de476fe11916ffdf90c4dfdd74ff1fdb93c9ffda2ed5afd6619e2fd572531fd3cf18cfc6bed2dfc5995e8fc4d953ffc454104fc357f39fbc0e648fbaad590fba6b2a3fb839eeefb76d8edfb36659efacc4f0ef9f9d29cf9f269cbf9e01a18f9e00b0ff9bc4fe7f95c6ddcf93b1d44f936eb22f8c52118f8be80e0f7f48bd0f7b63b50f75bdc30f742eddcf6b66afaf69c3755f64209c1f64159f6f5c7a7f0f5841f31f55745cff5268a1bf4ee1cc4f3e23296f38bb46cf371ff60f31cb520f2efdda6f2d66409f26a6d1ef25160e2f1130d67f1107970f0e9b9acf0c50f31f0a76495f093a1edf06e19cbf032c8d7
  | 6, 18 => 0xfff2128dffce7561ffbfb227ffbd6cdaff9b6fb6ff813c11ff72eeb4
  | 7, 0 => 0x2aa13bac2a6e16e52911a7e1288ab1cb284bd6bb27b801ee2694e45125dd97ca25cd91e924b9db402352f7d623415b6d232004d822166f9821ce839f2182bb76216887d120c65b701fe4139a1cd880781c29bcc41bda94ab1bd8c2d119f1da7f194ad16e180b7bd417e11bd017a9b9cb16bdbeac1617511115ef63bb1570480014a6b23414872d8c146a710a141b4aa413a671bc12c3ee3b12bc9db9128b312f124ff59f1249c6e811d60545110cd5c310aca41e1085cab81065ccb2105f56e30ffabc5e0effc4170eb15ea20ba228d00728131f049f74ca02faf5b5029f703e029d40ce01e5f44701babd4d01b36ccb0138461700d1709f00c30f67003c1023
  | 7, 1 => 0x5a3bd4ed59a155e6588af1ec582cb4a0582448a856baafed568436f9566a035455bbd1f454e58f1d5496da9853d161ef53a251f4535d14a653206d325246f9235245951b51b0349f511544f24f3d47dc4f2bed7f4e181c254dd5ab314ae1062c49a9e39047bdbdb2460f4bda45e4ebd64560d266454d9f1244b1e242439cd63642749a4641ebf2ed416dcc4a40c7ba3f40c6c3393f1df3553e3a45a53e3416ee3d22f5d73d08c2323c701abe3c61b9213c111c863c031f573a140ce937b848e4379e153f3639c19a355327d83368b7d333531ba1331263252f7892332e91394b2e5c7c902e297cdd2dcbb22c2c7c9cd62c2660292bff91442b5888332afc17e6
  | 7, 2 => 0x8202ddc981b750a681a621fa8186991e811e803b80df900d8092c7078086db77804ac92980055dc77fcce0a17f3410367ef2112c7e36a1b87df95a5e7dc654b37dac210e7c89c1b17c1bec2b7be4219c7b3bc76c7a847ae579ebcb4579d197a0792c266a78d1490b7824b79977e734e47594339674e14ff774c71c527342a81b7323910272c2b7ec6f8996196f719c506f149ea96ed249926eca933f6e98fec86dc599e96ca2f0206beba3996adaf0ae68c866b268111a2b67d0cec2671b86ab66643a2465e65ebd63f25c0d63cc237f63bdeb6463a47331635fadec63069edd62b8a4db60edd973602887c15f214d135eeb8f225d7bdf545c4907235acf0d6c
  | 7, 3 => 0xbe254cb7bde63789bd073831bca28e85bc45387bbc1842cabb2ae187ba81b0f9ba2e0454ba154586b9c2216cb944f33eb9319cd1b8d9af2eb843944fb842626ab5571363b437223bb3aa335cb19cac3db12f08fdb04c9815b014fb2cafec2b2dafbb20acaecf7acfadd0b0a7ad08d041ac3a71beab3c078daa8d91b7aa84bb06aa817e3aa72ff670a542467ea52812d9a0dd3c669ae7da40990c61559553dd509519b073941ee1eb93bb1ec893679564928aab7391f62c1391aab17290aa02728ffdd16b8ffb421a8fd40b788f1cbef18f028b4c8d251d198cef5f288c44f85a8ad5df2887ac8133856379f18555411e8544b8f784f7d11f84d010b882112b26
  | 7, 4 => 0xfa7716b0f8c743faf7cab43ef7570b67f7197b69f64c3086f56c9b62f208b3b4f0ed9ce9ec090fb3ea8085d1e9d907e1e9a5e9c5e7eb93b5e7e4b306e618545ae55b1352e540dfade4ecff9ee445f68de23af241e114841ce0ad8e9cde1e2226dd9e58cadc488484daffdec5dacab1a6d8b524c4d8a77292d7a7b4ebd6949a0bd437aebfd3e3ceb0d3e29ccbd3806238d3461684d33cc59fd32be2dfd2bf3f61d0c2cf46d071de20d00b532ecf4fe8d5ce7d3e72ce35c959cb3f5396c97b5766c94d6c4fc8be71d0c7ca741dc6d401cbc5933e73c5109df3c229f7fac224e873c222b1f1c1bbf05bc16b656ac0aa4293c01d9fcdbeadd278be98f3a0be4f6e8c
  | 7, 5 => 0xfef18b70fe51a01efc6186b5fc39995f
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269d1cd36f1bf98b147bef1a836ba2e0454a5e2e6eba3f876e6963660d167d0cec25ed8739955bbd1f43ed5279027b801ee236d2b7b2352f7d61249c6e811927a610ed4e76f0322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00cc00ff00ccff00cc00000000fc000000fc0000a800a800a800a8ff00ff00000000ff00ee00ff00eefc00a800fc00a8aa000000aa0000
  | 0, 1 => 0xff0000000000fffc00fc00fc00fccc00cc00cc00ccff000000ff0000fc00ec00fc00a8aa00aa00aa00aa030013000300130000ff000000ff
  | 0, 2 => 0xfc00ec00a800a8ff00fc00ff00fcf000f500f000f5aa005500aa0055ee00ee000000000300030003000300000000ff00ffee00ee00a800a8
  | 0, 3 => 0xab00ab00ab00abec00ec00000000ff00ec0000000000003300ff00ff10001000fc00fcaa00a800aa00a8fc00cc00000000fc00ec00fc00ec
  | 0, 4 => 0x55005500550055ff00cc00030000ff00ff00aa00aaef00ef00030003ff00ec00ff00ecfe000000fe0000ff00ee00000000ec00ec00ec00ec
  | 0, 5 => 0xf000f000f000f0aa00aa0055005533003300330033ee00cc0000000057005700570057ee00ee00020002ff00cf0003000311001100ff00ff
  | 0, 6 => 0xff00aa00550055fe00fe00fe00fefc00ec00000000ff000000aa0000ff00ec00a800a8ff00aa00ff00aafc00cc00fc00cc54005400540054
  | 0, 7 => 0x300fc000300fc0000110055005500000000550055fc00fc0000000000000000fc00ec0000ff00ff0000ff00ee00aa00aafc00fc00030003
  | 0, 8 => 0xf000f000f000fa900a900a900a90300ff000300ff00003000fc00fc00003300000033ff00dd00550055ff00ff00a800a813001300ff00ff
  | 0, 9 => 0xff00ff00030003ee000000ee0000fc000300fc0003aa00a800a800a8aa005500000000fc00fc00a800a8ff00aa00aa00aaaa00aa00a800a8
  | 0, 10 => 0xff00ff000000ff0000ff000000aa00000000fe00fe00000000ee00ccfc00fd00fc00fdff00ff00ff0000ff00550055005500001100000011
  | 0, 11 => 0xff00ff0055000011001100110011ee00ee00ee00ee03000300ff00ffff00ff00ff00aaff000000000000aa00aa00aa0000ff00aa00000000
  | 0, 12 => 0xaa00aa00aa00005500000055ff00ff000100010000ee000000eefc00fc00fc00a83300330033002250005000550055000000000000ff
  | 0, 13 => 0xff000000030000aa00ab00aa00abaa00ff000000ff0000ff0000000013001300130013ff00f000ff00f0dd00cc00dd00ccff00fc00000000
  | 0, 14 => 0x55005400550054cc00cc00cc00ff00000000fc00fcaa00ff00000000ff00ee00ee00eeff00ff000000aaff000000ff00fcee00cc00ee00cc
  | 0, 15 => 0xff00ff00000033f000f000f000a0cc00cc00cc0088ff00cc00cc00ccaa00aa00ab00abcc00cc00ff00ff00000000ee00eeaa00aa00000000
  | 1, 0 => 0xff000300ff0003fe00fe00000000f000e000f000e000000000aa00ffab00aa00ab00aaa800aa00a800aaff00cc00ee00cc00000000ff00fc
  | 1, 1 => 0x2000200020002ff00ff00fc00fc03000000030000cc00cc00fc00fcaa00aa00ff00ff00000000aa00aa00005500550055aa008800aa0088
  | 1, 2 => 0xff00ff00ff0f000a000f000acc00cc00dd00ddf000a000f000a0fc00ff00fc00ffff00ff00110011ee00ee00ee0000ff000000fc0000
  | 1, 3 => 0x55004400550044cc00cf00cc00cf0f000e000f000ea000a000aa00aafe00fc00fe00fcf000ff00f000fff000f100f000f10000ff00aa00aa
  | 1, 4 => 0xcc00cc00cc00ddff00ff0011000000000000ff0055ff00ff00000003ff00ff00030000fc00a800a800a8aa00ff00aa00aafa00fa00fa00fa
  | 1, 5 => 0xfe00fe00aa00aa00000000ff00cc0000fc000000fcfa00ff00000000ff00a800a800a8cf00cc00cf00cc11003300110033cc00cc00ff00cc
  | 1, 6 => 0xab00ab00aa00aaaa00aa000000ff0000aa00ff00ffee00e000ee00e00f000f000f000aaa00ff00aa00ff0000aa000000aaff00ff00f000f0
  | 1, 7 => 0x10001000100010000000003000303005700030057ff00ff00000011cc00cc00ee00eeff00ff00cc00ccff00fc00fc00fcff001100ff0011
  | 1, 8 => 0x55005500540054ee00ee00cc00ccff000000ff00ff00000000ff0000ff00ff00ee00eeff00ff00aa0000ff00ff0002000203000300000000
  | 1, 9 => 0xaa00aa000000aa00000000ff00eecc00ee00cc00eeff005500ff0000ff00a800ff00a8ee00ff00000000ff00cc00fc00ccfc00ff00000000
  | 1, 10 => 0xff00ee00ff00ccce00ce00ce00ceaa00bb00aa00bbfe00fe00fc00fc00000f0000000ffc00fc00fc000003000200030002ff00ee00ff0000
  | 1, 11 => 0xf000f000f000f5cf00ce00cf00ceff00ff00ff00ccff00ff001100330000ff005500ffcf00cf00cc00cc55000000ff00ffff000000550055
  | 1, 12 => 0x330033ff00ff00fa00fa000000000f000f00000000550000ff00cc00aa0088fe00aa00fe00aa00000300000003ff000000f00000
  | 1, 13 => 0xfe00f000fe00f000000000330000ff000000cc0000fa00ff00fa00ffff00ff00ff00fcff00ff00fc00008800aa008800aaff00ff00f000ff
  | 1, 14 => 0xaa00aa00ff00aa0000ff000000f0f000f300f000f35500550055000000000000050005ff000000fa0000ff00ff00ff00f055000000000000
  | 1, 15 => 0xcc00dd00cc00dd000055000000ffff00f000000000ff00fe00ff00fe55000000550000cc00ff00000000ff00ff00ee0000ff00aa00ff0000
  | 2, 0 => 0x55005500000000ff00ff00ff00eeaa000000aa00aaff00ff00fe00fecc000000ff0000cc00ff00cc00fff000ff00000000ff00ff0000000f
  | 2, 1 => 0xf000f000ff00f0f000f000ff00ff00000500000005f0000000ff0000ff00f000f000f0ff00fc00ff000000000000ff00f000000000ff00aa
  | 2, 2 => 0xff000000ee0000ff00aa00ee00aa000000005500ffff00ff00aa00ffff00ff00cc00ff0000ff000000cc1100ff001100ffaa000000ff0000
  | 2, 3 => 0xff00ff00ff00fa55005500440044aa00aa00880088ee00ff00ee00ffff00f000aa00a0ff00fa00aa00aaff00fa00fa00faff00fa00ff00fa
  | 2, 4 => 0x110011ff00f000fc00f0f100f100f100f1f000f000f000ffff00aa00fa00aaaa00aa00aa00ffff00ff00ee00ccdd00dd00cc00cc
  | 2, 5 => 0xff00f000fa00f0000000000f000000000000000055ff000000ff00aa0000000000000ff000ff00f000f011000000110000f000f000f500f5
  | 2, 6 => 0xff00ff0000005500000000000033ff000000ff005588008800aa00aaaa00af00aa00afcc00ff00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe8301c04406028241c406038141b406038261a4070641408401830301740b014260a4018541a1440604c081240602812114018301c104078381a0a401830160a40182812084038180a0440180802004
  | 4, 0, 1 => 0x148301c0a406028501240604c4e12413030141241280c30084128302612403030020a406038480a40188c0a0a4030301c1740181c4404403038080840607814124108301c04401830401f40707808084
  | 4, 0, 2 => 0x178345c084018cc180e4078bc1a0a406038261f4030303e124030c81c004060c4081140606414124030384e084018c408084108301c2740603826304060bc5c2d4070b014084030301c2b4060a814124
  | 4, 0, 3 => 0x181c0a2b41083814084018bc282d4060e01a0a4030301c1a403814081140188c0a0440b0180a0a40c028101141b8305e0d403030081240982824084030306c0440c0d4140840607808124018c868184
  | 4, 0, 4 => 0x30301c304060381a2e4018301c3e406038540a406038263d41783428114060f0620440b0640a0a4060d4020a4030304e124130301c0a406060143b4178344e3a419818180e4018e41c084060b014124
  | 4, 0, 5 => 0x30301c3e410830020a4078bc1a274030282408410830141241c8181c08421018180e4208301c13406038081c40181c020040181c0a1a40603808404030301c1f4038f00a04401834143f40601426044
  | 4, 0, 6 => 0x1c81818124060384e284030301c48407834144740603832044108c81c004018301a464060384e1c40181c0845401830303d4078bc142d40603814444018381a14401814084340603808284018e418124
  | 4, 0, 7 => 0x707814084148301412407028101c4208301c1e4060382013406004260a40609014124030301c4c41280c18094030300a044018601408417834284b406038941340704c080842483c5e0d4060143c044
  | 4, 0, 8 => 0x18301c1740604c3e124060640a04407028500840704c4e0841283826084019341a0a403030620440603832274
  | 5, 0, 0 => 0x181c1c050228301c3c068694182f06828aaa0c1783414545060381a1f08a80c1813050494060c2983414a52288305e0d5018301c0a2828840e0c070294180e0982824a161e0141a0a5018301a1a09293c0e0c070294060e0687c10a03010389c0a5
  | 5, 0, 1 => 0x18305e0a3128305e0d308454060c0a8344ea5a07034146052f8bc1a2704280c180e021794180e2e828b8a030608008125278301a2709296cb42f0696540c0c178347ca03190d05e2d51280c640c0c281c0c0e0502144a581783410a571783414565
  | 5, 0, 2 => 0xb018180e0529a0180e0689d4062f06820cea0d0504810115018bc1a1a04280c0e0e0202140639038301ca0317834286651e0bc1a0404280c1822068114180e1e08008a65060bc1a0a5060bc1a0a1d29481e2f068294060c07028c8a030618c1a0a5
  | 5, 0, 3 => 0x1924182d23a80c922f168214060c3802824a4f378381a0a5018301c0d372894060e2e8214182f0686822a2f069b4146c5038301c0408a818180e178114060c07010d6a03350141a2750188c180e02280c180e3489d4b6030606014a0e1784c14085
  | 5, 0, 4 => 0x603878700528301c5d051d545e0d3a09c10a5201830300a5019cc180e05280c0c0e05021406070600414a03038881c0a5128301c5d08a9480e5a070294182f0689c38a720703414085388bc1a0a08a80c1c5d13821406321a0348ea03060041a0a5
  | 5, 0, 5 => 0x1838f40a042948b42f138b544a0c178345ca0c0717414795018302a0a16a89406020603944a0706038f0a21190bc1a005000e40c0c0720005e0d050e90060c17834eea0c071744e115190d05e0d08a80c180e3b0294060c2e87c24a39030301c0a5
  | 5, 0, 6 => 0x18581a0a22a948182f0699d4e20e06828eaa03061f8142d5060381a781ea9fc180d0511d4060c3f1f414a033e0301c0450181c180e15a80c18310281140e0c07028b8a00030301412401808180e13a93c180e0687d4183c0689c24a03060381a7b5
  | 5, 0, 7 => 0x1a141a0a0428305e0d13a114640c0c0d414a491783410115018301a3009280c182f06a0d4060e06a0810a03061740812501a04180e0528301c0d052014066f0682824a0c178345c3d51280c180e2f280c0e0e0289d4a4512d0bc1aa03248348e085
  | 5, 0, 8 => 0x18581831052948b40d1391d406020603910a0303a1c1c0a51e0bc1a270428301c3c068c1406150682810a03190601408529018180e0528301c3c2e81145e74050b410a4f060381a045060bc1a271428310c0d05049406160297414a4f0682824085
  | 5, 0, 9 => 0x3f8301c0a21a818180e1789d4060e0692010a03038303e125019f81a0a0428e40e060603940e0c07028eaa030b0141a1a50181c640e00297c182f068294060c0687c24a0c0a83414115340305e0d0228c81818050454060c1783512a03038384e085
  | 5, 0, 10 => 0x6038620a08a95c5e0d051b14062f068c010a0c070349011547030785d05281c0c0c0504940687068291aa0c0723014755350301c130528301c3c0687d4060e1882810a2f06a2c108a50181cb40a0929a01c0d050214180f1783414a07060384e115
  | 5, 0, 11 => 0x18301a0409280c0e900702941c5d0502022a03060343e8f5018141a04042884640c070294061506800cca03038306c045069d0144704281c0c05178294182f068c022a2f06828101c5430bc1a0a0429a80a0d050454060c0c00414a03061285e5d5
  | 5, 0, 12 => 0x30306c0e05280d260d020214000f17834148030103814085060bc260a09280cf80c0709d418050681022a3c0682824085490305e0d052948b40a1691d4062f0687c10a0303830081252f8301c0d13a80c180e488294180e0993814a4f060bc1a0a5
  | 5, 0, 13 => 0x1830ba2709280c0e0c0706940c0c0702824a72060bc142d5018301c95052808180e0504540607028bc08a25179e05a085060f05e0d0d281c180e1e01144a03062505aa2501830ba125060bc1a1f08a80c180106811406160381414a522d0381a045
  | 5, 0, 14 => 0x38380a0a08a8301c3c2e89d49e0c070344ea03190d01c0d517834140842280c1c0a2f0214180e2e84c08a03062641a0a5060bc1a0a4c28bc1a0a4b98144a2f0983410a5a1783414605128301c3c2ea80c180a16a59406060602824a03388381a0a5
  | 5, 0, 15 => 0x4701c183c05280c1805068ad4180e0517822a0306014400a501830f40a09280c180d0527545e0d050a010a2f06a7010115018c85e0d0a2800180e0981105e130689c10a0c07034085c50626c780d0528301c5d08a294060c4d03408a031a0bc1a665
  | 5, 1, 0 => 0x3838140808a8bc1aa13c02140c0e1782810a0606039400a5018301c5d18280c180e0527d41e5a1783414a060603814435018301c9e0528306c860681144a034a03410a4f378bc1a0a5018305e0d37280cb40e0510d4d00c178344ea0c071e808115
  | 5, 1, 1 => 0x609c5a4708a8bc4e2d040454180d0525822a03060bcfa2752d8d05e0d3c2800180e0507105e0d050214aa03248381a0853f81c180e052a90180e06829406271691c10a03068292c085062181c5d052a8c180d050494060c072881aa721783414085
  | 5, 1, 2 => 0x388bc1a0a3aa80c180e540294060c0c028cca2501830020d52d9605e0d00280c0e0c138494000c0707814803060bd4e0a5190bc002d08a80c180e2e87d4060c0701086a4f060bc1a1f5530305e0d05280c182f069ed4180e06810eaa0c071743c0a5
  | 5, 1, 3 => 0x128301c5d09a80d560c07035406070606014a03178350408501831540a0928305e0d052014060c0702952a03038145e275038301c3c13a80c1831050494067c0702810a68060341412501830020d13a808420c070294060c0692024a522d0381a275
  | 5, 1, 4 => 0x60bc1a2757280c1e2f0682949e0c1783408a0c070803c04506038ba1313a9a87805068294066f0703414a034d03414ad501a50142d04280cba0a090215582f0682810a00128301c134060387831052894060c0708144a0c0704c14a0c070f01a485
  | 5, 1, 5 => 0x18580a0d022838785d0502149e0e0682810a0c071e8147550181c180e182831280a168454000c070285080c57838785d506174141208a80c5e0d138214000c0704c4e89206038145e5060381a272e28344e47040454183c1783460a0c0717414285
  | 5, 1, 6 => 0x340bc1a0a04280c5eb216ac54183c0283408a030103014125018bc1a48042894185a0717540e0c0702838a0e069d014085038310c0e0528305e0d138454640c0704c14a0c17834147550983414470428301c7a138454180e25034f0ab0060f01a045
  | 5, 1, 7 => 0x60bc1a0a5b280c0e0505049406020600414a0206038780a50181c180e0fa8301c05098294182f0692022a03060382604501830020d00280c64344a0354183c178343ea03060381a1f5018300a0d0d28bc1a0a042d54060c072d014a030603414b35
  | 5, 1, 8 => 0x5d00c1818052a501a0a040454180e0689ceaa07070f00a0a5018300a2002280c6415068014060c0517824a03070281064547030780d02280c182f069854d4060603814a030a8344e085018301a1f022ae40c0c07029406b80603814a03060356e125
  | 5, 1, 9 => 0x2f8c8182f06a960182f068f54a45a1783408a030382824085018301a0a5ea8381a04040454000c070641480c070f0145e506038260a042af0182f068294142d2382022a03061f414475018bcfa0a042a38180e098294180e5d82822a03060384e435
  | 5, 1, 10 => 0x178b01a0a042b04180d0504949e0c0682980a0306035061252080c180e10293c185d05049406711783414a07070f0140851783564b108a81c180a09045406010682810a06060bc14125018301a045fa95c5e0d139b145e0d0419c22a0c1e03414be5
  | 5, 1, 11 => 0x18580a0d13a884182f0689d5860c0704c14a0e2e84c14085060bc1a7413ab08645a178354066a068288aa0306034088d5060bc1a042e2800180e0f01100e051782822a4f060bc1a275018c8682f06a830020d05045406490603424a2507034f0085
  | 5, 1, 12 => 0x30301a2723a97c182f050b540c2f0689c10a0306038ba3d5018305e2d44a80c5e00169994060e6302810a060603814045018381a2b0428001c130502101c0d0517010ac5178344ec450603414475728bc1a0a042b94060e1002810ab0060f01a275
  | 5, 1, 13 => 0x10301c130529685e0d139814060c0704c4ea030603408455018586205052858d005068294067c0602824a0c070345611506038400a08a818642f0680140673248301ca0e3d02810115018301c0d63a9a0180e2e829400060603808803010c81c005
  | 5, 1, 14 => 0x1b2c0a0d0528bd940d050214060c0297408a03648301c0a547030780d13a8004a0306061006491783410a0706038320a5340301c0d0d2a90182f068295900e0682810a57178285a6c51281cb40e05280c1c050510d4fe0c1783414a03062885e0d5
  | 5, 1, 15 => 0x70344e0808a80c1815068294be2f0682810a4f0383014125018343e1204280c180d23a2541c0d05020eaa0317834108950181c1c0a22aa38183c069214180e09828bca0c1e17414125278301a0a0928305e0d021d55460c0703414a0c430381a045
  | 5, 2, 0 => 0x1aac182f06a8305e0d0533949e0c1e03414a0307334140850181cb40e0228301c0a218454180d0f84822a0c1783512115661685e0d13a8bc1a003304545e0d591d162a320703400115290bc1a274ba80c180e13a7d4a45a178344ea030383814ad5
  | 5, 2, 1 => 0x18301a0a68a80c6c0d020214066f1783414a68038301c0a5060381a0a2aa80c180e348294000c070b014803038301c4852d0bc142d302818182f068695a00c0704c14a07030301c0452b8341447362904060c0717544a2f06b3c10a0c1e0bc1a485
  | 5, 2, 2 => 0x490bc1a0a0428bc1a740502144a03060601aa060603814275060d81a0408a93c5e0d050214060c0735414a030681024085018315e0e2ea831a80e098294060506829a6a25030301c0a5019a80e050528305e0d139714060c6903408a0306039540a5
  | 5, 2, 3 => 0x18381a1a04293cde0d0504940c320603814a03060bc1a1f503034144704280c0e0c028114060c6b02824a0e1e03408085328301c0d0528301a040904542c0c0704c14ab01e0341408501830300a0428845e0d050215240c068288ea00030301c274
  | 5, 2, 4 => 0x128301a78092800182f068b90b40d0511cc0a0c070343411501838260a0429fcb42f068294060e06ac962a03248301c5d503830780a09280c1893068114e42f050b410a036b8301c0a5291681a0a092830780d0504942c050682822a03060383c045
  | 5, 2, 5 => 0x18bc1a9c042818180e052214185d0982824a0c178344ed95470f01a0a0428305e0d139d540e3c028bc14a0c430381a27501838400404280d340d020214e20e0682822a031c8bc1a085063605e0d05283078010682940c0c0701414a03030301c045
  | 5, 2, 6 => 0x30301c0a00280c0e050501145e0d0202022a0c178344e7950000c300a04200c180e3d0114060c6d02824a0c0708008115060bc1a0a42280c18c6050494060c07034eea03060345612500030260a0920301a0a2e0494060c1002824a4f060343e125
  | 5, 2, 7 => 0x38301c0a57280c0e0c18811406072d0384eadc060bc1a0a506038780d15a818180e050214063217835b6a03288305e2d500030300a08a0301c3c1002951c060603814a000181c0a04406038e02c052924b42f069814187a0504822a0c179e05a3d5
  | 5, 2, 8 => 0x6038e00a08a818180e188294a40c0704c14a4f06038ba0a5278301a0409280c460c07029406cb0283408a03071c01408501b40180e0529485e0d050e940e06060384ea03060bc1a3e5018c8180a04a80c040c0c0294182f098347aadd030301c0a5
  | 5, 2, 9 => 0x1830141221a8301a0a091d540607248301ca031903400125108301c5d052a48180e2e829406077003814a57628bc1a0a501831be0d0528bc1a0a2e0214180e4602822a03063781a0a5018c85e7d00280c0e87050494060d1384810a03060381a835
  | 5, 2, 10 => 0x340301c0d02280d260d052b5406180682810a03190041a005018301c0d44a80c1c0d001994640e1e03400a03288bc1a085000181c0a042038780d1382145e0d3c0207aa03060bc1a145060344e1208a80c182f06b1d4060c4a0347aa00108301c0a4
  | 5, 2, 11 => 0x1018180e05280c720c0702940606060384ea0c0c03414115288305e0d08a8301c19028294d00c1783434ac81783414085019a80a0d02280c0a0d053854180e5402822a03028bc144352f8301c0d0528301c3c0510d4183c0687c24a522d0bc1a895
  | 5, 2, 12 => 0x181c680e0528e40c2f0682145e0d05020eaa03038bc1445521018182f06a8306c3c068114180e2e81022a8607034140852f8305e2716a80c18943e8294060c07128baa5707034146c5018381a30042a8c182f06829400031c8301c8030717408085
  | 5, 2, 13 => 0x291681c5d0528301a0a239e5418360704c14a03718301c0a50603826200528bc1a0a041e549e0c0703414a0c1e03408125018305e0d17280c18e20681140003178342882f0689c10115038181c050528bc1a0a6c8214180e068c022a0306038f4275
  | 5, 2, 14 => 0x1830025d0529fc182f0689d406020603808a0f1783414605
  | 6, 0, 0 => 0x18bc1a0a043958062f06828240860b030782f068298060c5003414126019cc920c178358a457060bc1a0a6580bc1a0a0404585e7a06828101162900c682f06829806c51783414606018305e0d053918060c4d0bc142d601808642f068018060c178285ab16018305e0d050f58060c179741a3d6
  | 6, 0, 1 => 0x60bc1a0a090458a40c2d0381a0a6010305e130682984a03060381a2760181c180e178118060c1784c1a2762080c180e068118060c0703414be6018301a0a23b9d8062f0682810e767300c182f050b580616038301c0a66100c180e068298060c1783564b16001a0182f06829418361783414116
  | 6, 0, 2 => 0x1280c640c07035806c9060bc1a0a61280c180e179758180e0682822c460000d280d050214063c17834140867500c180e068298062f06829d20860181c18051782984a072d0bc1a0a6070f05e0d050218180e1e2801a0a6129a8b42f068298060c110381a0a67400c5e0d050218a40306038ba0a6
  | 6, 0, 3 => 0x18301c4a0682980632060381a2761295c5e0d0502184a0317834f008600031280d05045400030703408085018c818150682985e0d0500010116291685e0d05165806ec17834140867580c182f068298060d590288e086018381a0a020218060c498bc1a0a61280c182f0699980003050b48e085
  | 6, 0, 4 => 0x18305e0d590298060c1783414086060381a0a0204585e0d5902810116018305e0d13a5d8180d0511c10116060bc260d051798000c050b48e115000bc142d040454060706038141162d80c182f069658060c2d0bc1a27601831da2f0689d8060c178344e666190305e0d08a298062f06828106c6
  | 6, 0, 5 => 0x7300c5e0d050218060c790bc1a0a67880c182f0689d8060c178344ef060000c5e0d592c54060c178344e9f60000c0e0c0504958a0c178344e116000301c0d020454a45a178341460601831de2f068298060c0703414606018305e0d053b980602062501a0a6018301a0a2390d96003060381a276
  | 6, 0, 6 => 0x730305e0d050459a00c1784c1a0a60000c0e05178294000706038780a52d948b42f068298b603060381a0a6018305e0d053cd80003060041a0a5018305e0d13b4d800522d0381a0a5018bd9a0d050218060c1789c5a116062685e0d050458182f0682962116060bc1a0a218458060c070141a276
  | 6, 0, 7 => 0x1a1c180e068298060e0682810ad612818182f068298060c179381a2760192418a0178358b625060bc1a786018301c31028298182f06bdc14116018bc1a0a043d98d007060bc1a0a600094180e069e14060c7a8bc1a0a6341a8182f068298060c179a41a0a6000305e2c068294060c178344ef46
  | 6, 0, 8 => 0x180e0982900c0c17834142762900c0e0c070298000c07034145c5000341447040454000c1783414ae5018301c0d1382184a037c0305e0d6018305e0d6a8298000c07174260a529030782f068298060c578bc1a0a6018306c0e2e8298060c07174400a64700c180e0689d8182f050b4228a6
  | 6, 0, 9 => 0x1808640c070298060c2d03414126000301c7a050454a425060bc1a7864700c180e069218062f7d03414086018305e0a169999f203060bc1a0a600018182f0689d4060c0717414126278305e0d050498060c1783400666018c8180e0680180003060398c0a50000c5e0d0502140003060381a2b5
  | 6, 0, 10 => 0x181c180e1789d9e203060bc142d62900c182f138b59e2fd060bc1a0a6018301a27238458062f0689c10116030c8182f06829806fc060381a0a6018305e0d591998060c0703414fb6018bc147816821806162d0381a0a6000305e0d050454ae03060381a0a6018302a2f068298060c178344ec46
  | 6, 0, 11 => 0x1830682f0682980003248305e0d51280c1c0d050218060c178285ad362b8305e0d051b18062f0983414086060bc1a0a089d580649060bc1a0a6018301c3c2e82980649060bcba0d62780c180e06829806321783400116018305eff068298066a0603414126018305e0d053f9806d7060bc1a0a6
  | 6, 0, 12 => 0x60bc1a8b1384580632179381a0a612830b42f0689d8060c1783414896030305e0d0522180003070344e085128301c0d0504585e0d591d01408617834140808a298060c480381a0a6018305e277d8b59840c2d0bc1a0a6018381a0a138218d40c070f01a0a6060bc1a0a089e58d00c070bc1a0a6
  | 6, 0, 13 => 0x8000c182f068298063207034140860017c182f068294000306038144350000c180d0f8494b603190bc1a006018081885068298000c07034147550000c182f06a254060e1797414086060381a0a1384580616060381a0460000c5e0d0019957403060bc1a4860000c640e068014060c0687c14126
  | 6, 0, 14 => 0x8200c180e068298060c17836060a6628305e0d053118062f068292e086060bce02c0682980616060141a0a601858182f068698060c7683414476019685e0d050218062f810344e08601bb45e0d050218060c068288e666018bc1a0a041998000c070344e11501c045e0d0502180c0c1783414006
  | 6, 0, 15 => 0x628bc1a0a040458060c17c0814436190301c0d0504584a0319031280d6018305e27838b58066a2d0bc1a276030305e0d05021806f8060bc142d6060d8782f068298180e1797414116018300a2f06811806322c0bc1a0068300c182f0682984a32061685e0d65800c1c0d050218182f0682a0a116
  | 6, 1, 0 => 0x1831340d0534d85e0d051e010116580301c0d050458a403190bc1a006018380a0d050219ba06060bc1a0a601831c42f0682980e0c1783414ae60181c1836070298060c178285ac467880c5e0d050218a403060344e4762900c5e0d138218182f06828cc116019a8189a06829806072d0bc1a276
  | 6, 1, 1 => 0x290305e0d1384580632060341496685030782f068298070a060381a0a6018bce00d0502180602060385e0a601b40182f068298060c050b48e116060bc1a0a08c258062f050b410116018305e0d054218a40c17828f02d603818182f0689d8060c0703414e56060f05e0d050498005717834146c5
  | 6, 1, 2 => 0x1a4c1c0d050218a40c1784c1a0a6060bc1a0a698458060c06828081264700c182f068118062f0689df60862b80c5e0d138218060c17834150d6060380a0d050458060c17c301a0a6018301c0d0204580003060d81a045061685e0d051819e20c178341411601c2c182f0689d806070603814126
  | 6, 1, 3 => 0x19a8920c1783591c030703414086108305e5d068299240c179741a0a60181dc02f068298b60c2d0bc1a0a6018309c0d0511d80607070145e0a6018bc9c0d050218060c17834da0a6018381a0a000218004f060bc1a0a50000c180d020494060c1783408086018301c01068298182f3803414116
  | 6, 1, 4 => 0x3145e0d053114180e0682800116018301c2f0517984a0c2d0bc142d6002c0183c068294180e1e034140460000c2c05068294060e06ac81408600084182f0682940092060bc1a0a5000305e0d3a0294060706038780a60181c920c178358b603062501a0a6018321c2f0689d8182f0689df6116
  | 6, 1, 5 => 0x29030b42f068298060c068288ec46018bc1a0a043118190f1783414116060381a0a0404580003060381a1a5018bc1a27838218060c1783414be601be05e0d05021800060603414475000185e0d0502151c0c0703414116000301c3c068114182f270341411601830b42f06a258060c06828248d6
  | 6, 1, 6 => 0x2900c5e0a168218060d0511c10116018305e0d052b99f00c1783414116290bc1a0a3c021806070603814436019a8b42f050b58182f0682a201162900c1894068298a45a500bc1a0a6390305e0d050218060c07174260a6290305e0d0525d8182f540341411601830442f068298060c072681a0a6
  | 6, 1, 7 => 0x1280c640c1783580406060bc1a0a6018e4182f0682980606060bc1a2768980c5e0d050218182f0682822c467300c180e068298062f0682811126001685e0d0518140607070bc140860181c180e500298060c1783415116060bc1a27838458000306038260a52900c180a1691d9d403060bc1a0a6
  | 6, 1, 8 => 0x19a8682f068298ae03178285a086060d90c0e068298060c178344e3d601830942f068298008e060f01a0a52f8305e0d13bed800031783408085038301c2f050458070b060bc142d68a00c5e0d050218a40c178285a1160000c180e10011400031c8305e0d52900c180e068118063206250142d6
  | 6, 1, 9 => 0x18c8182f068f585e0d458281011612830b40d0511d84a5a1783414086000305e0d0204540716060bc1a0a6018305e0d051598060c178341460601924180e178358060c2d038ba0a6178341408089818060c179e81a2760181c682f0682980616060381a276018305e0d054558182f06a2c14c46
  | 6, 1, 10 => 0x1280c182f3e8298062f81034146c6001c85e0d050214b603060bc1a0a6001485e0d0525d42c68060381a0a6018322e2f06829800522d0bc1a0a5018085e4e0682980702068288e086019a8180e2e8298000e0682810115018300a2f0689d8a45a179741a0a6060d85e1306829806e3060bc1a0a6
  | 6, 1, 11 => 0x18c9280d050218060c070344e1162f80c182f0682980719248305e0d601c60182f050b58a40c1783414c46018301c0d051d584a0306034141260000c180e3802945f0206828101162900c1a0a2382184afd060bc1a0a6018305e0d05141806072d034144761081c182f068298060c070343e126
  | 6, 1, 12 => 0x2900c182f06829806cb060381a0a601c2c5e0d050218a40c068288e116018301a0a138498a42f06828101164700c182f0689d80687060bc1a0a6018bc1a0a042b58062f0689c106c612924185a1783584a031783410b160181c182f8102980e060603414476019f0180e1782980e061783414086
  | 6, 1, 13 => 0x1c6c182f068298060c17974141266e80c182f0689d8060c1783414646018c8182f3e8298000c17834145c519031280d050458ae03068288e08601b30182f0682984a0c070f01a0a601a685e0d138218060c17835642760000c180d138494060c178344e08601c68182f068298060c071749c0a6
  | 6, 1, 14 => 0x1858b42f068298060c1783414db62b80c182f0682980632060bc1ab26018e40e0c178358000c070f01a27501c385e0d050218ae2f0682810116000305e0d3c0f54180e06828228a64700c182f069218060c1b0381a04606038780d0509d806320603414126018305e0a168f58ae0317834146c6
  | 6, 1, 15 => 0x1280c185d0691d84a03179741a086018300a0d0504989e03060bc1a0a6018c81801068298060c179a41a276018301c0d051998060c700bc1a276190301c3c0682982c06060bc1a0a606038782f2e82989e0c070bc1a0a6018301c0d02049960030603414126000000c0c07029006fc060bc1a0a6
  | 6, 2, 0 => 0xc180e2e8114062f2e8344e08678948b42f068299e203060381a0a6018301c0d050c1806b9060381a0a62900c180e0689d92403060bc1a0a601c605e0d050218060c17835420a6018381a0a3c02180607061681c0a6580301c3c068298b603061f81a0a6018581c050682984a031783414086
  | 6, 2, 1 => 0x18301c0d0534da300c1783414116019cc182f068298066a038301c0a60000c5e0d13821406061783414086128305e0d050458180e1e0141a0a60000c180e068c144a0c179741a116018be380d050218a4072d0bc1a0a6018301c3c068118060c480bc1a0a66180c182f0689d8a46a2d0bc1a0a6
  | 6, 2, 2 => 0x18c85e0d0502184a07060bc1a786000e40c0c1783551c030603414126000305e0d051d54a403061f81a0a601858182f068118060c2d0bc4e2d6060bcba0d138458000c430381a0a5018bc1a0a8e8218060c179d81a0a6018bc142d041b187206060bc1a0a6018301a0a0004985e0d051e0106c6
  | 6, 2, 3 => 0x18581c0d050218a45717834140868200c182f0682984a03248305e0d6019685e0d05181806a0178285a086060bcba0d051e58060c0682824086018301c0d13bed8069a178285a086018bc142d042c58060c068288e3d6018bc1a0a040f58060c17ac8142d6000305e0d1384544a03010305e0d6
  | 6, 2, 4 => 0x1924182f0689d80003060381a1f5060bc1a0a088f58060c17c801a276470301c3c068298640c1783414116018385e0d02021a3e03060bc1a0a601808182f0689d8060c070343e0a6019a8182f138b58062f06ac810b1606038780d050018000c1783414795018305e0d13c798062f3d03414086
  | 6, 2, 5 => 0x18bc1a0a440218060c070344f07601831c02f050b5806f8060381a0a60181c182f0504984a58060bc1a0a601c28182f068298180e17834081160000c0e5a070294060c1a0bc1a2769080c182f0682980605178341408601944185a1783582c0c070341411606038780d05021818a0178285a116
  | 6, 2, 6 => 0x290301c0d051e18a45a070bc1a0a601a4c5e0d0502180632060d05e0d67400c182f0682980681060bc1a0a601c8c182f068298060c0703414c460001c0c0c07029418051783414116019685f0206829800252c0305e0d5018305e0d910298060c1783408116018c8920c1783584a03060bc1a5e6
  | 6, 2, 7 => 0x18bc1ab2050218063217834006660000c1a0a090214060c0703414bf63900c5e0d050218060c2d0344e476019685e0d138218060c920bc1a0a64700c5e0d050218062f0689c10666018341447041b18005f060bc1a275038301c3c178298182f0682910116018381a0a040458060c008bc1a0a6
  | 6, 2, 8 => 0x62bc1c3c06829806c5060bc1a276061685e0d1384591c0c17834141166e80c180d0511d9ba0317834140860181c180e0501184a57060bc1a0a61783414083604580602060bc1a88600030782f068114060c760bc1a0a6018306c0e0689d806322d0bc1a00629018182f068298060c06ac814476
  | 6, 2, 9 => 0x181c642f068019402f068281011600038780d050214060c070344e1264d0bc1a0a0404585e0d0502162116060bc1ab2050458000c0682824115060bc1a0a040458180e17974260a62b80cb42f0682980003038301c0450181c180d1391d80607178344e08601a685e0d051b18066a178344e086
  | 6, 2, 10 => 0x94060c0717540649060bc142d6018324a2f0682980e0c178344e1163f8305e0d0510d8d40c178344e11601924182f0680187207030305e0d61280c180e2e82984a0c2d0381a0a66e8305e0d050458060c07034148d6018bc1a0a678218000c070bc260a5060385e0d05171806fd060bc1a276
  | 6, 2, 11 => 0x19a8b40e0682980726060bc1a0a6018301c3c0689d8000306038ba2750000c6434178354060c17835ee0a6018305e0d3c0f58d40c1784c1a0a62900c182f0681180649060bc1a08601b2c180e0681198a0c17834148a601830682f050b5806321a0bc1a0a60000c920c178b5406e01783414086
  | 6, 2, 12 => 0x1c2c180e068298a40c07034141165800c180e2e8298060c0703414ad601831280d0519980616060bc1a276018301c0d051158063206038ba0a6018305e0d0549d9860306034144766180c5e0d050218065d068288e086060d90c2f068298a4030703414086018305e0a16a2980003030301c0a5
  | 6, 2, 13 => 0x6100c640c178358060c07014ba0a601830b40e068118060e178344e086000bc1a0a040454ae03070341408629030b42f0689d8060c17a441a0a6060bc264e068298000306038f40a5618305e0d050458060c2d0285a476061741a0a238458065a178285a086179741a0a0404584232060bc1a0a6
  | 6, 2, 14 => 0x1924180d0511d8060c0703414e16019245e0d050218060c1783415296018301c2f0510d8060c178343e126060385e0d051d58182f0689c22c46001fc182f06829406020603414476018085e0d050218066a178285a086019f0182f0689d8060c940bc1a0a60181c18940682982c68060bc1a0a6
  | 6, 2, 15 => 0x19a81805068298060c17a541a0a65d00c180d1391d97403178344e086010305e0d050458d40c178285a116018305e0d138458060c1a03414476018d05e0d0502180003248301a4750000c922f068214060c06828f0126018305e0d051d58066a060381a0462b8bc1a0a041b18180e178344e116
  | 6, 3, 0 => 0x1280c0e0c0702980718060381a0a6018301c5d050218004f06034141255d0305e0d138458060c178344e60629094b42f0682981834178341411612830782f0682980049060bc1a1154700c180e2e8298062f06828108a65d00c642f068018060c1783414796248305e0d0504580607060bc1a1a6
  | 6, 3, 1 => 0x6100c182f050b58061606034141260181c180e0509d800522d0bc1a275061685e0d13c1d8000c1e0bc1a275019681a0a238218182f06ac8e80a6060bc1a740502180003060541a0a50000c640c0c0294182f2e834228a6291685e0d0509d8060c06828bc476018305e0d4589d8062f06828bc086
  | 6, 3, 2 => 0x1280c182f138b5806c51783414086290c8b42f068298b42f068281011619030782f068298060c17835163d6019a9340d050218060c073481a0a6018305e0d020498063607034140860000c0e0c0709d4072a17834140860181c0c0c070298182f06828bc116019241834178358b603060bc1a276
  | 6, 3, 3 => 0x60d81c0d050458060e06828240860b0301c3c0682980607190301c0a60000c180e069214be03060bc1a27601969342f068298182f06c0c141160181c1a0a2382185e0d0525c10116019685e0d0510d80658060bc1a276018305f020689d8a40c2d0bc142d6018301c0d050f58060c1783414666
  | 6, 3, 4 => 0x1ae4182f068298a403060bc1a2760000cd405068294d42f06828101165800c0e0c070298060c17834149f6060bc142d08b118180e1e0bc1a046030305e0d0510d8060c17a781a0a6018305e0d05425806fd1783414086000305e0d45a2940649060bc1a896001a0180e0682940616028bc1a0a6
  | 6, 3, 5 => 0x62185e5d068299860306038ba0a65d00c1894068298060c17828b22d6060bc1a0a08c218183c028bc1a0a60000c182f068c14180e068282411601b30182f0689d806492d0bc1a08601830782f0681184a03190305e2d6038301a0a2384584a0c17834f03d6038bc1a0a0404580c0c500bc1a0a6
  | 6, 3, 6 => 0xbc1a74050214060c02834140465800c182f138b58182f06828f06062b80c182f0689d8060c1783414f46060be180d050458000c17834141c5018bc1a6d050218060e1e03414086000310c2f06829400030717414085018c8182f138b58fe07060bc1a0a60181c180e028298060c0682824116
  | 6, 3, 7 => 0x47030782f068298190e178344e116018381a0a041b18060c4d8381a0a66100c5e0d050218060c178343e0a6018302a0d051998a45a1783414006000301c5d050454061617834140860000c1805068115d603060381a0a6290305e0d052298060c498381a0a60181c180e052218060c178285a606
  | 6, 3, 8 => 0x4700c0e0c070298a45a1783414086018301c0d5902982c0c178341411600030780d050494183c17834140861280c5e0d1382180632060bc1afb62d80c182f3e829800522d0bc142d50181c1885068298060206038ba0a6018305e0d054ad8060706038140060000c182f0687d4060c2d0381a276
  | 6, 3, 9 => 0x19a8180e0689d8060c1783415106018301c0d138c19ba522d0bc1a0a601084182f06829806070603814086018305ea8068299840c178341411601839400d0502180003010301c0a52d80c182f050b580632060601a0a601839340d050218060e0682810b16018321e2f068298a40c2d03414476
  | 6, 3, 10 => 0x70bc1a0a040458180e50034141161280c640c0691d84a03190bc1a086018305e0d054b58060c1783414c46128305e0d3c0218060c1783414a9606034144708b1185e0d0502022c466e80c0e0c0702984a0c178344e11600094182f3c0b54067c0603414476960305e0d050458067c1783414086
  | 6, 3, 11 => 0x18305e27168218a4030603414126018c85e0d1382197403068288e08601cbc182f068298068706034141262080c180e0682980003038380a0a5018bc1a0a0404584a0c1784c1a0a6293f4182f0682984a0c17974260d62900c182f3e8298182f0682822ae6018bc1a0a2c8218060c17834152e6
  | 6, 3, 12 => 0x60bcba0d050a18062f06828106065800c5e0d138218fe03060bc1a0a60000c180e051794182f06828b2116018c8182f000b58060706038620a629124185a178358182f2e84c1a276018305e0d052fd84a32060bc1a1168980c182f0682980025060bc260d501831c00e068298060c07174145e6
  | 6, 3, 13 => 0x290301c3c068298062f06a2c14086000305e0d050a1418af1e0bc1a0a6018315e0e068298000c1783538115060bc1a27088f58060c0682824c06190305e0d138459740c068288e1165d0bc1a0a040458000c1784c1a275490305e0d05179a2803060bc1a0a6018bc1a0a041598060c068288e606
  | 6, 3, 14 => 0x2d80c5e0d0502189e0c0703414126018305e0d0523584a0c2d0bcba0d6038305e0d05071800522d03414475000f05e0d0502140719060bc1a0a6060bc1a0a089818640c1784c1a0a6018305e0d13b958060c178344e126580305e0d138458182f3d0344e116018305e0a7d8b58ae03060bc142d6
  | 6, 3, 15 => 0x2d8305e0d050458002517834f008506038782f0689d80658178341408601832040d0511d8060c17ad01a0a600094060c4a03544a03060285a4761280c5e0a1682198625060bc1a7862780c180d0504984a0c17834149760000c0e0e050214060c178344ee762d80c180d0511d84a0c2d0bc1a0a6
  | 6, 4, 0 => 0xc18271691d400031789c5a085060be040d0504580003060341496501924180e068298a4031783414086128305e0a168458066a768bc1a0a6018bc1427168218a4032d0bc1a27601830782f0689d84a322c0305e0d60181c5f020502184a03060381a0460001c180e0504540006060385e0a5
  | 6, 4, 1 => 0x18c85e0d000218182f0509c5a1160000c642f000b54060c1a0381a0a600148925a178354d406060bc1a0a60000c920c070354185a17834143d6019685e0d0534d8060c178341445601ae0182f068298062f06ac84e086018301a272382180602038301c0a629124b42f068298180e0682822756
  | 6, 4, 2 => 0x2b80c5e0d0502180632060381a046018c85e0d590218060c4d0bc1a276018305e0d1390d8182f0689c10116019a81c05068298062f9803414086000305e27168454a40c1783414116018c8180a1691d8060c1783414ad6018c85e0a168218061606038ba0a6018305e0d139b18062f0682810646
  | 6, 4, 3 => 0x2900c920c178358b658060bc1a0a6062181c2f0682996003060381a046060bc260d050218640c178285a116018306c0d0504984a03190d05e0d601830b42f068118640c178340011612830682f069e18062f06829f6086060bd760d0504596003178285a0862b80c180d0511d8060c070bc1a306
  | 6, 4, 4 => 0x128305e0d053118062f06a8414086018bc1a740502181836070f01a0a6018301c05068118066a179381a0a60000cf80c0702944a03068288e086018305e0a16b958060c1783414e16060bc1a0a7d84580616060381a1a6580305e0a168458065a07034140862b8305e0d05045a1c2f0682810116
  | 6, 4, 5 => 0x181cb40e17829800030617414125850301c3c068298062f050005a08629160182f06829800030689c8e08506038780d0504984a0c068288e116128bc1a0a040458b42f06828106c6018bc1a0a838218060c070bc1a1f601831c40e068298066a0703414086018301c5d050458ae0c1783414606
  | 6, 4, 6 => 0x60bc1a0a9904580e06060385e0a6000301a27238454062f590285a086000bc1a27040454060c050b48e086018305f1c0682980632068288e086018305e0d9882985e0d0509c1011601831280d050218060706038147862d80c682f068298d40c070341411601830780d050498000306250142d5
  | 6, 4, 7 => 0x30260d0511d4002f0983414085018d85e0d050218000c070f0ba0a50013c180e068294060c07034080869a80c182f068298060c1783415346000c85e0d000455860c1784c1a0a601831a80e068298185d098341447617974260d0502180733060bc1a0a6060bc14001684591c03060381a046
  | 6, 4, 8 => 0x60c06828248f6060bc142d040458be0c1783414fb601831a42f068298640c068288e116190bc1a0a040458062f6303414086
  | 7, 0, 0 => 0xc5e0d05020d8c03061685e0d0509dc0003060381a0a08b094060c2d0bc1a0a70000c18051783414c00018301c2f0681180003060bcf40d0530000616060381a0a601831402f0682810e0001831402f050b58060c4d0bc1a0a04380c182f0682810b175800c182f2e83414e00018305e0d050f58a403060bc1a0a3c38000632060bc1a0a6
  | 7, 0, 1 => 0x374060c1783414c0319030b42f06829c0607060bc1a0a13b80c640c17834146670000d402f0682810c0001a685e0d050218000317834140858b000060c17835640a600000060c0682824a00018305e0d0502180718350305e0d0538940607060bc1a0a70000c185a178344ec004700c182f0682984a03350305e0d05380c182f2e83414087
  | 7, 0, 2 => 0xc5e5d0682810c002900c180e0682998603060bcba0d053ac00607060bc1a0a72900c182f06828c0e0001831c02f068299e2b0018305e0d05380c0e32060bc1a0a7019a8640c1783414e00062805e0d050458000006038780d052948060c17834141172900c182f06828b2e000181c182f0689d80607030305e0d053800066a060bc1a276
  | 7, 0, 3 => 0xcd40c178285acba1280c182f06829c0602060bcba0d05380c0e0c17834140070000c180e178344ec00000305e0d050454060c2d0bc1a0a043800060c2d0bc142d6000305e5d0682822c03038305e0d05221c0000018bc1a0a042894060c070bc1a0a701830b42f0682800e5b2900c182f06829c00c3018305e0d053000060c2e83414476
  | 7, 0, 4 => 0xcb42f0682810cb05d00c182f06829c0003060bc1a0a2f300c182f2e834145e75d00c640c1783414e03060380a2f06829c00ba018305e0d13b000060c1a0bc1a0a66e80c0e0c1783414e000000c920c1783557403060bc1a0a13b8000649060bc1a0a6018c8180e1783414e03038305e0d05021c066a060bc1a0a0438000602060bc1a0a6
  | 7, 0, 5 => 0xc920c2d0bc1acba018305e0d05001c0007060bc1a0a08b00c920c2d0bc1a0a7001a8182f0682822c0001bf4182f0682980003060381a0a09300c180e17834140870000c0e0c068288ec000181c5e0d0502191c03060385e0d053800066a17834140860000d8a0c1783414c00061685e0d0504580003060d81c0d053000060c2d03414476
  | 7, 0, 6 => 0x1280c182f068287ae25018c8182f06829c00033e0305e0d053000060e17834140860000c180e5003414c0029030b42f0682980025018305e0d13b0018403060bc1a0a60000c2c0c1783414cdd5d00c182f06829c060c500bc1a0a08b800060c070f01a0a65d00c182f0682810e000000c180e2e82940602038305e0d053a397403060bc1a0a7
  | 7, 0, 7 => 0xc182f06828c0c005800c182f0689d80607060bc1a0a3c380cd4fd060bc1a0a72900c18a01783414e00018c8182f0689d800ba018301a0a23b001740317834140860000c182f0682822cc35d00c182f06829d6025018305e0d05380c182f2e83414117000301c2f0682822c001280c640c1783580718190305e0d053800182f0682822c46
  | 7, 0, 8 => 0xc182f0509c5ac52018305e5d06829c0000128305e0d3c28000658060bc1a0a61280c182f0682810e00018305f020682980616038305e0d0538004a03060bc142d601858d40c1783414e000000c0e0c070294005b018305e0d05300000522d0bc1a0a500000183c1783414ab0018c8182f06829c0003060bc1a8b053001740c1783414116
  | 7, 0, 9 => 0xc185a0703414c00064385e0d0504596003060bc1a0a04380c0e0c17834141170000c182f06829f6c005800c182f050b58066a060bc1a0a08b800ae03060bc1a0a6472c0060c1783414e03190305e0d05021c0003190305e0a16b0000632060bc1a0060000c182f0689c10c000000c182f138b540052018305e0d05300c182f068284e087
  | 7, 0, 10 => 0xc642f0682810c00060bc1a0a138458a403061685e0d0538000003190bc1a005018305e0d0500010e00018305e0a000b580000018301a2723a8000003178344e08500094182f0682822c00018305e0d0541d80003178341427043000066a060381a0a601858180e1783414e001280c180d0511d80025018bc1a0a04330c4a03060bc1a0a7
  | 7, 0, 11 => 0xc182f6303414c00000305e13068294060c070bc1a0a08b9480607060bc1a0a70000c18361783414c52019a8182f06829c00b0018bc1a0a0433c4a403060bc1a0a7018305e0d0504588e2501830682f06829c000c17974260d05300c1836179741a0a7018305e0d5902810e00000305e0d1384540003060bc142d04300006320603414476
  | 7, 0, 12 => 0xc180e0682808c00018bc1ab205021800030603414470430000003060285a47500000062f050b410a002900cb42f0682980003060f05e0d053000062f0682800086000301c3c1783414c00018305e0d0539d80003060bc1a0a72b00c0432060bc1a0a70000c182f0682824c00580305e0d050458000c179e81a0a08b000640c1783414116
  | 7, 0, 13 => 0x1830b4a01783414e25018305e0d05045c000006034144708a800002f068281011500000060d0511c10a525d00c182f06829c00e6018305e0d053000060c4d0bc1a0a60000c182f0682886c00060bc1a0a040458a403060385e0d053800000c178285a1150000c182f06828d8c001280c182f069e180000018301c0d022800182f0682800116
  | 7, 0, 14 => 0x60c070344ea00060bc1a0a08a2980003060381a0a13b16c4a03060bc1a0a7018301c2f0682824e001280c180e0682980632060bc1a0a08b80c0e0c500bc1a0a70000c182f0983414c03038305e0d0510dc060c17974260d05380c1836070bc1a0a70000c182f0689c22c03060bc1a0a3c021c060c17834142708b800060c17828f02d6
  | 7, 0, 15 => 0x18c8b00c1783414e00628305e0d050458066a060bcba0d053948060c17834142770000c5e0d051e010c005800c180e0682980003060bc1a0a4bb16c0632060bc1a0a70000c185a1783414c0001831da2f0682980003060bc1a0a3331484a03060bc1a0a70000c640c0703414c0306038782f06829c060c2d0bcba0d053800060c070bcba0a6
  | 7, 1, 0 => 0x5d00c18a01783414e00018305e4e0682980003060381a0a00300c182f2e9381a0a70000c182f0689df6c525800c182f06829ca403190305e0d053800060c179c01a0a6018305e0d0502022e00018305e0d0534d80003060bc142d08b000182f06828f01160000c180e0283414c03060bc1a0a00045c00f1018305e0d053000a403060bc1a276
  | 7, 1, 1 => 0x2900c182f0682810e0303830b42f06829c0003038301c2f053000a403060bc142d60000c180d0511c22c0335030b42f06829c000317834140808b000a40c17834147862900c182f0682800e00018305e0d053118060c17c081a0a043800060c178344f0760000df00c1783414c0000018182f0682940003060381a0a0430011c03060381a0a6
  | 7, 1, 2 => 0x148060c068288ec002900c5e0d0502180003039685e0d053000066a2d0bc1a0a6018305e0d0504514e00018be040d0502180000060381a0a08a800182f06a2c1411600094185a1783414c000000c1c0d050214ae03060bc1a0a04380cd40c1783414d3700000060c1783408a033501c182f06829de203350305e0d053b74a403060bc1a0a7
  | 7, 1, 3 => 0xc182f2e8344ec0001c60182f0682980003060381a0a3c30004a03060bc1a0a600094060c179741ace65800c182f06829c4a03060bcba0d053ae8066a060bc1a0a70000c190e1783414c002b80c5e0d050219cc25018305e0d053800070b060bc1a0a600148182f0682822c0003818182f068298000319031280d05300c185a070bc1a0a7
  | 7, 1, 4 => 0x18305e0d05020d8e03190305e5d06829c0000018305e0d13a8000606060bc1a0a6
  | 8, 0, 0 => 0x1830b42f0682980003060bc1a0a5018305e5d068298060c500bc1a0a62900c182f0682980003060381a0a5018305e0d050458060c1783414786000305e0d050454000306034144750000c5e0d050214060c17834140860000c182f050b54060c17834140065800c182f0682980632060bc1a0a6
  | 8, 0, 1 => 0x3060bc1a275018305e0d0509d84a03060bc1a0a65d00c182f068298060c070bc1a0a60181c182f068298066a060bc1a0a6
  | 9, 0, 0 => 0x3060bc1a0a5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe60ffd87f3054003f983fc0194815000ffffa8007f3e7fefbf983fc0194815000
  | 0, 1 => 0xfe60a8fffff07ffc171833761fcc1fe00fe60ff00652e54038067c009e033e01ff
  | 0, 2 => 0xfe60a8007ff07ffc2be0fcbe3978751f1de7ca800000f8003c00015fffbcf95000
  | 0, 3 => 0xca5fa807ef3054003f982a000033eafff218057f8652054003f982a001fcc1ffb0
  | 0, 4 => 0x35a357f8ff3054003fffea01dbcff500ffe60ffd87f307f803f9f2a001bcc1dbb0
  | 0, 5 => 0xaf80f2e0652e7ffc68e7cc89fbcc1500035bf57ffef3e5403bf9fea01e4306afff
  | 0, 6 => 0xfe7cfff8fffe7fffbf982a001fcc15000fe60a8007f3e7f83bf983ff606b40aff0
  | 0, 7 => 0x18000f800c1abfc400015fe3ffc15000000057d800cfab803f9f2a01dffc1500f
  | 0, 8 => 0x507f0d1fe521d4004067c03fe0300aff0019f0027fff1fffc7fffea000433eafff
  | 0, 9 => 0xffffa807ef3076803f9fffc1f94815000cbc3a8007ff054003f9f2a01d94b95000
  | 0, 10 => 0xffffa8ff80cf8003800015ffc00008bb0ffe3fff8ffffff803ff8fffe203060041
  | 0, 11 => 0xffffff0010c18910779f3b77c003eafffffffff077f30540032972a001fcf95000
  | 0, 12 => 0x1c000700c1807c7fffea002003801beffe0ff0051cf9903896015fe2000001ff
  | 0, 13 => 0xfe60a800652fd403f2f7ea3fe033e0000219f1227fff07ff01f1837f61ffc15000
  | 0, 14 => 0x35a057f82e3066ffc00015fe197bf5000fe7ceddf7fffd403bf983ffe1bcc1dbb0
  | 0, 15 => 0xffffa827d7c07900171833401fcc1dbb0ca5ca807ae306fffc0001177d94b95000
  | 1, 0 => 0xfe7fff07fffe54002b803cb00000001ffca5ca807652e5403bf983b7600000aff0
  | 1, 1 => 0x1c00077ffffffc000000000b8c1bff0ca5cffff800000038060d5fe394815000
  | 1, 2 => 0x19f57ffa83e0683971837fe35c01e400ffffffffffffdd10779f3b401fcc1fe00
  | 1, 3 => 0x342057d82e3fe6efd41f0347d1401400effe0fff857cff97febe0fcb82033e000e
  | 1, 4 => 0x5c60cdf8ffffdd00000015fe3ffff500fffffa8007f30540032f7ea01ddfb9f5ce
  | 1, 5 => 0xfffca80700002bec0060003e1dfbf5000fe60a8002e3066ec0867c489eb8c1bfb0
  | 1, 6 => 0xca5fa807652e547fc00715fffbcc1db80507f0d0765efd47fc0070001dfffff5c0
  | 1, 7 => 0x3000080000003c067c03ffffff50415c60cddf7ffff6ec3ff83ffe1ffc7fe41
  | 1, 8 => 0x35a357f86f3e76ec3f983fffe0000ae00ffffeddf7fffd4003fffea01c003e0000
  | 1, 9 => 0xca5ca80700002bef971f3377dffc7fe00fe60ff006fffd4003f983ff61ffff5000
  | 1, 10 => 0xfe7cffd82e3e66efb2f7ea09ffff9fff0001f001ffff07f8000070001dfcf9fe00
  | 1, 11 => 0xaf80f2f8ae3e66efbffffff61ffff744f019f57ffae3fe6ec0d0815ffffcc1fff1
  | 1, 12 => 0x1227fffffd7380000147e0000ae00fe60a8007f3e7f838007c001ffcc1f400
  | 1, 13 => 0xffe0ffe0000009003f983b401dfbff5fffffffff87fffff8012172201dfffff5ff
  | 1, 14 => 0xca5cff0700cf80702be7fcb9e6b46ae0000000518ff307d003ffffff8068400000
  | 1, 15 => 0x5de3cdf880c1807ffff82a001fff9fffe342057002effc4003ffffb401fcf9fe00
  | 2, 0 => 0x35a300007fffffefb2902a01dfffffffe5c60df002effe6ffebe7e8001ffff503f
  | 2, 1 => 0xaf80f7e057c07bffc000c00635c01ee00ffe0fae07ff07f80000015f800000ae0e
  | 2, 2 => 0xfe60ed007f3e7683800015fffffff51ffffffedff80cf806c0867c4bff9481fe00
  | 2, 3 => 0xffffffe71ad1a2ec32972a001bfffdbffffe0a8007ffe5403bfff3eb9dfff9ffce
  | 2, 4 => 0x1220fff07ff02be0fcb835f01e5fffe7cfa07652e547ffffffb760fbc79bb0
  | 2, 5 => 0xffe0fae0000002800000003e3fcc1fe0e0000001fd7cff9700800048015f01eff1
  | 2, 6 => 0x3fffea3e20000004ffe60fff8a4204403b297ea07ebbff9bb0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd77ffddfebb804800003f0001599f8d6ffff00907fffffffc2b33f1ad8021f808
  | 0, 1 => 0xf012006b07f6fe7d835973365e025fe090fedfcfb656e7e37bc0480c121fda01f6
  | 0, 2 => 0xfedfcfb7fffffffc3ea7c3c98a63f928cffd00907809018240003fdbf9ffbf9f6
  | 0, 3 => 0xfadeff6f87f680483fffc02400511fedf0000fc6b656e7e378359402401fdbf9f6
  | 0, 4 => 0x35230390febb81ca7fffff3fdfffe0729ffffffffe0087e023fffc02401fdbf9f6
  | 0, 5 => 0xf88f0e2656e01807ca68cc9b9aea0120f5330394e7fe804a3f5dc0e526005fedf
  | 0, 6 => 0xfade0300e7fefe7f83fb40241e025f808fffffcfb7d6f7fb7c3597f3640a420120
  | 0, 7 => 0xffff03ff80000180400000c021fda01200000fc6b07f6ffca7fffff3fc1fda0729
  | 0, 8 => 0xf0770f1d9d677fb5ffffc0ffe0511f8d6028800227ebb81c87fffff3ede025fedf
  | 0, 9 => 0xffff0394e0087e0200003f00195b9f8d6c531009007f6fe7dbeb7bf1bd95b9f8d6
  | 0, 10 => 0xffff00fb07f6807d80003f1bc0001f89a0fedfcfb7fffffca7d4cc0e4200000000
  | 0, 11 => 0xffff03909801018073ff7f3fde025fedffffffffff809000032b73f011f5bc0000
  | 0, 12 => 0xaccfc6f029080483fffc0e421fda01f60fedfcfb794d1993414000e02000000d6
  | 0, 13 => 0xf0120304e56e7e37b3ff403ec1fda0120f0120304ffcd7ff34f59f3f67fffe0120
  | 0, 14 => 0x3523039086b2e67d80003f1ad9ffa0120fffffcff7fff807dbc04bfdbf9aebf9ba
  | 0, 15 => 0xffff00b207c47871035973365faef99b2cadcff6f86b2ffffc0003f1bd95b80000
  | 1, 0 => 0xf012ff04e7fe804803e23c3880001f8defadeff6f85667e35bf5dff3740001fedf
  | 1, 1 => 0xc01000047ffffe7dbc0480c121acbf9f6cadcff6f80007e37814840e4390a9f89a
  | 1, 2 => 0xfedfffff82b0786c35973f661511e0c40fedfcfb7fff81c873ff7f251e025f800
  | 1, 3 => 0x3523039086b2e66cbc1dc3c761511f8decffdfcff07f6f87d83e23c3881fdbf9fe
  | 1, 4 => 0xd65ccd97fff81c840003fc13fffe0120ffff039485667e35b3ff7f3fd9fb9f9de
  | 1, 5 => 0xcffdfcff00007fa6c3fb403ed9ffa0120fadefc6b7ebbe7eecca280c8a1acbffbb
  | 1, 6 => 0xfadefc6f656e003582b33fdbf9f31f9ccf0770f1de7fefe7f82b3001adffffe1e4
  | 1, 7 => 0x30020300800001827d4cc0e53fffe01200d65fcff7fffe66cbfffff3ede025fe09
  | 1, 8 => 0x3523009067fee66cbc04bfdbe0001fe09fffffcff7ffffe4a3fffc0251e0240000
  | 1, 9 => 0xcadc006b00007fb7c3fb733edea67ff29fadeff6fe7fe80483f5dff3641fda0120
  | 1, 10 => 0xffffffdde6bae66eb2b73f1bd9ffbf9f60065001907f6fe483c0480c13ffffff29
  | 1, 11 => 0xf88f0e27ebbe7eefffffff77fffe07650fed03fbfebbe66c8c00bfdbfe0240601
  | 1, 12 => 0x3326fffffe7f800003c3600000601fd77fcdd656e7e37800000001e025e000
  | 1, 13 => 0xcf98fce6000019827c04b30019ffbf9fefffffffffffffe4802b3331adffffe1f6
  | 1, 14 => 0xcadcff6f87f6807903e23c3886a46072100000300f8097e023ffffffda60040000
  | 1, 15 => 0xd65ccd90290807dbfe680201ffffffff3002030087f680483fffff251f5bdfe09
  | 2, 0 => 0x352300907ffffffff0043f1bdfffff9fe0000ff0487f6e67d83fb40241fffe0132
  | 2, 1 => 0xf88ffe687c47ff7c008400400001fe09ff9af0e27fffffca40003fd9a0001fedf
  | 2, 2 => 0xf012fc047d6f7e37800000daffffff9feffffccfb07f6806c8ffbc0fef8021fe09
  | 2, 3 => 0xffffffff9a91804832b7331259ffbf9feff9afce67fef7e77bff7bf3bdffbdffdf
  | 2, 4 => 0x300ffcd7e710fe2bcf8a1f11e1d6fadefc6f656e7e37bfffff3747acf99b2
  | 2, 5 => 0xff9afce600000782400000001e025fedf0000000907f6f8790c0080c021f11e7c5
  | 2, 6 => 0x3fffc024000000044f012ff0484227e37b2bf7f1fc1fdb99b2
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 310 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 310 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 310 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 310 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 117
  | 5 => 999
  | 6 => 1985
  | 7 => 437
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x90ca1d3e8ca2c3e289f5ce2484afc550839864f3822368777f705e2c7ee94d137eba8b927d5a936c7afdd63e7948a2f17929656177e7761776e7f583724b1b716f8af18569d1a16069c11b4f664a5f4c64fa81296226b91861fdcb8c6100cbb35dee9a205b2a80105a02b93259d0860955deb6ab55115fd254fdcf1c4d4614204786fe5e4321f4463fa4693b3d258a023cd6f71a3c10cad73a0b86d935a4efc4322440d62fd1c0ba2ec6a58f2e0ecd012dbf36be26438cac230c78d22302738b1ef65e011e653d821e463aae1a53ed3d1927c8641415965d13d4cd26130eec3112d92e4010c357290e77dee50a12d4cd0929d6920911d2860718a3c1052ffff5
  | 4, 1 => 0xfc9cfc71f90db383f7d18777f6125b14f60e7191f069346cecfb0270ea04857fe957d203e83aef93e75a2a84e6207d03e5f0083ae3670144e2171bfbe0930450dc647192dc59a877dba5a10cda242468d7a19f49d799ec59d73bc75cd683fad8d020e2edce1edac1cb73485ec8820ceec609914fc5b1e35bc4bba98fc09e9009c08a1137c03fbb19bce21fd2b8b06077b1a6dbbdb04f25d3b00c796faf1b034bacf18a8cabf930beab530ec4a923c2daa25d2f5ea1864d16a07c89bda004e9df9f6bda869c9359289bd07f3e98ded17c9338d7ef
  | 5, 0 => 0xf1c83890f1ac25d0ebf28370ea4f4920e88bdbc0db2bf960c113bb30b55554c0afb9ab90abeaf3e0aa84f0b0aa408920a96dec30a18f10f09fde69809b0290d099b50c4087d322a0877757508253ffc081742cd07d4a18907c79dfd078ef0c707680ba6075d272f073eaba106739c8c06433fe105dc4b3205c65d8e05c2178d05b02c5f05886bcf0517ae2404d54b67049b66f204919f62047191fe046f0bf6044e07b5041baab3040a705f03ce6b8903c2daff03bee096039d4a1c0370a88a035d1434033abe2903199230029b01510242ed9001a4ea01017ffeaf016f7f480117e8400100c03100f3ab1d007e9981006d592b004852d5003124ea001f062e
  | 5, 1 => 0x1d0ee6a31c2e71301c20cc8d1c1870671bfdc04e1bf527631bae2b561b4ed9c31b0255171abd4f8c1a7bf63719c560d719bada55197c09bb196970ad1913b6f418fff75418eec1461887f5e718540efd1816d9c11808558517e11bd017b9c29d17b775dc175b384b172607d7170fc9e0169d4aff16640132161e3ec215d21fc01580854e1527191a14fda7d814c9f6d214aae807147b106e14621a0c1461e8ce144a90d113b94747138b80ba137fcc75135ff2b8132c9df01309feaa124ff59f123f16f611beb3b9118cb01d1168eaed11523027112beac810d7a64f109eab7a105db9051027fb140fce842e0f81f41d0f7590e70f60a4d10f48118b0f31ae2c
  | 5, 2 => 0x2ccdbc532cc9b2952c8252af2c40bd8c2c0b53e62bd209512b52f8c62b293f502b0e03922a9597332a1e203229fad576293213ae2865ae222820cae727f4980827dfde4d27b801ee27b7080a2778fdf12771263527700aa2275eca4c2710d5ae26ebec6926a89d02263091e2262538e42622978125dff1a225c51cfd257bd4782519798e2506da9224b469232471e69823c1d48d236681632352f7d6233940d42326254b230c78d222bf515922b2576922a831b3228f9499228afe40228133c8227ba53b2266a46d22317e082180509a21769c51214570562119c262211238551f63dc8e1f6296a31ec88fcc1e1fe46d1e019a551d54f9f21d3b2ac51d12d5c8
  | 5, 3 => 0x39c48cd4397b4b503968c4c039157dba38a6a6b33882aaf13810a220377be0093757963b372c2e66372ad2d23708314c370656fa3704956c368aaf51364c771d3646fe0b3644c42d364307473605a20435db2338358ceb60358b09d5356a32e534ecc9d3342f2d91338e354a33733e053302acd432f4737c32f3bc9832c7244e32be86df32b5211631eab9d831ddfd2f317b1fd5312fa730311afef031023b2b30ceecca30c2ae6630af4db6308bb9eb306f972f306eaaec305800362fececc02fd1c0ba2f730daa2f5c318b2f58c63e2f54ec732ef654832e4e98502e30eb002e297cdd2e24e0b32dfc78132d88dc702d795cce2d26efce2d1615bd2ce36e4e
  | 5, 4 => 0x4fb9bd0e4f7ff5cc4edfe0004edaf5a14de2d2154d2c34134cfe128c4ccd42af4c690d884bc00de94ba5da444ab359a94a7970f04a70de404a6800534a46760849a574a3496d165c49037d5a48af5d53480b338347fe1e6f47fda55747df4c974772253c47679c7a46c9eff646b37cc446943205462645ec45e16bf04583a8b545584188454d9f12454cf54c4500053c4456728d43e583e64319a163430d8f4c42db3166423426f842199d6841dee4aa416efb1a412f9d8d40ff6b4040e78cb640d1059d4087e89f3feeeb1b3f4ad0013e013b013dff6cd93dacba6b3cbbf9033ca8ab603c9a61283c3457d83bf149d43b43a42d3b04804b3a2a782539fb7c01
  | 5, 5 => 0x5f214d135eecb1885eeb8f225eccafe85e9ecee95e1d9f875e103a325df6068d5d58c6185d28b2145cf948d75cc1dfab5c081b2a5bd5140d5bc526255ac3ba995a76da335a37114259e5e49d59d08609599a31a15897236f584c632357e6160457cb8fba57b88b57577b56c3577a4fb25732f2a256dab6565699af97569769c2567c5f4b56647ecb562a43ce5611d01b55c0350055a2ed885588b9e3555371a15540561854fb893054bd32e854b9496554528e735431d6a45414d08454090b7053b5e2445317767b5308937c52ce9d01526299b95235e24b522f561951d3bce751b2fe40516454fe513de370511048d850cd938c5085012f5045d9de4ff59946
  | 5, 6 => 0x72c06e3172971031727fa4fa725ffb1771a1f7887170ea8b71657eef713455817091fadf703c87006f8af1856f5db6f96eea519f6e5fbb9a6dfc4e006d6cc1456d094d626c3e07ef6c3757a86b10270c6af128ac6ad6f5076a30989d69dd77ec69c9c4ab697359ea695ff38969071e6c68f4248e68aead0968ae103568111a2b67e09fac67d8fdd767d4ae6667bcaa5a6704743165df449b65c37b9565b04df6653c8b0665288377651df9a2651ce9be650e4fd264f2279564bca86964b05ee563f25c0d6325c8f9631d86d862f518176281a95461c6e33461a81344617a3a836177e52060edd97360c590f460c06602603a1e25601e2a466009f96d5f627179
  | 5, 7 => 0x812882638117234b80ed697c80cf002680cd330480c502b98067ffe5804c48037fa357327f79c2017f7487777f72354b7f2f5feb7f1652d07e7337d27e5f0eb57e5310557e203ebd7e10ca4c7e0c11e07dbb697a7da135d57d3a3e2c7d1015567c9ae5ab7c66e88e7c65f3257c565c307c3c4dbb7be4219c7b43812f7b19c3dc7b18037e7ae141a27aca55d37a2c513a79fa049d79f960ff79ebcb4579d6a5bf79910c99792efcd97918028978ecb80978e3057f7832f87478257242781fdceb7815d3797811134377fef06477f1521877de389577d6957b777c310a76790a787566c41f755f6031743f88217411f68573ede1a073a768177399551073873e52
  | 5, 8 => 0x9273c67d9245fe7492352c9791ca28b291aab172918f8518915a00da912b7d1e9106c92f90d4cb0e9063fc998f63af608f1cbef18f028b4c8ed5b8c18ea751e68e6ee4cf8e3a91b68e374c328dcde1d78d8b89ce8d30b93e8d0c9a338cbdd5978cb5a1e88ca782868c6ec1398bfe79568b95e1148a8472138a45c9fd8a09551c89fa5aff89f190b688e957fc88977c3188185ae487f161dd87d85f89873f04fd87155cd786eaa68d864227ca861f794b85bd726b85bad60f858d8c7b850b28eb84d60fff84aa27988478217883ff6e5d83d60eee83c66d3783b350cc83408e2e832a0caf827811818259351b81e542a581cfef5181b750a6819fd77a817a033c
  | 5, 9 => 0xa18ab6aea1864d16a0e6a01da0dd3c66a0b5db6aa08941c0a0841808a05d6fb3a027b1c2a01f0390a018429ea002be219fd96d0f9fa5d2779f9bdd119f20f6599f0911cb9ef061859eec42cc9eb1b2f39eadcecc9e76b7c49e3b7c3a9e2f779c9dfb527d9ded8b6a9d8ec18b9d8ca5259c82662f9c50d1529bd061d69b9db4099b8b79209b5d01c59afeb9f89abba2ab9a9990ad9a5d10ea99d9105399cc12f799a2b4f7992d3a1498c4dacb98b65ead984fbd009831e625980aca3297d0ee7797c4eb55976dab5996ef56f3968488a5964c4e78960c5d0895f806d295bebd0595512cbb95450e289487bd5993acdb7693679564930c5bfe92fe512f929e3ac0
  | 5, 10 => 0xb429af41b4183ef9b3dee98ab3adb1e5b389e964b36fe1b7b34957f3b2f47775b2a407cdb1da0d15b0e7eb3eb0d1c6eeaffe97e0afee0469afa23c40af88089baee554dbaedfa7aaae950a38ae69d7f3ae576db2ae42e3a4adf8c333ad9df2a7ad5d2bbdad3bbddeacf1d8d2acab8e32aca9bf38ac275d10abb3c16daba8d346ab8f5ddeab731555ab4f6368aa4c32f4aa0369c0a9f2639aa9d26f6ba9c9b30ba9248b9ca901a644a7b50ca5a73b825ea69ce96aa631d632a5e2e6eba564a8f3a542467ea52d20f8a52812d9a51646e5a4501de1a4314d5ba3719523a3556b9da34be279a32623f2a2dbc1dca1f9fa14a1ecb98aa1e6ffbfa1cccc1aa1b1846c
  | 5, 11 => 0xc38583cbc372a8a2c346c10dc2c29c58c281578ac27e8118c25d40d2c249430dc1e90bf2c1e7de2bc1d4c925c162d841c12493eec06cc65ec02275dbbfb70f65bfaba387bf703f52bf4be818bf2046cbbecded44be363144be0972dbbd27ab13bcfdce29bcc119afbcb867adbc999014bc304ad7bbfeb977bbb6f2bfbb7fea6ebb73e4bbbb51339dbb3ddfc3bb3c58f3bad3905dba6a1fa2b9f8b069b9bac1e7b9a468c3b96b1ef6b8ada602b840f0b1b81cee3fb81006bcb78e9fbfb76fa15fb7556dbab6fa6c80b6d320adb6858ea5b662ed1fb65750e4b610dc15b5de6c3cb5929be9b5650590b5571363b5550819b4e62e71b4b310d0b45ef0c9b43a0577
  | 5, 12 => 0xd383ec3dd3799f66d33c3695d2e563dbd2da18a9d285365cd2776e95d2477778d23beb1ed1bf6189d1b487cbd1a52524d1909e1ed0f5f345d032b640cfe0c1cfcfbd8ba5cf8a1d1ccf3c57f5cf3ae390ceae209cce9f0d86ce7c9f2bce35c959ce202c44ce1fd029ce143998cccac0b6ccc54961cc7cd871cc514012cc3d1b56cc159c3dcbff77edcbcdbdbccb775ed0cb1821c4cad0e089cab44067ca3fe932ca179513c9dd11a2c9cd32fdc9c264c9c9943828c8d37a03c8715b05c7d93f31c7d8113ec72fb933c71eaee0c6f42f42c6f3dbb4c6b87c9bc639d33dc639a1e3c5b1e35bc5a99078c58862ffc5335760c4050354c3c77356c3a558fdc395ebf9
  | 5, 13 => 0xe4c19a2fe3d505b8e3677003e36617eae30bbbcbe2b6f427e27fb4dde240df3de1ee9244e1677b17e1626cf8e0fd403fe0ad8e9ce0ac8e51e05c9017df6602ebdf65e8cfded57e50de716126de061146dda9f5d1dda86ed6dd76f40cdcc2c6c3dcbfaacddcb5dea7dcab91a3dc60ae2cdc5676b1dc488484db9c3a61db808aeedb6c1a0edb52d0ecdb36507bdabeb6c2da88f8d1da31f096da0f4f10d9f00b22d9a8ae12d93c4e4ad8f97959d8f46de0d8b524c4d877f050d8148457d7ef4481d7e9689ed7e8f655d7ad1c28d7364b55d6a07c95d6924debd60e5eb2d5795821d53ba0a5d5375b15d504799fd4f7d2a0d48f63c8d47e28dfd3db5701d3af7a3f
  | 5, 14 => 0xf5efc82df595832df53d000ff498eb72f45993cef3b28dedf33a99f2f3053f44f294aae9f27d88a7f1c488eaf0fd4b6ff0f9af9cefabd9deef803bffef5594c9ee82780eee1e4ff4edf29996edc6cb90ed3e5964ec7fdbf4ec7e939cec7e52c6ec4249baec17aed9ec05b3a0eba97453eb9ac699eb4da694eaf705d5ea7b7553e9e6352ee9c85f67e92240ade8d94f4ce8bfa8cce8952a00e864d9c2e864c038e84e52ece80e486ce809f1d3e7ebe131e7a0a988e76a60b3e767e305e754093be7322514e720cfb2e71f098be6fbed1ae6f3f24fe6e89c7ce6bbc9f1e6b66251e61716b5e5b5b80ee5812b16e572aa0ae561df82e512dd76e4fae3fce4c795ff
  | 5, 15 => 0xfff559c0fff546feffd4a418ff2c6fb0ff276191ff0348d7fecf434afebdf340fe8fc3e9fe27bc76fddf8259fdd810d0fdb93c9ffd6d6071fcfba05dfc6186b5fbe348bdfbdb80f8fbc0e648fb6f9a00fb6825a4fa9a59e6fa6fdb1afa345dacf9c171f4f976a77df910045df8eb190bf8c51329f8969645f8966575f863e86ef789a950f75bdc30f6e5f8ddf67c9d64f674c3baf618fee6f614f7aa
  | 6, 0 => 0x7ab7183073894f406f83de606dd16ef06b58a87066ea6de06433fe1061c78fe055869790547c13e052e3160052c7e410507489e04fb3e2204e9a550049f74ca04591dc2042a54d8040f80c703de457103d7f8cc03c71d9703c11eb903b8717803ace9f2038d2775038165340377ae3703605e700322b61c03110b9702faf5b502edbe8102dc252f02cefd8702b7d749029f703e028215af02700504025a554802524f20024a52df0246cc45023ef854022e44e3021182490200437101d0fbc6018699b0014f3987014cd4d701035ad000c943e900c4a1a600aee6f40099ec3e0097915e00804d26007a1d5300791de0003e4e18003c1023003124ea001e0ce0
  | 6, 1 => 0xefa381c0ed4e76f0ecf6e900ec7157c0ec47a2b0ec102340ebf50cf0eb15ea20e926d0b0e89c5a80e7c98f80e3447020dc7bc530dc563830dbfd07f0d77d8f00d5e10590d3fe20c0d2df6430ccb26cc0c4bebe70c47b4d90c2a4b9e0c21fd6c0c107b9b0c0803910bfdca730bcc30420b735fcc0b6b61cb0b52e2f00b4295140b0f3f790b0410e40ab5c2050aaf61a90a9320ff0a89d50e0a79a3b80a53ab1a0a4fc0600a4f53280a3b91c10a3a35b20a14032d0a0ad1a009fa3b3c09cf3cea09cbc99609bd739109819c360962b23b090e07d708e0223e08df29860893e08408748adf086023b8081791560811f40a07d90c7207ccfd6307c3c96307ac7e18
  | 6, 2 => 0x16eeaed516db15e016dabe0e1696a5e51689283816533cf2163977931635af2f1617511115f6abcb15c9928415704800156bb30b153e93d1152cb99514faa96a14f4359e14d6c0b414a6b234147854be145fc67613d1ffbe13cb471613c49a1a13a671bc13864cc213665c521352313c13403cda12fe080012f7772312de21e012d6d15e12c3ee3b12c3d84512bc9db9129b6c741289c15e1221a5af11dbd2fd11b3239d11927a61114edfa1113740fb112b33e11117b2e7109eab7a109c79651085cab8108384e31065859a1060e4031056e1ad10180a891014f0030fe011240fd06be30f9a827a0f8070a30f5f90020f5d690f0f4f573f0f31ae2c0f08354b
  | 6, 3 => 0x20430dda2034f99d200db0151fddea591f804df41f59c6d21ee0c0671eab9a841ea884c51e719cb11e4913e71e2da31e1e2578691dfbe5ae1de3a4631d7dcd411d6e3bd41cf4bd0f1ccb16c31cc1b02d1cb44aaf1c99ffdf1c719a5f1c51c69d1c1870671bfc2b8b1bda94ab1bb8bd761ba8a5fd1b9f9a8a1b87f9fe1b6ab4221b58d5fa1b53b8ed1b3fc8261b3b08b41aa9914b1a61ca931a5d71ed1a5c81601a10389d19fc0b7119a3579c197571e3192327d0191b49bd190d3ab418e2385c18dd5ed618ba295f18a3883d1887f5e71869743c184f4097183709d6183175cc1815f6ca180b7bd418080cfc17e11bd01744e1391728e25d1708e27a16f4f1b3
  | 6, 4 => 0x28923e7628875f4128780ad1287443b8284bd6bb283f0ffc280eff9628025d7a27f4980827c7d64027b612c727b58169275fe89d274ee70b27356428272a2aac27170f2326ddfe1726da74fd26d509d226cbd992269d1cb72682e91225dff1a225dd97ca25cd91e925c4d8fc25a93072259f071624fbde3c24e1304724804aeb245cbb2f245b27c42454684c244c97b8244c32be242d345e2422b30724054e8223e5580c23de2f3423d2b7f3236d2b7b2310a49c22afdb28228159f92275b3f722724b2a226e183f225869e92226e0be22082c8c21ce839f21c533dc2180509a217945442173e295216887d12106a6d920e240dd20c65b7020b8d2fe2083d69c
  | 6, 5 => 0x31903baf317f27453179e0ab31400558313f26a9313e8e2f3135faf830ee27fb30e6c2f230d2d2b930b8edaa30a0eeab3091e62c3082f97a306b17a930285a692fa2c17e2f95c6212f7892332f0ff4d52ee013912ed8a2292ebe6e842eb53a842e34f4f02e311c4b2df2fc7d2dd47be92dc853b52d68b5bb2d6017ff2d45653c2d3db0672d2776ff2d0dfcc72cc1ee642cbf116c2c98af402c59d6092c2c39392c1def622c1b1cdf2c090a342c05bffb2bcd33432bb8449a2ba4ba782b75988a2b66a2db2b5bf8922afc17e62ae7f32a2aa7dd452a9cf2172a8f1e772a2949402a1df22e29c2f99829b01c522995caff293ddf2b28f42f8828c26ce728b13cd6
  | 6, 6 => 0x3afeb71c3af86a773aacdd543aa5d2783aa1d6df3a8777d13a6bdd0f3a140ce93a0e7cc139fc54ee39fb008b39e55ccf39e241bd39cf7d0b399e8c8039698e96396619d13920b51c38fba47c38dcc86a38c26d4f38b5261738a70b5b37b848e43729dc8a36eee70c36b45c2b36a95e29368ba466368124e93657f3fc3640c86036284ab635ffb1fc35f4f3f535ce07a035cca6fa35a7ee4235a118f835761ae2352aeadc34b93686346e05463415e35133e6787933bd52de33b8d4e93385ed6e337a0793332cce433323789c330e4dfc32a114d132798afa326207383251e721324454113224773a3217f7b031e70e6931c6d5b931c5221731c166cb3196e62c
  | 6, 7 => 0x4440e88144375dae43bfef7543a5bbd043717779436c7203435e88354330ed46431d830342f5873f42c8d91542aea5704290548642796b1f42749a464210332a41e0a938418c2a68416dcc4a410799a840ebb71140d45cfa40c6c33940a20de140189f90401252eb400ee1463faf2d033f94fc8a3f8dbd3e3f73862f3f5ae55d3f52dcb13f4f1ab53f4634eb3f3265b53f2c01463f1df3553f0767eb3ef97e1d3ef1c8c93ed527903e6352d03e3a45a53e3487233dc59d663d6474d73d2191013d141cf63d0dcf9a3d08c2323cfffc8a3c65f63c3c61b9213c4f2ad53c3457d83c2338303c111c863c031f573bea60893b707c193b661e5d3b4790963b11d2a5
  | 6, 8 => 0x4cc417924ca784284c7a90874c6993d84c5d22124c4c80134c0783024bf6dd5f4bae19204ba5a00b4b9682884b8038214b74c6624b5132854af8274e4aebb8c14ae228234ae1062c4adeac7c4acb106d4aa7bd6e4aa5547e4a81fee04a6800534a459e6d4a17e8ce49f5ec3049e47ad249cdb59c49b85c3249a9e39049841e574982a7c34957664549264d2749022ce848786fe4486d09e147f817fa47cf14f847ac06ec4791d34747839132477f15a44713af8846fae44246de753746753d42461aa9c74615388745f286e445e4ebd6459eca234599d24e4567011d45613a25451f143f448b570744849bb644708d344464b83a446252e644608fe244529305
  | 6, 9 => 0x54cfd6d554bfcf7e548aa4c7547855a8547163f55466fb4b544b831d54492ff9542908ea53de725f53d4bc5a53bdbaba53a251f453a151a9539b272b53937611530a880c53083dc552bd04125283939152742a98526039d1525d65c1521c980b51ca9d7851a7f7de518a336f5185c151516ce15b511544f2510f05c350db4b9650d63ce850c3215f50b01b5950a428ad509c931450589bdb504983f15024e4144fe99cd84fe572994fd6814f4fa054fb4f6a970a4f45e3c44f3f09084f3d47dc4f0d04124f08f1d64f033b524ed642e74ecb40f34eacbd964ea7b8924e67560a4e4954084e42197c4e0f3d214dd713ec4dd5ab314dbdef234d304ba04cda2d65
  | 6, 10 => 0x5ba474e05aedabc05acf0d6c5ac5be6a5aa854365a8e20915a82c2c75a6a74535a66700e5a5ce53b5a53a3d95a3116475a184e0b59e94cfc59c9c2e359a155e659852fc0596afc1b59536b555943879a5940cbb9592c190158f21bcf58df358058dd5fc058c60c1d58aa7b6658902213586c49c858649411580a651f5806309d578e130c577b56c357714ac05769955f57227ddb57226b93571f52dd571bd677570672f656feecf056da9a8256baafed56a4f5cc5692bc1a566a0354563f6954562d6b1d5613db52560165f655f7db2355e3307255d25bae55ce76bc55bbd1f455bb0108559afae6558f96475566d88f5534e2d8552838bf5527753854d05876
  | 6, 11 => 0x63cc237f63c285f863a47331638cc47f637e0c0a637a47b4634eaa13634ab0e46325c8f963237c1363069edd62ec7f2c62c90edf628f1b6562457c06620864d56207ec0861dfe47861d03b1d61bc0a1561aedb276182b0ae6140885b612482d9610874d860db804460b7726e601bc7b65fe86d305fe4ca0a5f987c7c5f869b765f4afebb5f18966e5f12804e5ef32aa95ee665c65ed873995ed6a2bf5ec8352e5ea031945e4444f25e2a114d5ddd94295dd747845dd006335dbd83e25dae20ab5d796c975d68cb145d5db0445d56fffd5d0dc3c55d011f1d5cf08ee25cbf78c15c9d305f5c82e8a45c4907235c3e13b85c051cbc5bf4f6425bf40d8f5ba866b6
  | 6, 12 => 0x6cb3a3c46cb372506cb204806c8c8c7f6c86863f6c7bf11a6c6329846c4a227a6c2fe09c6beba3996bbfe13e6bae22e46b75fff96b6a70466b693e616b56a6106b28cecf6adaf0ae6acbee926a8eab5e6a62c8326a509f886a30989d6a251186699035ef69788b91693b3d836933765e691bd7f068b0ad5a685ead3f68448d2f68111a2b67eee85b67e92cd567afbafc67aa494b678e1b8c678ad3116783373667634c71675a4034672809fe67224d49670a1a2366d017d066c21aa166985b8c667275d166643a24665eb0ee66290ebf6626aa26661b1190660d30a965a374046581c43864fd9dac64ee17b564c170e46447e8aa643343a363fd869463f25c0d
  | 6, 13 => 0x73a322927374cea67336ac8b7332d73f7325903173239102730ad23472f210f172dbea2872d7a69572c31f7b72c2b7ec72aa1fde728e10427236588e721f9dd3721e3a547219951c720aca8c71c6442371be67f0719707dd7195e1b971723e4e716771bf71564c17711da46170f01f9870d5ebf370d51d3970561bff704f0840704b57ba703c87006fbbb0286f8ffa6e6f8dd8e76f7fd89b6f7eb70a6f524f406f149ea96ec086196ebff4bb6eb5a9a06eaa892b6e8fa6f96e8a1b9e6e7e90fd6e77e1796e59f2806e4f03b46de57bea6de4b9b46ddf7d246dd0f4f56dc9cfd46db48b046d80e2086d7604856d66ae636d610c7a6d3395906d097e846ce0ba9a
  | 6, 14 => 0x7c31c6cf7c0696927bfb40777be4219c7b988e297b8fa49a7b26855a7b1a75217ac62d7b7a9215697a8ce3ae7a7026017a60f2187a37419579f9b19779ebcb4579ced60979c3ddef79b74ae3799fcf4179970b207968276079380339791f18da78d1f8d678d1490b78b39ca478a1597e78a0d673789968ff7886a019783eeb3e783d7976782572427824b79978015b4077fa506d77ccbcb777a944a977a18c7a779b477a7787ee5d773a6b017732cdbb76dbc43776b32d597672fce47651888a762fc3d7762d2b177601ee7575dd2f2875d0dfab753af60b75312fac7500ef3874e14ff774a4183374707c59746947af74615002742b5d2274206e3573f3ac3e
  | 6, 15 => 0x831070d08309a2e3826cac618255682982408e488229b95a8226718482092a6e8202ddc981fe2b5881f9508681c6e48781b750a681b3fe7e81ac4a3181a4f73c81530987814e565c813d4923813a701481267d0f81117c4180f1761f80ed3c3280d06f5b80b7ab8b8092c70780853a45807eb3f8805645aa802b286e7ff0482a7fcce0a17fbd10297fb1fa867fb17ead7f8193347f7038d77f2b37937ed8e3a27ea7f8b37e7337d27e3954d47e3421337e0eb4627dff89157df95a5e7df05e117dc654b37d95aeed7d76d1867d5b7e447d0acbc57d011d587cfe73177cfc66f87cd87af27cc657cb7cac72297c89c1b17c4215b07c39c6a67c355e2e7c33dd85
  | 6, 16 => 0x8c75eee68c459b858c44f85a8c2c90108c13f2388bd1c7a28bc0ed918ba2bded8ba119c98b7cb93f8b694c0e8ad5df288aa7806b8a68fb878a3b60988a365e5b89fdd09a89d8032889d41724899ceb2b89883cf1897cb4b38963fdcf892a728788e0a702888e5574887f506488523ee1885206a28843c1e187bc4a6487b49ac28797c5db8784056b872b5607871085f686f9889486db7be786a7f61686a5269b8661dfde864426f9863cd9078603f16f85bbad8285a4927c858d86bf84f7d11f84e26eb384d010b884c2d98484b257af849d7f9d846ff4d1842c0453840c3d0f83e69d4c83deb7c983b350cc8390af4683478b548332bbc38326231f83174f0a
  | 6, 17 => 0x93a8602a938503d99367956493597e919339a36f9323bc3492fa8c9092f2d23f92c6e9dc92adb9a792a7c532928aab73925ba5d79238589192029aa091f62c1391d583bf91b52c2791aab1729186e1b9917d56e6917d255f917d16399134e3a79130b64c9122667690dd504e90da767690aa02729070db0e904e32cb9046e2499025f7a99010ecf49010b6ba8fde160a8fdcac138fd40b788fc48abd8fc0416d8fad12ff8f8803a08f79c49e8f5a258a8f1336098f028b4c8ed1f2268e6810778e21fa4c8e100f488d8b89ce8d7e17158d514d4c8d50220f8d324eec8d27fdf38d251d198d2310148d181b478d0c5e4b8cbf682a8cb01c8e8c8cb3948c8662a1
  | 6, 18 => 0x9d614c9b9c764aa59c4ac96a9bdc24cf9bcc267e9ba1cf6a9b98809d9b6d1b029b55f66f9b53b54e9b3113c89b2825a99adf2fac9ac5675c9a3ee2869a1f5ed59a0a10ca99af8d109999b508997e9dea996aad239964d93b9935f85d992d3a149919fc3c990c615598ca0cb698afd91198a98f7998a4e638985e433b9858100d982623249803533a97cd94b197630f2d9713aed49712c3bf9709678b96e0f4a196abab5c96a0ca2d967464e3964cc94d963660d1961ae8a396139c5496026e0f95f5d45295a71ac1959fed979595c064958ea3179562db979553dd50954c8cce94f2e2e794d0ee4594cf060b949fb246947513f2940885de93fb6a3193b0ee00
  | 6, 19 => 0xa81cb89ca817ee30a7fe98aba7f0db58a7ce71a2a7c0affca7b7b271a7b2b2cda7a39fe5a724fb4da710d560a6ff8d25a6ef3d5ca6bd2373a6a2efcea69a4b19a6294248a5f3b462a5e2e6eba5d61b4ba5c3a05fa5aa8d49a5a1cebaa542467ea4b6ada2a487200ea46842a7a41bde6fa3f876e6a3c9ec13a3176e09a2ea9ca4a2860cc1a258f19fa1d6a737a1c47937a15fa5f6a151b45ba1233da5a102bb4ea0f3c04ea0e12063a0dd3c66a0973221a091896aa046b7b4a00937389ffd8ab59ff97eb89ff26b249f8c3ed99f797d319f1010669f0c31ac9ed02ca79ebe60459ea719659e7de89b9e5b66339e3a46d59e1cfa8f9de48b7b9de28c4c9dafafae
  | 6, 20 => 0xaf5dab68af4377c3af291b30aefefbd7aec03f88aebb7b91aea60be3aea0711aae6dc639ae53ef3bae3f9f96ae242dbcae2366cfadffad69ade83529adbf038cadabb50eada1a0acada11da5ad9df2a7ad1d5fc0ad174729acb72d1eabc43c6aabbfa781ab9bb8c1ab689564ab607bceab4e769fab13e55cab07f9e6aacd86cbaab7463eaa8edb56aa5c0cdcaa591d65aa4601dcaa401dc1aa0a6698a9fff9b7a9fa7e16a9eeb961a9e9d91ba9e7ace2a9e75359a9e32997a986dd8fa96ded2ca912d827a9108defa8f34a0ea8f187ada8ec2a26a8db3933a8d54829a8d2894da8cd4cbfa8b855a8a8937759a83e1d7aa836089ba83221d5a82ef62ba82b803c
  | 6, 21 => 0xb860bf69b813d797b811e7cab7fe2bf0b7fd65b9b77b1934b7624c2fb7261a46b6f53a3bb6ed2802b676678eb65ec4c7b655d6a8b6181962b5fa0f17b5cf76cbb5a15a81b5929be9b56e4836b5597706b5571363b52f260db4db6847b4d44326b4ce5c24b480edc0b447f6ffb437223bb4196f14b3fcfd5fb3f0be14b3eb2decb3bd4ee5b3aa335cb39921d8b3835d26b36f9c8bb36ca35eb364f025b30b15fbb2ee7337b2828096b1947f4cb17974d5b1787c15b178269cb0e96bdcb0de8765b0d5e014b0d35c75b0cd9e96b0aee1d4b09cb72db096edd5b04c9815b014c865b00f2cd2b00f0817afec4bc8afbb20acafa604d2af97cc46af6a0ba6af5fea50
  | 6, 22 => 0xc0aa4293c0912a16c01d9fcdc01b3262bffeded6bff2d5e4bf98b147bf6b3dd6bf64338cbf51e56abf2a503dbef1a836bedf19eabeb7d13bbeb4d141beb385e3be98f3a0be77aa93be576b4cbe5107c9be4b8545bde63789bdcc9f60bd7d7036bd5cc3abbd49a6bdbceef260bcd3d21fbcc4d868bcb645d6bcae6c45bcadfe26bca837e5bca29dacbc78e1afbc67f6b4bc611c44bc4a469abc45387bbc2b5e53bc1f6366bbf08263bbc75647bbc0772cbb6cb77fbb2ae187baecdb52badb80f5bad3905dbac4576aba2e0454ba154586b9ebfdb1b9bbe0a6b99b6116b98f78ecb98d63e7b97c90eab975d9d4b95e2719b9319cd1b8d0b775b8b12a81b86ec807
  | 6, 23 => 0xc86b4abcc8351970c7f89a99c7dd8fa6c7ba06d9c751afdfc7466954c73777c2c7342820c7322ae2c71bbd82c6fe0feac6e3dc45c6dd3ed3c6c902f8c6c42715c6a355a6c68b7780c67ea0e2c65cf3cdc63a4ff2c635aae5c5c844b6c5933e73c5595988c53f25e3c53e9485c5178a1ac50e6bb0c50e46c3c4c1bcf0c4897f23c4808260c449b549c4050c30c3acbcdac3a4deb1c39ed30cc38632dac34439f8c3311e6fc2f6d219c2dcb4abc2dc60e4c2d2d611c2d21151c2aa6df2c29ca9f3c281578ac233ca6fc224e873c21996cac1e0f93ec1d545dac1d246acc1d0a0cdc19c88bbc19aa5cec18f1de3c1896d32c16b656ac1322b3ec0f30e58c0f1515e
  | 6, 24 => 0xd2ea5ff5d2bf3f61d2b5907fd2a75d87d28d29e2d25a1b65d22f2aa9d220f27ed206bed9d1ecb60cd1db291ed1cd36f1d12c9684d1031aafd0784eb0d04d39c8cf7bb6f5cf5406a7cf4fe8d5cf0cddbfcf0ace5fcec87eabceb87d08ce7d3e72ce35c959ce33356acdf50f7ccda6e55bcd9c3ee2cd80acdfcd584618cd24dee9cd242b7bccc78c6cccc2304bcca725d4cc7d14fdcc6c1123cc4b5954cc286e7ccc262de7cbfd0571cbf24d8ecbdc7b1fcb5fefc1cb3f5396cb16f860cac213c4ca9b2298ca724c08ca2edb65ca21c25cca141635c9bafee0c9a42ffbc97b5766c97375c8c9342cacc91e774cc8e6da34c8d59dd2c8be71d0c87eebe7c8715b05
  | 6, 25 => 0xd9ae5facd9953e22d98f109ad96cd9c1d95bdae4d9590bb7d9389a88d923f0cdd8f9f269d8f798ded8f46de0d8f05335d8d7290ed8a1bf30d891550bd887ca38d8817d93d86d1c1ad82ae9fbd818a8f8d803c9bdd7f28967d7d9d4add7a391bfd79d4208d79d2005d77e5052d74e8f35d72b9a76d71dfc60d7063986d6f4df29d6f233fad6bbeb17d6a9c838d6a57379d6891069d68187d7d66ed3f7d66e6174d66bc8f1d61a8c51d60931f4d5f1b1f2d592d5bdd523e24cd4dd58c8d4928ec6d48f63c8d486296ed48167f6d44e62a8d44aadc3d445fc70d444f47dd43554d4d4022cced3f85e69d3df43e3d3cdd285d3b39ee0d3806238d35ddeeed3461684
  | 6, 26 => 0xe1a6455ce19ab79ce17cebefe17ca09de156680fe114841ce1040cefe0e79b51e0ba0062e0ad8e9ce085f5a2e071d88be06fe6dde01fb75ae0012ed3dfcfc096dfb58cf1df984150df6913cddf62835fdf12d7b9deffae4adef71fd7ded32478dec31e97de951b35de724b62de650322de5e01b9de421236de3fdfb7de1e2226de0267e6dde6ab5cddc12aa4dd617b6edd4747c9dd1e0fa6dd183fb5dccb1691dcc844a1dcbb78d1dc829139dc75d3b2dc488484dc36fe01dbfa20bddbc3e589db9018d5db6b439edb5cbef0db38a8c2db1b73dfdb10caf9db095d11dadc5238dac4104dda8e9129da7f9669da6f8831da5e147fda224ee1d9f00b22d9d34bb3
  | 6, 27 => 0xe9c44732e90fd01be8b55c9ee8a532d3e86e1ee1e86d9151e865353ee861f50ae816cfbae8123d99e7fe29c2e7eb93b5e7e4b306e7d2d91de79e3ee7e7425405e728a23ce6f25596e6c332b8e67c7135e64169d7e616a4fee6038975e5f15ee0e5e9dcd1e5e6d50be5b5b80ee5b3cee2e5a13e82e55b1352e542d3c0e4ecff9ee4d440d0e4ca511fe4a7b7a5e480dc81e479f0aae469504ae4684a3fe445f68de4104251e40a2998e3f1a494e3ee7eb4e3ed41f7e3bfb9aae3be3b3be3ad3381e39d69f3e396c85ae3966befe380e7d3e36e3871e2ec55e1e2c39824e2bcef96e2a90823e280e6c2e2785c45e271450be271411ae25e28a0e24bb574e23b871a
  | 6, 28 => 0xf07fa42ef0558296f04cfc7cf007f65aeffd3db4eff69d78efe94cedefd6fd99efb90d7aefb49827ef9eead7ef8b011fef813114ef1e9d9beefb59eaeed1ad70eec746bdee94fa1cee763922ee48b486ee1b48b2ee05fbecedbb68a5edb2713fed66e41ced5bdda7ed2bc113ed1a66b6ece08e9decce13b1ecad9808ec9ee339ec8fddf3ec5c8e22ec4acaa9ec3005a6ec12b971ebcb2c98ebb96c76eb919360eb8c2726eb7c7417eb72fefdeb71f381eb6e3707eb5793e6eb540362eb4f8e0feb19990deb14a043eadc9b17eacb58ffeaa9512aeaa6d617eaa6bd03ea964fd2ea84f575ea750777ea746120ea68ececea623ca5ea341addea2b87a6e9d907e1
  | 6, 29 => 0xf80ebf75f804dedaf7e5fd6af7ddcfc7f7c18625f7815b18f77ee9b5f7570b67f72e65a5f7197b69f6c309aaf6a81424f685729ef6681867f65b8d9bf6188efdf6035c48f5fe4ee0f5f21234f5ecb87df5eaf40ef5c62c77f5aefc29f5783d95f55ed5b2f506a934f4f8ac05f4c72bf4f4c285dcf4b734dcf45bab0bf4075f53f3d18cc9f3c14eaff3b5a580f3ac6ee3f3a5d57ef397ec04f37d6d1af35c14a9f34d4013f3341342f332952df319df9df2ce1ae3f27cb6baf26aef20f23caf36f231540cf20acc41f1c3e60ff1b384e5f1a92903f1906fa4f167fb2af150752ef14a9113f113337df106cf25f0f44c6df0ed9ce9f0afd4c1f095a11cf0950fbe
  | 6, 30 => 0xff9dbde6ff9177f1ff8d2259ff793b59ff59d8fdff3ea369ff341994ff1c5b1cfec47959fec31a72fead95f5fea998f5fea8c4cbfe877c97fe8444e3fe577b4ffe54db47fe46b4e5fe3a3ee9fe287d3efe1d0b97fde7b07cfdb56cfefda5bf89fd9ef60afd9b3959fd791c12fd693819fd5a44e8fd561c90fd3bc33dfd218f98fcd1ef96fc89f3b2fc6186b5fc5b15d9fc48f48dfc39995ffc0c5c98fbe1d87efbad64e1fb6a26f4fb354d6cfab4a6aefaa6640efa9cb1f6fa81412dfa75f176fa6358f8fa488bddfa2b1cfdfa22727ffa20195ffa140641fa00d577f9fd2656f97e5facf96e662cf8d4b08ff8c743faf89ef29ef8265a24f8138db8f8138003
  | 6, 31 => 0xffeb6d59
  | 7, 0 => 0x27e3a8ba27486ede27170f2326f831bc269ef6b42659db28246f6b23246780ac236d2b7b2249aae021c2b7f921a2a1cf20fda0a31e286fb21dfa6d7e1d3ac5341cdefded1c3177671c0f70781b3fc8261afb6b131af51e6e19d0e52b198658c9183709d6176dd3851760dd5a16ad550e153da8bc13d1ffbe13c367f913c0a56111927a610fe011240fa80a5c0ed4e76f0e7be9980e50dca60cea776a0c21f22c0b063f8a0b0410e40a5f36790893e08408922b2d079c5f810713c31a06f5567006a9707f066ea6de064e77b905c2aad8059b929704e4426f04c1c6d7046f0bf603de45710322b61c02f294c302c8ced002709e6e0231b28e0211824900804d26
  | 7, 1 => 0x532044f953083dc552442b2e4f577b814e90445f4c28cb2a4ba99e664b2664564973cb5a4943982c483fbe5d47cf14f8479e5ac5463ad9dc462234f14581186144a985df446534ef44608fe243f7124542e8a93f42c499aa42b854e842761fdd4241a02e42191045410799a8400fa5843f689c733f5ab9a13ed527903e5066413d7dfc4c3d7cca673ceab78b3c7becc63baaec023afeb71c3abf37753aa4f8913aa3c6ac3a2dca3e39f23b4436a95e29362910ed34b409c8347e308a32abd2bd3270de8f3262073831e2157731d366d831c0a4733135faf8300f6a4c2f542f782f28a1762f0d06222d73b74a2b4844bd2b16e8f72aa7dd452a0579872932dee3
  | 7, 2 => 0x6fbbb0286edab9be6ec086196ebff4bb6eb4ab5c6e2182756e01e2966de3f2776ddf7d246d263ee76d05db7a6cf22bba6c5436476c3712706c329d1d6c14b6a06b6d9b446b56a6106b454bb36abf77966a06ef5d692e10a7676f7f17663d229665d3afb56560625b6553873964ee17b564ad2e2f63a6a73262ed09bc62457c0660769a7160490beb5fd736de5f12804e5ed873995e74fc5b5e165a3e5db7552b5d6f512d5d65a0475cee03945c49ea615ad9765e5a4d75225a4275b25a0805005996289b5970e6a658abad4b58aa7b66584fd6aa57f475df57e3e8db57227ddb571f52dd56d895a956438df5551d2ee9551d18f7550dcfe654cfd6d55496adee
  | 7, 3 => 0x9599bee09553c75a954c8cce94777ece944bf0cc93a6e75392c0bb259224df6791ef7f1791225c2090494c0c8f4bdbac8dfb50e08d8b89ce8c5f2bff8bf2a1508a68fb878a42b5d38a3b6098895fdb3b8936babe88d2dd7287e8588e87d74cd1873043c086d8d5ca86b568b9869f6fdc8672ae14863cd9078603f16f8399aa59838c081b826c9fde82092a6e81ac4a318175d60680b3046080acfaac802b286e801eba697fb17ead7e049ea67cd87af27cb261947b2b9aeb7aa7035f7a374195791a63dc788e3df5783eeb3e77cdffa477779b6075a9ceb274fac081744373fa73a3229273259031727d77ed725ca45471ec330e7185e1087171fa21704adfe8
  | 7, 4 => 0xbef1a836bdae4142bc5f6c20bac38cb1b8d0b775b86ccb8db7ee5f6eb52035ecb4d44326b3d306b0b33e5d05b2fba125b2d3e0beb14e5d99b1452999b0c76fdfb017b92faff00714afd47cfcaf70b01eaf4f0081af45221caeadde77adf37a74adc9bb53ad529066ab525bfcab07f9e6aaad0c3caa4601dca912d827a82ef62ba7c72814a6dc21d3a6bd2373a6a2efcea5e2e6eba3f876e6a3c9ec13a2103d09a1a05f13a1862129a13b8999a1388df3a1296037a0c687f29f1b11719eb9b91a9e3895129dbf802e9c14f6c19bbef4ca9b17ebb99adf2fac9a0bd27b997e9dea996aad2399324fa5992e50c8970843d39661eed3965447d7963660d195d4b45e
  | 7, 5 => 0xe7d6134fe7aa854de5da9ff9e5b5b80ee2a34922e25e28a0e2286b91e1a3ef14e0ba0062e096023fdfe6ef12df4f67d6df48f99fdf0d205bde3a0f0bdd52d087dd1e0fa6dc6253a6dbfaeb30db712f9fdaa6184bda886272d90bc9ecd8f9f269d891550bd887ca38d71382f9d70f8264d70844bdd6daea31d632c631d37d4eead1cdf8fbd1cd36f1d154f7b2cfe2c6eccf75fef0cda308cecb6151a6ca88070fca81c85bca21c25cc978fa51c87aabadc874e255c7af0354c635aae5c53e9485c5095a34c4a0223fc3e65e6cc391b47ec2f34238c24c3ed9c2251f88c220b0d7c1ead472c1d0a0cdc1975700c1896d32bfb70f65bf98b147bf95a6f1bf4c1bcd
  | 7, 6 => 0xfffa4457ff793b59ff53ef57ff3c613eff2f633bff286155ff1c5b1cfee96144fea998f5fea4568cfe24254afd561c90fd51f139fb295814fab4a6aefa86fca3fa5cabccfa317b8ff8e75a6af8ca36a9f4397aebf3a1be04f3763002f365db08f2afbcc5f150752ef0bb180bf08f8a09f0447a19eff69d78ef660529eeae1299ee700a6bee132a2eede69525edb8bde4ed450fd2ed2c5104ece08e9decb5009bebfc2520ebfa7e6aebea078febabc705eb919360eb83014deb33ae96eb20c6baeb082094eafb2af2eadbf83ce91abde0e847c2ff
  | 8, 0 => 0xf150752eede695259661eed382092a6e6e21827544608fe22932dee32659db280893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10820100800c8008804000000000200304c82010000040081800c8100804006098040200000000050018820103000c421081a906880c60200404c42010002464100800d0100804000000420600000000060018020100800c0018804006081c40200340802010000000001800c8018804006001440200000000020000000002000001044140000014206000000610300000000000004130081400809904020030041205
  | 1 => 0x1020710300000028418002001440200304062010018205100800c4008804006880c40c0000085103000220310080081200804006090240c003440a201000040310080012310818000101440200314c4201000140710080006038804002801c40200214c4206001a020900800d02048040068804402001400a2010000064882800c4028804000100c40c000080e2010018a03100800c9320804006401440200140c0201
  | 2 => 0x1820110080090038804002098840c001040e206000004688280011018818002001c40c001040a206001a04290300000210418000001420200214c42010000064080800d1018804002001440c00400852060018820100800100388040000182202000080e2060000c0510080085018804000001c202000000a105000006008080000038414006808240c001000e2010000405103000c9320818006200c4020041081201
  | 3 => 0x200071030000010040400648804020010406206000800310300081300804008099040c00204c42060002460100800c000880400288144020021002201000a00110300084100818006200440c002040a206000820710080101210814002801c40c000000210100082051008000603881800280044020021484201001a00110080006028818008018a4020024406206001a042900800c4018818000010a204000280e206
  | 4 => 0x18842100800c90388040062804402000440a201001920510080081018818004290840c00320812010010a0110300085100804000000420a0004840201001926010080012310804002000c402003400a201001080710300084028818004299040200314402010018a07100800d11008040064804402002144020600108071008004131080400420144020010406201000004208080084008818006201440c00000c0105
  | 5 => 0x6288080000200404000018820c001440a206001020710080000008418002881c40c003000e201001020310080081028804006080440c0020006206000004288080000038418000000c20200000c9106001200710300085018818004281c402002140a2010012262100800c9018804000008220c00324402060000040880800c5028804004281c40c002140a206000826090300085008804008010a4020010440201
  | 6 => 0x62883000c9008818000010820a003040e206000220710300081200818004080440c003040a206000820110300010038818006801440c00304412060018a0110300010028818000918240c0024002201001820310300000018414000008020c00304c8206001826010300000104404000010a20c00000c8106001000710300000324404004001440c00000c4101000006088300000204418000000c20c002440e206
  | 7 => 0x10020c00000c0106001a00110300011038804000881440c003000e206001800510300081008804006401c40c003200a206001800310300010028804006400c40c002000e201001220710080080028804004800440c0032002206000a207100800c9038818006481440c003440a2060019007100800c5038818006480c40c003140a206
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xd090303070c0307050b07000407090a09010803030203070706050403020100
  | 4, 1 => 0x160b03121507020b140303040e0303031305000b03120303021103100f0b0e05
  | 4, 2 => 0x3030e150303001e1d030b03020303050b0b030b1c031b1a1909180317070307
  | 4, 3 => 0x70201032202210304200003030407180201071f03
  | 5, 0 => 0x302f10082106031d060e0b2e2d2c061406082b03212a2928272603251e241923
  | 5, 1 => 0x1b3d3c3b03013a0604390b1c3803083706031903033622350b2434071d333231
  | 5, 2 => 0x318034948473410460345441b0b0d2e4318032a0b362f1d42410622403f173e
  | 5, 3 => 0x57265655035403062e53521b5140500343084f4e220326070b084d4c4b4a0b07
  | 5, 4 => 0x64631e6261082f1b0b4703601d5f5e5d1e5c131d5b073a1d035a0b5958521f04
  | 5, 5 => 0x4b08106a57690603434208680b67031d632f1d0a06662153651d424934180b10
  | 5, 6 => 0x71f33706f4e061d1d101c1b083107080b4c4f18132b2f66086e6d07106c6b03
  | 5, 7 => 0x4e061d3d1d52033a03244b410324720807083f012d370b481b41080b26710e31
  | 5, 8 => 0x771d4503607675635a69650308070574451906036018732607043a0b08014005
  | 5, 9 => 0x111d1d081f110618030a214f107a1d5908216808260879030b37070578035132
  | 5, 10 => 0x16006661b2e2f177e0308227d02087c07033a0107410e487b074b4703110b01
  | 5, 11 => 0x8042683032f2e2f61180731086b2f086a8281105d1b090b1d807f4b077f3003
  | 5, 12 => 0x57850880520501432d331110310710481826840307633404031d08036f08570b
  | 5, 13 => 0x803108881040101807185336633a0146198760450e09185208241b0703864624
  | 5, 14 => 0x5e663d0326194c06220769060b1b187e036c893d02031c0303250307082b0379
  | 5, 15 => 0x8e5e224e8d573407358c0a0a4403698b060308080e098a01132745442b180537
  | 5, 16 => 0x39108192f0c4003030b539045108f52030b401d5322281e6d01572522094617
  | 5, 17 => 0x303040144950776600b1e5a2e2f943d925e6519101b27070140930292032977
  | 5, 18 => 0x457d1b0c0344031b4b411d08069a4c990386980b06973d9626571d182f440377
  | 5, 19 => 0x2d475f606a36030303089c2447404737299b5a2d0a317b1d692f530595660831
  | 5, 20 => 0x55031d0a947010240b03462a1d0d1d316003600749039f9e189d2437033c090b
  | 5, 21 => 0xb3855034f2201044968529108190e090b5a53393f4891331d6a42a00b100703
  | 5, 22 => 0xb035e06102d064b31a2a1190918570a21488d3d4f955e07304c240330682a29
  | 5, 23 => 0x1b761b523e1907300b253da555010b100830260803392437a4162da36347361d
  | 5, 24 => 0x5291030703220b4fa6032f031d1b1fa03b071d2f070844071d1d07101d1d080b
  | 5, 25 => 0x40b83035a24060757a918334f083668a847110603228b13310809071046a70d
  | 5, 26 => 0x33271f22ab313a550807182e443359076205103a36081d92340c3eaa4b33a151
  | 5, 27 => 0xad951d061808535e6906483a2f35ac48790610041e073024341b4203602f015e
  | 5, 28 => 0x24060766012d4f08060b572b041d08320803030b1d58061d6d1d310b052b2f69
  | 5, 29 => 0x18483a030ba3afaea1081f0318330b993748070b6a1b4e1d94400537035c051d
  | 5, 30 => 0x1d0b263c34464f2e2431034c4b10076d451d2f2a29084b2c0608430307521b8d
  | 5, 31 => 0x61692e4709101a
  | 6, 0 => 0xb208b1b4b3b219071d10184d47b19e9d24535395556c181808101d06b0184718
  | 6, 1 => 0x48b2b21d03ba1d493e1d95ba47b9107eb81831b203b70710b61860b31010b549
  | 6, 2 => 0x55be4607481dbd03791d18550b531d0403b249553e47031024bdbcbb606cba08
  | 6, 3 => 0x8181dc2080bb24904495305490bc1c04d5303bf1d0b36b1461d067e034b4c0b
  | 6, 4 => 0xb3e4848c2557e08c41d497ec3181d38bf07b1421d1007102e060b550b183e08
  | 6, 5 => 0x487e2fc31d1d57ba6cc41dba08030b7e0b18c6c5083e08493e101d08b348053e
  | 6, 6 => 0x834649064736c110c208530b4d18b018c753187e3331b2c6a2b2bac407460b2e
  | 6, 7 => 0x1d47a5c93e6cc1097908066c27081db3c9c1b20324551d08554dc853a425ba47
  | 6, 8 => 0x1d081dcb3e4b7e18b2101810b81d10031d1008caa74d081d06a9556c18c67e6a
  | 6, 9 => 0x2ec42f1d6c1d11a91dbf550622cc4ec41d3e03060b3c3b18534953032f18a795
  | 6, 10 => 0x5e8bc453096c03033e4903b183031307c146a70d5306531803031d032783a6b2
  | 6, 11 => 0x8cac35608081d955718c1181db2477e10106cb5b0b1553e470bc6be10274307
  | 6, 12 => 0x1d07cd6ca90b0b3ebf1dbe55344855b2be064918476c18bf60184783034c05c4
  | 6, 13 => 0xc4474746106c0bca7e07035303041822c91d183147076cc84d5579b208b11048
  | 6, 14 => 0x8063e1d3ec8ac3e53180bb10549077ec9185508a93e046cb008080307cd42c4
  | 6, 15 => 0xcf252e2f08adb2060bbfce48083e083118b249c35e1db249cb18a70b1d10104b
  | 6, 16 => 0x7ca1dbe1807556cce4818104683b224031dc8c41d07b11d55b0d00b7e531d10
  | 6, 17 => 0x551d0b9549c80b46834dc103070bc403b31808c118a7d11d080b476c0347b349
  | 6, 18 => 0x8036c4753bf380308480342bd0bbd5510186c46d253be1d060b551018b3180b
  | 6, 19 => 0x188da704cb18065361d56c1d49355306c818080b061dd455186c1153c95310d3
  | 6, 20 => 0x1818bf101003b10bb0d91d1818ba55cda918d8434d181808d743d653b118070b
  | 6, 21 => 0x16c495333311d1ddc4cc11d187ebfbab155dbc96c7ec84505c31d251d11dac9
  | 6, 22 => 0x1908ba24b21d18a708ce48454749b110071d1d3e08c40855033408367e1d1107
  | 6, 23 => 0x810550bc947c40455be4d1d4d46181d18ddc8b2bf1803496c1049474bbd550b
  | 6, 24 => 0x6c18530518a949a9c81d081918030355226cde076c07181d08561db21d2f4918
  | 6, 25 => 0x8531d070346da089aa74607b3c8103e661866533e431804be10481d4b471847
  | 6, 26 => 0x1d18b2b26a181db31855184c491805b1b2c8b340b2bacd10042e7e2fbe03da7e
  | 6, 27 => 0x6c4908c649535308b283beb2556c450725051b062410c811df0308b155b1107e
  | 6, 28 => 0x818480bbde008550849087e030806c2107908104d4949c1c327b1083e080318
  | 6, 29 => 0xe249b3183ee1b1be55bd1d18491818ba0807df0301531dbe0818b1c41d55c3ba
  | 6, 30 => 0x471de36c66c14918476c550608b15570c26cba48100b490b6c6c58460303bf0b
  | 6, 31 => 0x95b1083f1dcd3e10470bb16c47be10b01d60c8101e5c6011e4c43e0703c61d07
  | 6, 32 => 0x51853671dc2c96c1d491d3e531853b25349b256030b7e0b6a4355c44d04106c
  | 6, 33 => 0xc61048a7186c6b100b7e07c410b218b1181108c6a7b310ba180b551d6c4c071e
  | 6, 34 => 0x6f1bb11d0b3ec37e1d1d1d1cbf55181808df104da9e5b14c0818550348b11848
  | 6, 35 => 0x4818490b5547ba18b104c1081803c418c1e67e10ba49081d3e6c087946ba3e04
  | 6, 36 => 0x180508bf03050308a7cb530b100b6c085e60b1b249103e180b48ba181d186c08
  | 6, 37 => 0x47bfcd4d181d04471855c46c6cbe03065506b1181dc846b107c32e2fc21de7c4
  | 6, 38 => 0x86a07751810106c7e533ec61008df05ca6c0718b2c40bc4a91dc155ba495307
  | 6, 39 => 0x821a9180b034d03c642b108bdb1551018041dbaca0bc1b210553e071d5507ca
  | 6, 40 => 0x3e2257c41d0349c10653b108bf0318101d1ddfc949181db1b255c34db30a49c1
  | 6, 41 => 0xb1556c0b0ac42101101806034708e94d1847e8ba490bcf10106c1d7e18084903
  | 6, 42 => 0x1b6ceabf1d6c07e30110c401c23e10491803b10ba7184d25074d0b471d630819
  | 6, 43 => 0x8553eeceb183e46ba081dc46c491018b0c418b36c53cd1047b24946601d0b7e
  | 6, 44 => 0xc8074910070648bdc649b23e310855ca104608533e08070b070110cba718103e
  | 6, 45 => 0x46b28355070b1d08ba4918100b95571db0d808b21808a9181d0318b2533e0810
  | 6, 46 => 0x6c08071d6cc93e1b060bdc10baed55183eb1be5518434255bd105383490b08ca
  | 6, 47 => 0xbcd031b03361d46c91008b155031d18cb5749c64c49ee18333118b13e187e1d
  | 6, 48 => 0x33ec4013e06536cc15308180b552725c418106cb14524bfb2cd425510be49cd
  | 6, 49 => 0x3270bb1550b4db155efb21db295480b0355186cc90bca18530b9508c6101847
  | 6, 50 => 0x496c890580da0b104955cac2490346f03e031883be2a0b49c81003b155c61db2
  | 6, 51 => 0x7ec895c9033e1d0b1df1b24703c110ba18b04349c1530705100b10c6ba0b66c1
  | 6, 52 => 0x83e08b1556c7e0806f243bd555653183e6aa7080845c3474db1499555185507
  | 6, 53 => 0x318c40b0755574c18494910c2c4b3ce482279c4340b075349da031d10df0608
  | 6, 54 => 0x53901003331945c8100ba7110718b1f353b3c408c61048c34d534b226c55b2c4
  | 6, 55 => 0x3e183e036c180b110bf40753c23e6c1946272f0618c4c46c03951d6c08b00753
  | 6, 56 => 0x18c14b4808181855b1479555b10b5548930b831080181055ca08221d3e031dc8
  | 6, 57 => 0x4907b218184924494946b20b031d4907b2b2c16cb11d5547476660b2baca1d0b
  | 6, 58 => 0x8c6a7c455c1be49f5b11d55df477e10badfcd6608556c1d084810b1b22e2f46
  | 6, 59 => 0x11af4e1bce6c4918084d0855c4010b6a0655be1d9508044610030308ca97cdc4
  | 6, 60 => 0x111d18360453460b7e03f71808067ef649311004530553c3080b03c2c4490803
  | 6, 61 => 0x105f0b3e186c363eb39c2447a9054707bf47033e3ed6aa03229b08c47e1d3331
  | 6, 62 => 0x18
  | 7, 0 => 0x1d101d180b1d18081d18b310bfc94710a9bac60b531dba1db2100b3e18c8c110
  | 7, 1 => 0xb1d1d100b1d1d1d10c91810df0b491dc8101d49f81810cab20718ca183e0b10
  | 7, 2 => 0x531d1810df100b531d4710b21dca10101818b21d031dc6f81810df1d1853c31d
  | 7, 3 => 0x8181d10bf18a7101d49c26c10b26c531dba1db01d4dba1db3c6c31db3c31810
  | 7, 4 => 0x10181dba1dca1d55b3ba1d1dc23ebec3c11d531db00b0b1010f91d1d1d18181d
  | 7, 5 => 0xb2b15518181d1d1d181d0b10101d180bc83e100b081818101003181db218c218
  | 7, 6 => 0xa75310100ba7101da96c6c6c0b6c4d18071d0b4d1d1d3ec118490b1003f90b1d
  | 7, 7 => 0x551818a90b1855be1d0b18beb1100b1db247180b1803101db3f8101dbf1d3ebf
  | 7, 8 => 0x1810b1551d1d5510bff81d1d4908bea710b20bc9106c1d181d6c181010c8104d
  | 7, 9 => 0x101d0b0318b2c9df1018c607081d1055c910b0104710101008be1d49c81d1d49
  | 7, 10 => 0xb01d551d0818bf1db018dfa7181d4918106c18186c104710b1551d10101d4d47
  | 7, 11 => 0xc30b181d07551dca18a7101d101810476cc21d6cb355491d10babe1d18ba49c3
  | 7, 12 => 0x10101d1d1dc20b0b491d083e3e10c10303ba0ba91808b1551dbac618f9100bc6
  | 7, 13 => 0xf93ef910f8183e0b18ca071da91d184d101d101849
  | 8, 0 => 0x1d1010101d1d1d1d10
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 3 => checkCutEntry dom_50 roots_50 5 s ws hint
  | 4 => checkCutEntry dom_19 roots_19 4 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_50 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 137 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 128 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 137 → Z 4 i = true := (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 (range_split z4_112 z4_128))))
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 320 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_320 : ∀ i, 320 ≤ i → i < 336 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_336 : ∀ i, 336 ≤ i → i < 352 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_352 : ∀ i, 352 ≤ i → i < 368 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_368 : ∀ i, 368 ≤ i → i < 384 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 740 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 736 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 740 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352))))) (range_split (range_split (range_split (range_split z5_368 (range_split z5_384 z5_400)) (range_split z5_416 (range_split z5_432 z5_448))) (range_split (range_split z5_464 (range_split z5_480 z5_496)) (range_split z5_512 (range_split z5_528 z5_544)))) (range_split (range_split (range_split z5_560 (range_split z5_576 z5_592)) (range_split z5_608 (range_split z5_624 z5_640))) (range_split (range_split z5_656 (range_split z5_672 z5_688)) (range_split z5_704 (range_split z5_720 z5_736))))))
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
private theorem z6_752 : ∀ i, 752 ≤ i → i < 768 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_768 : ∀ i, 768 ≤ i → i < 784 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_784 : ∀ i, 784 ≤ i → i < 800 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_800 : ∀ i, 800 ≤ i → i < 816 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_816 : ∀ i, 816 ≤ i → i < 832 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_832 : ∀ i, 832 ≤ i → i < 848 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_848 : ∀ i, 848 ≤ i → i < 864 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_864 : ∀ i, 864 ≤ i → i < 880 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_880 : ∀ i, 880 ≤ i → i < 896 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_896 : ∀ i, 896 ≤ i → i < 912 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_912 : ∀ i, 912 ≤ i → i < 928 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_928 : ∀ i, 928 ≤ i → i < 944 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_944 : ∀ i, 944 ≤ i → i < 960 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_960 : ∀ i, 960 ≤ i → i < 976 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_976 : ∀ i, 976 ≤ i → i < 992 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_992 : ∀ i, 992 ≤ i → i < 1008 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1159 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1152 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1159 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560)))))) (range_split (range_split (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))))) (range_split (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 324 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 324 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 23 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 23 → Z 8 i = true := (range_split z8_0 z8_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

def isoMv_62 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_62 : Lower dom_62 roots_62 goal_62 10 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaa, 2, 3)] (by decide +kernel) (by decide +kernel) low_62

def target (x : Fin 6 → Bool) : Bool := (217295301875858600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130524__k11_aux

theorem PEqualNP.Outside.V_meta_130524__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217295301875858600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217295301875858600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130524__k11_aux.upper, PEqualNP.Outside.V_meta_130524__k11_aux.lower⟩
