import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130285__k11_aux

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

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa5a50505a5a50505a5a50505a5a50505a5a50505a5a50505a5a50505a5a50505
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0x55555555ff55ff5555555555ff55ff5555555555ff55ff5555555555ff55ff55
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xffa5ff05ffa5ff05ffa5ff05ffa5ff05ffa5ff05ffa5ff05ffa5ff05ffa5ff05
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5050505ff05ff0505050505ff05ff0505050505ff05ff0505050505ff05ff05
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa555555ff55ff55aa555555ff55ff55aa555555ff55ff55aa555555ff55ff55
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0f0fff0fff0f000f0f0fff0fff0f000f0f0fff0fff0f000f0f0fff0fff0f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaa50505ffa5ff05aaa50505ffa5ff05aaa50505ffa5ff05aaa50505ffa5ff05
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaaa90505ffa9ff05aaa90505ffa9ff05aaa90505ffa9ff05aaa90505ffa9ff05
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_21
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (5, 21), (17, 16), (20, 16), (17, 21), (20, 21)]
def r1sG : List Nat := [1, 4, 5, 17, 20, 17, 20]
def r2sG : List Nat := [0, 0, 21, 16, 16, 21, 21]
def mpG : Nat := 0x7f
def pool6G : List Nat := [5519116861440]
def xsM : List Nat := roots_21.map (· &&& dom_21)
def goalM : Nat := goal_21 &&& dom_21
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xda66e057c52c894e420580d811d50d73
  | 4, 0 => 0xda66e057
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xce2002288000330000c000c110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x461994cc66883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 22 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ad51e2b52
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e4c9f321b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_21 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_21 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_21 == dom_21) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_21 goalM u ys) : RunD dom_21 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_21 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_21 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_21 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_21 roots_21 goal_21 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_21 goal_21 := by
    have h0 : isConstB dom_21 goal_21 = false := by decide +kernel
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

end S_21

theorem low_21 : Lower dom_21 roots_21 goal_21 5 := S_21.noCircuit

namespace S_41
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (41, 9), (33, 32), (41, 40)]
def r1sG : List Nat := [1, 1, 41, 33, 41]
def r2sG : List Nat := [0, 9, 9, 32, 40]
def mpG : Nat := 0x1f
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

def isoMv_44 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_44 : Lower dom_44 roots_44 goal_44 4 :=
  lower_iso isoMv_44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41

theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x33003300, 1, 9)] (by decide +kernel) (by decide +kernel) low_21

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x222200002222, 0, 1)] (by decide +kernel) (by decide +kernel) low_44

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (1, 9), (41, 9), (17, 16), (17, 25), (56, 24), (33, 32), (41, 40), (56, 40), (41, 57), (49, 48), (56, 48), (49, 57), (56, 57)]
def r1sG : List Nat := [1, 1, 41, 17, 17, 56, 33, 41, 56, 41, 49, 56, 49, 56]
def r2sG : List Nat := [0, 9, 9, 16, 25, 24, 32, 40, 40, 57, 48, 48, 57, 57]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [45256758263808]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 4
  | 4 => 44
  | 5 => 20
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd51049edd1121e1395440fec1ea9c268
  | 4, 0 => 0xfda35008f637b9f2f3b03d23ef1dfdbbed84f5dbed15e3d2e0a8eabee02f75c2d01b7e88caf641c9c246ec5ebc812eccb66d4094b0c84e92b04f8172acae4402abf3c296a6d57b199fed518698e28467931146698e5a9a79891e3384827ab25d72845e006ee98a7760f3e98f5d8aa8a05a60894259b0075a54bb974051ef252d4a9a5e2a49229b2445e94b6a3d6623f837c131f63662dcf1243c37c3193e680617e8a8be13997604128a9dd004cbdb57
  | 5, 0 => 0xfda35008ed8a1f23e4690f30e2441e89e0a8eabebc812eccb301d67ba81ab3c3a7f82d97a2533b95861926d86d2d5b4b5ffe5a235fbb007159b0075a4c0dfc714b3af45d3aad88272a9cc6690b8640c6
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0008000c0008000000000300030000000000c0c0c0f03030300030003c0000000c00000303030300000000c0000000c000c0202020202020202
  | 0, 1 => 0x80008000800080003000300030003c0c00000000000101010101010101c0c0c0c0808080b0003000300030080808080000000303000003030000
  | 0, 2 => 0xc0c000c0c0c000c03000303030303c0c0c0000000003030303030003000000c0c00000c0c00030000000300c0c08080000000300030000000000
  | 0, 3 => 0xc0c0c0c0c0c000303020203030202c080c0800000003020302030203020000c0c0000000300030002000200c0c00000c0c0c0f00000000000000
  | 0, 4 => 0x303030003030300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xc018c1005310300c20403
  | 4, 0, 0 => 0x283005420a400434a005408830e45084004290013408a012408300e408d00e4448280421000f408a0cc410800e408d28c42c828940881c04
  | 4, 0, 1 => 0x2900c0434a400408870f408a01b408a3134088680464a00545020c042003854290600409700e4108280408300f420a305420a01645482804
  | 4, 0, 2 => 0x20a005434a0094097280421000e409928042804c5408800e421d2804080393420a40c420a006408828c4
  | 5, 0, 0 => 0x2200390008828c40a020a014220a4005002283010008d280450220a015f088280509e20a014220a00f5008290010220a005500220a010008a0134088280394221c2805
  | 5, 0, 1 => 0x8280150220a00952c220a014220a00c5
  | 6, 0, 0 => 0x882804
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xae90000006ffffa483fe4a4816df
  | 0, 1 => 0xa1145bf482920fffeba45b13d38
  | 0, 2 => 0xf5ed45bfe93fe40b1c284ff92ba4
  | 0, 3 => 0xfff3fffff93fff0b12ba4f4ee920
  | 0, 4 => 0x3fbc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc8d803600fffc9c8c3fc0c8db216
  | 0, 1 => 0xc858c49f800de9ff5b3b6c803e38
  | 0, 2 => 0xf9e4c7ffe03ff6071c186f803380
  | 0, 3 => 0xffe3e3ece033b60703396f8ff200
  | 0, 4 => 0x3fbe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 33 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 33 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 33 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 33 then wireAt i else 0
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
  | 4 => 13
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfc4e1f84e0288d13c5cb340abf765580bb010b4aa7f82d97a2533b957fe5877c75daf61a5b0498f64b3af45d3c169af33aad8827
  | 5, 0 => 0xc7c704b37e4193963511aa232f6cb821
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
  | 0 => checkCutEntry dom_41 roots_41 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 44 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 44 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 20 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 20 → Z 5 i = true := (range_split z5_0 z5_16)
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

namespace S_60
def pairsG : List (Nat × Nat) := [(4, 0), (4, 12), (44, 12), (20, 16), (20, 28), (56, 24), (60, 28), (36, 32), (44, 40), (56, 40), (52, 48), (56, 48)]
def r1sG : List Nat := [4, 4, 44, 20, 20, 56, 60, 36, 44, 56, 52, 56]
def r2sG : List Nat := [0, 12, 12, 16, 28, 24, 28, 32, 40, 40, 48, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [66229402337280]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf916643ad43e99cb
  | 4, 0 => 0xd3febf1a9e6391f727253feb19c518d417df4e5e
  | 5, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88880000888800000440044004400462222020222220211111111000000008800800088008004444404000000002200220022002201010101010101010
  | 0, 1 => 0x404040404040406200220000000000000000011111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x43032103
  | 4, 0, 0 => 0x471a471904710844706445104
  | 5, 0, 0 => 0x47104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe7849bffffe4b64fe4b645df
  | 0, 1 => 0xa20b6401b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc78c89c7ef80076c00376056
  | 0, 1 => 0xfa930007f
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x872987d5729331ec6483cc031b9eb79a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 6 := S_60.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(1, 0), (4, 0), (1, 9), (4, 12), (5, 13), (5, 21), (41, 9), (44, 12), (45, 13), (17, 16), (20, 16), (17, 21), (17, 25), (20, 21), (20, 28), (56, 24), (60, 28), (33, 32), (36, 32), (37, 53), (41, 40), (44, 40), (56, 40), (41, 57), (45, 61), (49, 48), (52, 48), (56, 48), (49, 53), (49, 57), (52, 53), (56, 57), (60, 61)]
def r1sG : List Nat := [1, 4, 1, 4, 5, 5, 41, 44, 45, 17, 20, 17, 17, 20, 20, 56, 60, 33, 36, 37, 41, 44, 56, 41, 45, 49, 52, 56, 49, 49, 52, 56, 60]
def r2sG : List Nat := [0, 0, 9, 12, 13, 21, 9, 12, 13, 16, 16, 21, 25, 21, 28, 24, 28, 32, 32, 53, 40, 40, 40, 57, 61, 48, 48, 48, 53, 57, 53, 57, 61]
def mpG : Nat := 0x1ffffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 28
  | 5 => 432
  | 6 => 989
  | 7 => 333
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc7f5199f7d55bf6f1975030ede2c811edac1ba0ed3b3e1aed200841eb7afff6dba6b750d7bea58ad534c45bb53bd9339e66fa19986841af9333b84a8e56f93785b5621b858b1a5b8323b76883137f0377e03d346a8c030d6786c39f5c40117e5228883746f5466817709b5e16e487ff
  | 5, 0 => 0x30764ff23018b3c02fee03572fe1c2162fd7ba792f693d0e2d57ab852cdca89028826b9026e2596b26aa58f6269038a325f1bba72535970d24f4b08124689d222269f61621d235ba218e29ba211f77931f8f72431f71fe4f1f579f781f2bdf411c0b07fe1b6cb06e1aa4cbf11a3d77a119d5282319b164421966ee4916a1fc4e167ee0fb158be70014245da912a07dd81241d0ed11b5bd8e118f29aa1135ddcc0f7f71610eda08290e8f1b8b0e8b20a00ccd6e040c37dba20babc8430a105bd4085b545807daf682077cf904065bd3b505e75e3005e4c7f405b449be056a0afd0528365f04c5b8cb044b648e043bf72d0409375c0404246203f25dd0026126c3
  | 5, 1 => 0x518e5bb450e05e265047e23c50163c574fbbcedd4fb83edf4f8a28f84ed165014d28405a4c5891e84c4649354bc8cc484b8edcf44b3660154b2e61004aed8abf4894dff847fb0d5a4775048f471bbe8c470b3e54470934bd45aca2344543a2d743ca0ed743bacc034221037441f6f7a541ea23ab40cc3f69408cebf5408c49cd40836a13406d8eb1402d6b223ff9b9cc3ff756b43fba48f03f6da66d3dddc1003d50f39c3d43812d3c51fbdd3c23eeb73b9d15d93ac892cf3a8a8b513a2fc43c39fa0a9139baf41b3872319b373f24753606ecb13550284434c414e534c24f3333d6de7c32e1319832bd974d32a4ebe531f000b53132f52d3124fd7630a6e1ce
  | 5, 2 => 0x7816efc177f8d34977762f52776e2449773260c2770b662c76e09cf076cc12b87590cff4756962817504bc9574d87a6673ec260b73197cd472f6c9727279d1e172733b4a721db2b670bbbbc46f581e156f27327d6f20ac466eb1585e6e6d16246e1e71b56e06828c6b3366786a242e3168af5c2868402bf267e458e966fe2a58664ff51e65698cf064978f40640b7be162daf78162b028d4626ea91361e295b461a922ac614de23b6055936c5fb54fac5f6ad3225edc95d75e5775ce5e3fc5ec5db3b28d5cb1171a5879563257a0fa5f57356860566b470e561b39a7558d4c5e5570d844550846ac54a80f4954527c46539a42085291ae1d52059abe51abd731
  | 5, 3 => 0xa35a46dea20dd552a0c82686a000b04b9ff8e9929ff543bb9fdd97269f1495ce9dd083c99d99a6899d7fa5c29d70e4719d66589b9d44706a9d3d511b9c4824579c1e5d449bdbb67b98e52c0497ec12419790ddf59759b4bd96cda15e96b00e3c965a28ec95a9f9e5957614b293b66193930c44ae9279d87b924f24e99103ae5d906a6bba8f3e85c08cd4b4358cc4c5cc8c0d87fb8badb3538979cf6a88e76aa188e475cf885b5742880fb7cf87d0645b873fdcab8655631a85d06c8e85c94fbb852f38f7842d6c2b837c4581828c50888207f30b817586d8811122897fb5aa017e3a341d7e2e72977dad13b07c469bcb7c2f09647bb527a779a3012478c4b0de
  | 5, 4 => 0xc4ad30dec4346861c431bc43c380c838c33921ebc313daf8c2cce36ec2af5c30c26f09c6c24caebec0f8676cbf3c4bafbe75d928be70d158bde4bdf9bda34a63bcf87ec7ba98f290b9bfdbd4b9bb6c44b94b737eb8fe7a74b863494bb771d85ab73f0774b729746cb54b6f22b45eea0fb36f1251b2cd6256b29ec3b9b2928f25b25e4c26b1e14d14b191e79cb0c77f1eb0787784afec6425af08a2f4aeefcc52aeefa0b0aeec2e06ae638d51ae507ae9ae41a2beae37fa0cae2b2713ad718785ac91ab6babc740aeab2c2b61aa6461c8a91295ada761d778a74257e3a6ae4b88a6694127a5fd677ca5aa3ea8a56575a3a5009804a41087a6a3e65a3da3d2d9bf
  | 5, 5 => 0xe4ae4923e4accf94e495b76ee448e4e9e428a3b3e39c9054e123bd3be02eee0fdfddf80bdf4cc03ddebaff4ade40b583ddf6427cdc14f878db2e49b2d906ea92d87982e4d84bf9ddd7ad056bd74e3657d6f5d29dd6f574d7d6c222f8d6506c6fd61cbde9d5c4cd63d538ba04d4e93ae2d4c4e51fd4182c9bd39d18ddd3510061d3192d96d254eeccd1bc72e2d10424eccfff838ccff4ae77cf8702eecf514943cf2a9c6ccf1232cdce50f12fce43ae39cdb79adacd33025dccb05c09cb9cc124cb9998d5cb3ff131cb3469e0caf5372dcabfbde7ca11d779c9338197c869d70ec8435917c83bf8fbc7e5ebc7c73174f5c6a0c930c5748e15c52b44e6c4c07bc0
  | 5, 6 => 0xffc7c5eeff7b6ce3fe7b1fbefb7d0366fb56e53efad20b25fa45f7c6f976d357f924874bf90c0a31f8d0e293f6fad328f6b9c127f6a520edf5f2f537f4aff81bf433d489f423e4bcf3e17ea1f3ce1326f363e9c0f337a58af30af13ff2d7d661f1cfc0bff1a3e785f1102e13f0a92210efd7c273ee92c45fed6b6649ebb7bfa1ea5ad422e98767a4e932d78ce91da799e8d1b5e8e8694188e75365a5e7210f8ce6de1d96e6a5a94de69ae1dde5ca71eae5b56f84e5ab8979e53f8787e5130d8f
  | 6, 0 => 0xf962cb10f73d1ac0f70c5ed0f621b200f4114950f377bf90ef484be0eea1ddc0ea9e4e30e9a356e0e6c2be00e4944db0d8218a10cfe2d5a0ced94a60c97884e0c6f88b80c5f4e270c26686c0c139d070c009d6f0bec9c250a5bfb470a301ddf0a105bd409adda4f098448750962e8c90957035d0955c1010928ea7208b7a6f207fd437207c9f3c0079e92ba075c66f706b7077206a3336405d65b6e05c6d38305ad69bd05933f29056415dd0524f0f5050f1fe604d5218f04c36f20043cc70f040fd09403fc830603fa344103ef1f7e03d33b3103b3271603762add03706fa7036e20e20338ea1102b1d46001eb83e3012c27c50127d4e4003c74c70001b54d
  | 6, 1 => 0x231b88572316c623227d91a8221c849221f98d9721d771f3216d7a38214a0188212f791e211a4e99207b33cc2021a2ef1ff5542b1fa4cc831f45146f1f2fef891f26b6471f0c50991e8c65271de0fb051ddc5a801dd17c301d7e65fd1d7d5a771d56dcf01d517c1d1d5047211d0f02a31ccbf28d1cb848041bd851411b028c6d1a6f32101a1100391944c20918f18ed818ce4563188b34d9181a09cd17bb591517bb1e2a176ea9af16de645816a25f601600737c15ef8e4915cfa29314e144fd14babc1f147a7c80140cdb2a13ffe50313e2e65e13ac7d5113a1637e13984eae12d353bb122c26871179400510ec75f41092cfb3107b068210341efb0fd9b7d5
  | 6, 2 => 0x3468ce7e3455e2ca342bf2e9341b17c63413545f33d1ce7933783d9c33720f1b3301974531ed082a31bde17b314b596531430c2d30cc863230bc081f307a05643068c06730550b312fdcd3652f75bc632e8f0a3d2e2d17932d75a4bc2d2ccf662ca4a2752ca0bc072c9b71eb2c19f4872be0e5702b5891d92a948fab2a60e2bc2a32f82729ddfa7a29dca44d29d4cf5d29bfa6f6295090ee28e6e9cc28885e3d283f5fd52771f8222762a8a42761de3927546866270b931026da064926c06269267d8a0a261f2f6525fa88fd255aeae325238884251d92b5251240ee24e66df724a7f7c5246dcaf124101ce42406f0ab23f218d6237c4b512378e5042326a280
  | 6, 3 => 0x45afecb045816c3d45803b58455a346d4520361644d95c3144886b9e4441741443c13f6443bf601d43bc545e4367db60435ae611433d541d43039db142e5c3df41dd90fb41c059c2417d6334408ed18b404ce2453fe561fe3fc98de63f935be03f8683c73f40a2ee3ee689ae3e9725ae3e89b1c93de924263d0d2ae23d06ba2c3c6e55273bd7cf943b3749ca3b0295e33a943ea53a7d70c33a63ed503a3ba9c939af966a38c4e09438a4bb4c3896f2ff386973fe3868db9b38662fdc38627db93848117737fe927236f308cd36c9afcc3621e45835d9821435a64cc93599c8e63545f85d353f972e351d0f0434fd929234d6177a34abe53a34a8d3823479c87e
  | 6, 4 => 0x5608ccd055ddadd4558cbd41558693575558c17b54c5910754a056785490d7a3548dbe3c546d31605441a5c05430a3cd53fa4e3353a37cf2534194a050e553d650c6089450668ef75019b7994ff1ba344fb83edf4f3785254f1333da4ecbf1d14eca5b9c4eba8c224eb8fc114e5930904e46392d4e2e78c34e2e67544d1d8b1b4c06e7864bf128894b9eac244b3ffb6c4b1298c54ae8de084ab3e80d4a3096964a2fdbb749ff8d32495a7c6d49576a6348eb697848c248d248ba4960488e934648219e1547f8849f47ce016f47abd167479403184721bc2146c6b10e4690660d468bd236465be7e8465831f246350c66462160a745e7625045cfd48945b2f86f
  | 6, 5 => 0x6513c231651158b1650808fe65024caf63f8690063cb619563b4cb7f6384b827635e40076348869763404b2962f8a4c861ca5a3760fb85df60e2321e60d3b66e60cb5c8a60561ebf6052d120604de7885fcead3f5f5d82335f0a77245eee99cc5eba83c45eb096645e808d765e62866d5e3f78b55e21dcbe5e0f22ed5df502ea5d938f295d270a4b5c9955605c7358c35b6e60285b5167b15b3371f95a5c95b35a0f6c05598e4854593c9f3c590234f558e0758158c2c6fd57eed49157a51019579023d95760398b57395e0957339f055715faca5712ef0b56e33db356d6f5fc56d4262c56b74a1256b43e5356ac8f8b56848cfb5660c9b25631d7bf561dc42b
  | 6, 6 => 0x7430f06f74284ae97332181f732980df72a604c07274f3cc7236b8c97216f6577205363c71d8081171cf1c0a71c74ca771a9c8347196cd26712033477110b7c070e5847a70cbdbb770c2028170bddc987075cc3e701a11fe70091dfc6ece99b86ea8025e6e97e0cc6dd77df36dc4f0fa6d3e77056d322f906cdb3f316c55b9546bce32126b43e6cd6b3e973e6b153e3d6b09fd3a6a8a39b26a6b19ac6a1f6ce76a0de4bf69fdb38469a7080a694118a96940be08690b87f868efc35d68eaae2268afc54b687f392567fd083e67c3cc0d67b36fb867651b5566dda59a66b92c2766ad739966928c8d662490236621603a660ac9a165ac7140659d3459656d1dcc
  | 6, 7 => 0x822ede1281d02d5a81c683ad812804cb80f4a25880ef372a809b11508031d9de801619aa80145ab97fac54017f8a064b7f81ee867f016f957e9531eb7e410fae7e3681337ded2fcd7dd329db7d5789437d42e22e7cd542697c9758b57c72669f7c469bcb7c198fe07bdf91897b6f6b4f7b674cfd7b5960c97b54536e7b3b91017ae0a9cc7a809ad77a7ece4d7a6869d77a450fab7a391fd579deb99079dc567879cf0a1b79600a997952a6317942f6bc78fb772d78c03057788d02857843c5ea77bd7dca779422d47789e4f177837f737746b3f676bd8a8c7662672d762488c1760ea7eb75b9bc2f75b160727517cdda74d87a6674b91d2274ae2f4074819bb8
  | 6, 8 => 0x96b7f1f19653e15795469c5b951c643994fb764f94ad412e947e9f7893dda44c93b6619392a93d8d926cbd9e922c566e919b38f8917ddefb908fbf90903403aa901608479005c1389003ac318f7bc5ff8f4edc0d8f40fac68ef5f7198ed77b7e8eb695988ea226318e505d048dc449a58dac6c488d9baa588d72c5c88d2297208cfd434a8c4f0d268bde5c2f8b84ec7a8b4b0ab58a6e833a8a290b15898a6a5f891ac6ba87cc12aa8728da6486e5312386d81e77858b4d44854bad30852c9c8c852721da850a76db84f9dcbb84d28a8384b206148461cac8844b04f9840e795383d5b76983d2b43b8379f8b2834ede7a8340c70b831b47fa82c2cb1b8279f5c5
  | 6, 9 => 0xab02731baac8308daaace255aaa5e7daaa9acde6aa7df1ccaa3c1d2eaa1cc761aa0e8c9ea97310efa7d5f3e9a7a95faca7595c50a750aa6ba6cacf2fa6694127a63ebbd0a5e01288a5a56d3da582f11ba54631d5a536f824a50cae9ea40c3fe8a3f934c1a3d2d9bfa3ad8f30a36da1e2a33c2939a3289336a1c958ada14923fda11517eba0dec85aa0c96075a08017a2a07f8743a05f5a169f34f6dc9f06a3269edbc1f79e81e6f19e7a8fc79e77176b9ddc289c9d2f83179cfb53bc9be38e579bb208479b8282949b507f749b49b8c99b27602d9a0a885899ffe62799c3deea9937cb8b9903fbb998c7ae5998c55f94983fa8e497b83afe97651400971b0d91
  | 6, 10 => 0xb97f7b00b938f644b901f1deb8f8fc61b8da458cb89b007db86e04d5b8433b99b7c7d3f2b7921374b6da3813b6c4b8eab6c09d8cb67d9390b6476d72b636dfd9b62f242db54b6f22b547ca64b4dce42eb3c54776b3b539e9b364915bb36186d4b3375494b2e0a614b2d57375b2c8d7c5b2b76243b2a785d3b28c9e1fb24d75a0b246a8ecb23cc466b2146000b2116580b1d5506eb1cdb218b1b6c0d8b169e113b104a936b0e918a7b0ddcdb4b09ffa20b064e140b063fa5db00e30deaf821d7faf7648c1ae716b64adfcb8a3adc90bb4ad76e9bdac54d117ac4461baabf08735abd57362aba98fabab7def33ab6d8ab3ab48a4bdab3792d9ab26e145ab0ed9fb
  | 6, 11 => 0xc7ad4639c6a7f0c5c66846a6c60e3780c5dc3347c5921f83c56afaadc4bd2509c49f93cdc49ae229c43709a2c3f79baac36b884bc35221a1c323a93ec2cce36ec26e32b6c24acf77c247c3b8c240d00fc21f7063c208fad9c1f7fab9c1e21f57c1bebc18c1bbb059c1713339c16e4a72c12042a6c1128281c0f33c6ac0e51fdac0b53394c08a733ac0866f22c05b1a54c059166cbfc5ac50bf76386abf5fbafebf2ffbe6bf2c0e0fbf16ad12bf010a46becd5d57bea7cfa0be9b85fcbe63590dbdcba780bd2ad0debcf4d8d8bcaba718bc6faeb0bc5883e0bc4cf660bc09d1e4bbfaae96bbbb9820bb989a3cbacffbf9ba4bbd8ab9e8af5fb9e4cad4b98e053d
  | 6, 12 => 0xd6a0c34cd6834e24d6671eeed50f01e6d4fec2a3d4dc6d3dd4dbdcb7d49b026ad477dd1fd4761173d4292597d424980ad4063ec3d39884abd3979c4fd32de505d2f8a0bad2e84465d2d6c1bdd2a1d1a6d26c8d5bd254eeccd222b51ad1bc72e2d1b8d508d19e029ad18cd563d18accfdd0d20906d0c052c8d05d794ed045f5a7d02f1cc8cfd5d8a8cf06d51cceb7a207ce70c101ce626c70cd64e096cd4a2453cd37041acd133ccacb741dd8cb4da1c5cae8ae21cab0ccb0caaad92fca9256e0ca64f439ca42e0c1ca064381ca0323ecc9cbba6ac99d7d69c9725678c95a0973c90fcc94c8f0a695c8b72ab4c85bdef8c83d3a6ec7f40393c7de89b6c7cfcb99
  | 6, 13 => 0xe9a0ad97e93df339e9275c22e9149a38e90cd113e907fe88e8f68906e87beb29e815eb6ee8004a91e7b125aae718f0c7e7146636e6de1d96e6847fb2e622531ce60c1fe6e5f86c53e5dce5efe5b79219e5b56f84e54c81b1e5112b25e4bafc45e494df46e45c47f4e3e339b9e3cb9ce0e3b61080e32706bde317fccde2ecdce2e28be96ee1fb5517e1e8b66ee15b883be0dd39dce0bf7e4be00b26bfe0087f11dfb45692df9edaafdf56cbe4de5550e5ddf11008dd3e5524dd3c9a84dc8d030adc780549dc61b893db990c06db70f734db3c6d19db3a1942dafec81ddab89034da4b66abda209d6fd86beb13d81c5dd1d8087f70d7dfd7b4d772c0fcd758cdc7
  | 6, 14 => 0xf8e140f5f8a31c5ef87ff6d2f85e9726f8552d96f84fe37af74b9fb1f71871dff6b9c127f6a342b2f69a4117f66e977af5e2841bf5dc1678f5ad5d71f59ee1c1f5741885f4ba6223f4a6a8c5f40ea00af40ace43f3f3d164f3e866bef3c4db92f3b9c51ff3b91edef385af17f2ed0811f2eacddbf2d14906f2c0049ff2bc5fc9f2aed573f274d3f8f25a1520f23a5ff6f2304c6af21d98abf1440d38f122b776f0ebcd70f0c021f1f027d622ef7289f0ef4f3759ef382324eede6bf2eeaecd5fedd13a37edb2c75becffc44fecf05579ecd79f60eca7f71eec8eca0aec621d11ec2fa55bec24d236ec240bd7eb7502ddeb4fb84eeb014306ea23eccee9ca0698
  | 6, 15 => 0xfff7eb91ff598dd9ff2fcd58ff1f17f6ff1bb6faff0d5be7fedde841fed58bdafe332a56fe16bc07fe0415f2fd544cf5fcc1f08dfc87876cfb0d333efafc4bccfaf09eadfaa4ff3afaa2d154fa7ce15cfa6b00e3fa18ebdbfa0c502bfa0a4235f9fadaa9f9deed84f9803cccf976d357f90c0a31
  | 7, 0 => 0x33054d3b32e1b83632de71b9327939dc32624a783226d5213182c18430ead9673004e6ab2f9ed8a72f9824cb2f8f29322d3836de2ce410e52c9b71eb2c3cc13329aa03b1283f5fd527770a21270d52a32673c9ce256e45e72548fb582329fa63226f235f2124bdb421232dd12100a281207b33cc1f4d06a41d3015511c9766421b386f901a1fb86a19876df11944d73e18d4033b1794ea17174486b614d52ea81444a9b5126e845a12045036103f816c0fc4edaa0f85a7b30e1515b80d4a772e0d0dde120b8b0e640afefb050a8bed6d081de5f405d65b6e0599a84b04dd395404c36f20036b99820367beeb02ee9daa018aaa500182928b00abb66f005bada7
  | 7, 1 => 0x595dcf5f58d37f4e588db3be582358b857bfc06456955d3e56506d5d5610e495559928b0546d3160545cd50b524699ac51b16e514d8eedbf4cd6c34a4c65983e4c06e7864b29f2c94a751f1f49d06f9e48512ba447dcd74c470ee3624637ada745ab9a48456c2c504508b673449839e4444e756c4441741444099ede43fbf3be43e2c35c43bf601d43bc545e438ca306437d8b7f42e5c3df42ca85374294d34c4287132741cda71241cac5174149bbcb413a3cf640a3b386409c766e401671513e0a75e93de862883c618c953b287f753b0295e3390efd913848117737bbfe183537f89934dae90734d6177a345536ba343d686b337cde2a337a6745332976b2
  | 7, 2 => 0x8d882dad8d170dcb8c5054668b84ec7a8b7f2d768aa3ee9d8852739a857113ac856ec4e78415637780acf2d57fae091b7f3f611b7f346c797d0dd7437c198fe07bdf91897b80e0d17aa3c0637a809ad77a55d19b790fa312788d0285782e51cd77e32820775dd8ee76ccbbd775a9f64d747577fd7430f06f7276daf27234b29770235e056ed843656dcb11836d989c7d6cb46a0c6c7434ef6b3e973e6b153e3d6a7c8f2e6a00ee966921a5eb6888f6dc6877cb866877815a67f91058672a002a6711cf2a6685bbcb66096fec64c593d563a4a6ba61c1332d60f092d46070cf115fe3e2c85f5fa4595ee01e1c5cb0fdbf5b9ff6d75b4d5b5459f0cafd59e07bb9
  | 7, 3 => 0xc6f4cbfec6a98a84c610db75c4b1e4c3c1ca31ebc13e1e8cc0c3c02ebeff6a1fbe5d097bbda7e030bd0f3121bc5ef589bbb03a6fb9bca21db8651bf4b79a6cebb70e598cb67a6c83b61bbbcbb4e69fc1b42d447bb2b79cd3af7648c1aeea3562aea1600cae1a988cad8e852dac092051abd57362ab5134f3aaad701ca9fceee3a9550c6ba67660daa5e25b97a5176a28a36e1e3da2201e7da0771928a05639b79f558bab9f50eb269ed5c8239b84d4069b697f0a9a919249995ce7229956c53d98d9c9659852f4fe98459a629816f00697d046989744333996f744c99696e22a94631e2893fa0fbe928b072690b5a53b8fea2f118f59f5068e72be008d9537d6
  | 7, 4 => 0xf62dadc8f59ed49ff4a6a8c5f3ab496ff34c98b7f26747dff256cf10f21735f1f18ea2a4f0f73589f09884d1ee5ebb01ed1d6cf7ec719de3ebdda1e5eb41a4efe822043fe7ad1545e72101e6e7146636e708ad03e702f0b4e68852d7e5b56f84e5295c25e4f948cde43fecd5e3c1d732e3a73dc6e39d9898e256c2c4e2484714e1c2782ee0f329e0e0632a72dff51e1cdf966d64df94332edb02d8fad8d4ca31d8b6a7a5d857ce59d81e6830d7f91da1d6cd5221d614e71ed5faf238d5b63666d21a5b9ed089c182d02f1cc8cff11273cfee29d9ce921bc1cd718b83cd133ccaccb48c12cc003137cb977c60cb14522fc9f928a4c9696d97c853c2b0c7d0788e
  | 7, 5 => 0xff343c92fd3c3506fc3f9204fbdcfa7dfb534a36fb439ac1f908b37af7e1bbdaf7aa0c1bf71871dff6b9c127f68c5e80f66afed4
  | 8, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2dda09adcd3b21256cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21db479dde1a323d1d68cff9f0a788d0285782e51cd6921a5eb6888f6dc672a002a653667d8433ec291390efd9130ead9672f8f29321944d73e
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc00000ccc00000000000033003300c0c0c0c0c0c0c0c1111111111111111cccc00000000cccf3003300330033008888888888888888303030303030303
  | 0, 1 => 0xccccc0c0ccccc0c22112211221122110000cccc0000cccf33333330000000088884444888844473330000333300008888888844444447333333300330033
  | 0, 2 => 0x8888040488880404033003300330033cccccccc00440047232323232323232cccc0044cccc004733322223333222288880000cc88cc00003333300033333
  | 0, 3 => 0xccccccc000000000000000033333333cc880000cc880003333000033331111cccc000088880003300330000000000cccccccc000000cf300003333000033
  | 0, 4 => 0xcccc0044cccc4446220222022202220000000000000cccc303010103030101ccccc8c8ccccc8ca22200002222000000000000ccc0ccc3330333033303330
  | 0, 5 => 0xcc880000cc88000111100001111cc000000cc000000011003300110033cccccccccc00cc033223300222200000000cccc0000c8cb300330032003200
  | 0, 6 => 0xcc88cc88000000033333232cccccccc004400cf332000033320000cccccccc8888888a222222222220000cc88cc88cc88cc8a200220022002200
  | 0, 7 => 0xcccccccc000c000f333000333330003cccccccc88880000000333311113333cccc000ccccc0c0f3333232000000000044004400440044000333300003030
  | 0, 8 => 0xcc88cc8800000003333333300000101cc44cc44004400440003333000033300404040404040407330333000000000cc00cc00cc04cc07300320033003200
  | 0, 9 => 0xcc00cc00c800c8000333000003330000c0c0c000c0c0f300332200000000cc00cc008800000333333330033003000cc00cccccccccc033002200330022
  | 0, 10 => 0xc800c800c800c80333033302220000000000000cc44cc462220000333333338888888800000000000000011111111cccccccc0088008b030323230303232
  | 0, 11 => 0xcccc0000888b33333333333000000000000cccccc03300333300000033cccccc88000000000000033000000330000cc8800008888033000000330000
  | 0, 12 => 0xcccccc00cccccc032323232000000000000040400000407333330000000000ccc8ccc800000003333330033330000cc88000088880003333000033330101
  | 0, 13 => 0xcccc0000c0c00003333000033330303cc88cc0000000000000000011113333cccccccc00cc0000003000300030003cccc000000000003330333000300030
  | 0, 14 => 0xcccc0000c8c80002222333322223333000088880000888b332000032320000cc00cccccc00cc00000000033003333cc00cccccc00cccf333000033333333
  | 0, 15 => 0x44cccc4444ccce222333322222222cc0ccc0c000c000c0000000333333300000cccc0c0ccccf311330000000000ccc8ccc088880003333333300010001
  | 1, 0 => 0xcccccc8b3333300222200000044cccc0044cccf333333300000011cc04cc04cc04cc04103010301030103cccccccc00cc0088011003311113333
  | 1, 1 => 0xc8c80000c8c80003333333333223300cc00cc04cc00cc07330333333003300cccc0004cccc0007333333300000003ccc00000c0c00003333000000220000
  | 1, 2 => 0xc0ccc0c0c0ccc0c33333333000022220000cccc0000000333333330032003200cc00c000cc00c0000333000003030cc88cc888888888b333000033330003
  | 1, 3 => 0xcc00c800cc00ca220222020202020c8c8c8c8c8c80000000333200003332cccc0000cccc0047232320032323200cc00cc88cc00cc88000330000003300
  | 1, 4 => 0xccc8ccc800333330303333300000000cc88cc02222332222223322cc88cc888888000330030003300300000c800c800c800c8000333300003322
  | 1, 5 => 0xccccccccccc000033303330303030308888888880808080000000033330000ccccccccc0c0c0c2222202022222020ccccc0c000000002222220022220000
  | 1, 6 => 0xccccccc0ccccccc3330333033300000cccc0000ccc00003332330033323300ccc8c8c8ccc8c8cb330303033303030c8c8c8c8c0c0c0c3333332233333322
  | 1, 7 => 0xcccc0000cc8800033333333333333000000000004040407322330033223300cc00cc00cc0ccc0f33333333333303000000000000c000e222220022222200
  | 1, 8 => 0xcccccc88cccc88880110011111111110000004400000047030303033333030ccccc8c0ccccc8c3332333233323332cccccccc0000cccf333333333223322
  | 1, 9 => 0xc0c0c0c0c0c0cccd111000011110000000000000c0c0c0f333333333303330cccccccccccc8888022002200220022c8c8c0c0c8c8c0c3333333332323232
  | 1, 10 => 0x44444444444400000000000222222224444440044444401111111110101010c000cc00c000cc03333323233333030ccc8ccc0ccc8ccc1111111100000000
  | 1, 11 => 0xccccccccc8c80003333220033332200c8c0c8c0c8c0c8c3030333330303333ccccccc8ccccccc9100110011001100cc888888cc88888b131303031313030
  | 1, 12 => 0xcccc0088cccc0088000000033333030ccccccccccccccc00000303000003030000000000440047300220033002200ccccc8c8c8c8c8c9110111011101110
  | 1, 13 => 0xcccccc00ccc0cc0000000000000030300000000cccc888b333333311110000cccccccccc880000000000032323232ccccccccc8c8c0c3333333333333322
  | 1, 14 => 0xcc00cc00cc00cccc101010103030303cc00cc00cc44cc47300333300003333c4c0c4c0c4c0c4c3322332230203020ccccccc0ccccc0c3311330033113300
  | 1, 15 => 0xc0c0c0c0c8c8c8cb333222222222222cc88cc88cc880002222222233332222c4c4c4c4c0c0c0c0001000100010001cccccc0088888801111101011111010
  | 2, 0 => 0xcccc888800000003330333022202220cccc4444cccc0000000323200003232c0c0c0c0c4c4c4c70303333000000000000000c0000000f030333030303330
  | 2, 1 => 0x8800cc008800cc00003000303030303c0c0ccccc0c0c0c3333330033223300000000000000444703030333030303300000000000000cf333222233330000
  | 2, 2 => 0xccccc0c0c0c0c0c3031303130313031888c888c888c888e22222222323232388cc888888cc888b333110033331100cccc0000cccc888a222222222223333
  | 2, 3 => 0xcccccc00c0c0c003333333301010101ccccccccccccc8cb333010133330101ccc8ccc8c8c8c8cb032303230323032ccccccccccc8ccc8000003300003333
  | 2, 4 => 0x2222223322222233cc00cccc00000002222333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x401c280140a8280a0e4038500206404014021040604c0a0e4090080a11402804200640403c0e0140781c02064060141c0d4060081600405008120040401c0a0440381408064018080a0440180802004
  | 4, 0, 1 => 0x1014161e4060740a0e401014120d40e0080a094060600a0440d8080a0940606002004010680a0b40c8600a014060080a174060281c0040601416164
  | 5, 0, 0 => 0x60080a0114a89c041a028054180a1401408a1c01014081e50609c040500a83014141305943602028103ca1b01014022550d80802000f283004011203541823028882ca0f03808021e5038080a0110a8201e0a1000543e02028041aa0c0e80808005
  | 5, 0, 1 => 0x1a828040500a8d0041a02805414200a0040ca3305008640050604c040502283026020080141831028c05ea0c028882c2e50101402100f28305a05008b14560a0d01000a070106828015150080a0106a8200a040b03541001000581aa02028101a1e5
  | 5, 0, 2 => 0x1f8f8040500a8f41401000594180a188141ca3b010680a0150380828010f28083405008f14100a1005002a0c1d8080a0151d0080a0106a8300a010b0bd41813028c072a0a0101408375060080a041c28280401000dd41402028046ca080901444165
  | 5, 0, 3 => 0x1014023c0f282014050092148e02028045ea46050080a01505114040500a82834040005942a0a028c072a0c01014024450601c040121a8f88402028054180a2081402a3401014021e51001c0a0103283080050083542a0a0101408a150500802005
  | 5, 0, 4 => 0x5008a6002929441401000594180a280042ca0c05014024f5010680a012728080a040681940401000340ca0c05008084d5060f804050229300405008354044b028041aa4a05014021652101c04050228080a0424835410200381402a0200800920d5
  | 5, 0, 5 => 0x40080a0406a82808000b0794180202804b2a08050140858504008020006a8480405110194100a00800b0a1a2b814020d505158040500a8280a010b15543a02028046ea0a0106828265090080a2224a8080a0106885446020d01444a0a01004a8005
  | 5, 0, 6 => 0x6180040500a8300a010b17d4041a028885ca5e0d8140216501014024e0f28543a0202805418310e8c000a02028041a5d505170040500a96c0405008354041a02804b2a0a23808080050c8285a0500a83008000b0354181c028042ca1916814025a5
  | 5, 0, 7 => 0x60080a2232a8fc1402028114320a0101408a0c0e814081650c82804010028300405008bd4181d008002ca6405008080050500828260f2828c60202811474020a01444a0c280042c0d5118080a220f28302422000594c4610101402a08090080a225
  | 5, 0, 8 => 0x3582802000b28800a010681940405110b83ca0c0515c026a5000301405072178d202020014180a0109886a0c098c40a305061002805112828406802805432671681402a0c05080ae0450d808cc0500a8305a05021694182d00800b4a020d014022f5
  | 5, 0, 9 => 0x61bc500500a830dc020281148e1d0101408a470e80802005079080e0200a8080a01178794d202028104aa690100400255050080a0108a828da02008014660a028c82ca0c050600a0150604c0a010b28280401001b14181802804b4a6b0501408165
  | 5, 0, 10 => 0x619c300500a8541405008594181b0101000a3d380080a0150f8280405022800181802805014020d14002a630e8080a015210080a010829441402008014560c0381408a0c050c000395210080a0406a8541431028c141020028041aa0c028042c385
  | 5, 0, 11 => 0x380080a01362830ee05008594142a0100400a03010140225506014ec163aa8083404000354100a020002ca1c010680a01506028e6050229d0041a028054180a3980400a0c0e0080a0150991c040500a8488402028894140500858e4a0a3881402065
  | 5, 0, 12 => 0x1a108040500a8280405009f14180500858f6a0a3d0080a04501068a00106a848041a11001466020294cbea0a01140021e5010680a012fa9080e020a0054100a3881402a0c01014025f5318d0040500a828f202028054661c01014a6a78050080a015
  | 5, 0, 13 => 0x602880050228080a012f8794186f028102ca0c0e814603950601c0a040b29dc046602805414030101402a0c39814080d5051f4040500a830e6010003540404000343ca1c01014021e51d0280405022874041a028114e205008340ca1d0106802005
  | 5, 0, 14 => 0x158301e0700a82804040012540003010140280c0d8a00a015408280a010b287404050207943a02008003ca0a0101402805010680a013fa84c041a0280541802029f8eaa0c098080a01501140020d0f28480422000794660a0101412a0838814020d5
  | 5, 0, 15 => 0x15868020006a9883602028054320a3881402a0a0101402875050080800032a1814020280541805008590aa84050080a015308083405022829061a028054180200a081aa190501402165050089601002984041a008014041a0280470a0c14014020d5
  | 5, 1, 0 => 0x5014021636282884020a0994100a0101000a63038080a01505068ae050228ac1805008414140202804e4a1301014021e50a828040500a82804050208548402028049ca89010680a0451d04804051129451005008594561a028101aa3d0501402165
  | 5, 1, 1 => 0x60800e5700aa28140202805454610101402a19028042c0d5050080a042ea82804010017540405008346ea860d8080a0152d82804050228fc0e02028054b60a0100400a2b090680a2250101402380f29dc041a02805418122001444a020d014ec755
  | 5, 1, 2 => 0x603c0e010b28080a01069c942a02028041aa020d014027b5062300a0106a8280e050081941831180001aa2b0601c280151f008340500a8f40a010b0354183e0101402a4701014028550622c040500a8f436050085941802028109ca0c3701402165
  | 5, 1, 3 => 0x60080a0149286802000b0354100a0381402a0c01088002e50524404051929bc041a0281141805020581aa0c480080a0151d0091e0500a81c041a0281151c0a2581402a7701014021e501014ec750f28303605020594181b008002ca0c052340a015
  | 5, 1, 4 => 0x61011e0500a82014970280541405009a80ca1b01014a652501014027b0f2a58040500a554181d2b81402a0003814020641f0080a010f28300a010b04141420028100ca940501402165010680a01492820140500a4d4142a028042ca1a028102c0d5
  | 5, 1, 5 => 0x402840050228fc1402028054320a0101402a5b0e8080a015061dc500500a8300e142b80540405009501aa020294c1a525090680a220b29440a010b0354d20202804d8a0c01014082f506008020017a87c0e02028054b6120101444a1c01014a6525
  | 5, 1, 6 => 0x60b5340500a8300e1400859418990280530a4701014080d51e8080a014aa83068570280548e02008001aa0f4480834015010680a0142a814081606879402000b0343ca15098080a01504014025806a9bc04050207940008038140280701014081e5
  | 5, 1, 7 => 0x60080a01502830ce2d020014180a028053ea0a0101412525320080a0406a9900401000354c602028041aa12028882c1e50500834144f28306805008594d2024e81402a00050080a0940604c0a040b288c740202889418020280538a0c4d8080a015
  | 5, 1, 8 => 0x528c040500a80018020282d018050085878a0c1015c020d537008340500a8301420510114141a0280542a02028050a1e5061b8040500a8301405070e541402028c8a4a0c11880042250500834050228fc040500835418232001444a1901014020d5
  | 5, 1, 9 => 0x1014020d36286c041a008014041a028054ca34238080a01506070040502283c0e020d0054d605008581aa0c0e00802005050080a0152aa24041a0a0054180202a90eaa1505014081650d8080a013629902402028894bc030101402a0c05288026a5
  | 5, 1, 10 => 0x601402162728300a301c8354041a0280420a94050080a01519808a60006a83004050217d4180200800bea0a150080a01505244040554280834050203541e0a100040ca330d808a6005050080a040f29b404050083541402028054ea1b010680a045
  | 6, 0, 0 => 0x60285014028058bc0c0501408166050080a040f2b180405008881a1e60603c14ae0100581402028055a1e600048041a028894bc0c05004001660500802000f2b181e0a0101402066558300405008e192261010680a016050080a01550798e2020d014020d6050080a0119079818a9050080a046
  | 6, 0, 1 => 0x60080a011c8358001d010680a015050080a011c8798180a59ac8040160902834050085980414028041a1e6000303a020280541e0a570083401606009620500835818b0050c40a306578301402028058180a4b814021660902804051107981867090080a226060481405008598b612050080a016
  | 6, 0, 2 => 0x608c2402028899740c01014020d60601c6202028058180a10008280465d0280405008798180a0101402b9600030e60500835418b0050080ab86000080a040687956e0a210080a016000080200068794141d01014021e6060296c02028058000c5a8080a0150619c3a02028058180a5a0080a016
  | 6, 0, 3 => 0x60080a01218358180a028042c256062c01405008598180a01050026a60603c1405020598140202804861e6060297602028059605b050080a0160601402162c03581831028042c0d60403c1402028058000c3781402165000300e05008594180a1001408166061bc6202028058000c0380828015
  | 6, 0, 4 => 0x51080405008118001201014441e5062b91202028058006b050080a01506028040500af59560c3b8080a016118e81402028058000c1a0080a015060f84002028058e202028041a1e605008348f0280584042038080a016062f00405008358180a011980a046052f004050087981461010680a016
  | 6, 0, 5 => 0x50082805009258183101014022f6090288e02028059800c5f8080a016000740405008794180f0280444166060480a010b0358240a028042c1e6050080a011112581489010680a01655830140502059818b7050080a04657224041a028058560a0d014020d61983014020200197c0c01014020d6
  | 6, 0, 6 => 0x60295c020a0058320c050080a0160500828050081981820038080a046000280405021254000c5901c04015000300405008f1414c2318080a0160608c1420010058000c308080a015000280401001254560c07828400160608c1440028059820a0101402256050080a0111019818b7338b40a016
  | 6, 0, 7 => 0x1891c040500835814020d00408006050091e05008798180a0101402c66000280405020194180a0101402c56000280401000194140262014021e60601c0405009a9814ae01068280162f0cc1402028058180a028042c5a60630c14020280587e0c050080a01600184041a028055560c01014027b6
  | 6, 0, 8 => 0x53088402028058c812050080a01663828041a028058002b0d014020d505008340500aa1814020d3240a016060280a76008598000c448080a015060280405009399900c050080a04605008340500b19818c7050080a016580288e020280596e1f050080a01606028e20500969818130101402396
  | 6, 0, 9 => 0x1986c041a02805818230123c0a016600301402028119960c0500802006040280414028059800c0500802006198303802028059560c378080a046198303602028058000a0101402215061dc04140280587a0a010680a016060280222000598100a010140222600224041a028054180a0100400ca6
  | 6, 0, 10 => 0x6008a005008358660c01014025f61f8284002028058bc330d8080a016198083405008358180a01014026c60003014040005940008050080a0452f0f4140202805800080500802005198300405008358180a18808080064b0300405008358180a598080a016060282805020599960c050080a046
  | 6, 0, 11 => 0x1e83036020280581407010680a016060280a01670598140200810001e6000300405009394bc3301014020d6060140216069698180a610080a046060280a010b1d58000a01014025d5060280a010b33591c3d050080a0166603014020281196064050080a016050083405008998180a0d81402166
  | 6, 0, 12 => 0x2f03014020281181802028041a4e6060280a010b1498141a028042c0d60500992050087982a0a01014023961e828400202805818120500808006063481402028058ce0a01014025d6051bc041a028058180a688080a016060280a010b0358180a01005a00060602804cf028058180200810000d6
  | 6, 0, 13 => 0x2f0280405023418182305014021661986c0405008798240a010680a016158f41402028058180a0101402826000306205180354bc0a010680a0462f028041a0080187a0c01014020d6060080ad3008358000c118080a2252f1a4040500895818053b0042c0d61e8280405008798560c0508028016
  | 6, 0, 14 => 0x602804050235d81402028044c1e63202804050096980405008343cd66060280405008bd8000c0d8140216506028d2020200186602028041a1e6558f41402028058180a0101408d56060280a040b0e58180a012740a0160606c6202028058180f050800216606028040500b51800c10101402955
  | 6, 0, 15 => 0x58028041a028058000c01014442e507828041a028118140701014021e60619c0e0202805862020d014020d6001bc041a028054000c028042c0d50001c041a028054180a0101402256062c01402028058186f0101402cd60602804d80281181420010680a04600030e20500a614183101014020d6
  | 6, 1, 0 => 0x658302402028898180a6c80802006050140216068798404201014020d60619c0a010b03586662050080a016060285402028058180a1000828226050083405009a9818020d014080d6060140216069d58001a028042c0d5051bc04050087981867378080a01606008340100035814020d01402256
  | 6, 1, 1 => 0x90280405008799800c0e8080a0162f0300405020358bc0a01014081e62f0300401000358180a6e014021662f028040100079818db050080a016158304007028058180a01011b4006000284005008194144701014020d60518c0414028058180a028042c2e6050a8041a028058180202811a00d6
  | 6, 1, 2 => 0x6048041a0288983e0f050080a016063781402008018560a0d01402046000300405008bd4144201014022262f0292202028058180f1001c0401607808340500889818310e8080a0460630c14026e805824020d014020d655830dc0202805818310e80802006040481405008599560a010680a046
  | 6, 1, 3 => 0x2f03024020288986202028041a1e6001bc040500879418c20e8080a016000288402028114000701014021e5060800405020358000c59008020d5000201420028054180a01014025a6050800405020799be0c050080a0160600802530003581802028041a2f6060290602028058180a10050ae016
  | 6, 1, 4 => 0x50080a013507981802028101a1e6000140216068795820c0501402166060080a0106895818b001014020d60603c0405020359980c5a8080a0160600802000687981402028043c2565802804050087981802029f8020d607828040502079814020d014025a6320280405008358003d0500802005
  | 6, 1, 5 => 0x5008340111001922020d014020d6063841402028058180a0101402e061e828040500859814020d014ec016062440405008358bc0c0e8080a016060800405008418560c01014080d6060284014008598560c01004000d606028049a028058004701014020d5060080a0135035818026e814020d6
  | 6, 1, 6 => 0x60080a016d0358c40a010680200619830ee02028058180a0101408e46078080a011107982402028041a1e60604840020288981862050080a046060280457028118180a0101402e3655830040502035818620500802006063700a010b0359560a01014081e60604c6202028058180a0138802006
  | 6, 1, 7 => 0x619c1402020018180a0a01444166060080230000358180a010119c00615830240202889818b7050140216600028041a020014660c0501408166060803a0202805818c21a0080a0160619c5a14028058660c0500400166060480405110799ca0c050080a01631028041a02811814020d0500a046
  | 6, 1, 8 => 0x60280a010b2858740f050080a01605008340500b3581802028041a5a6062b80405008358140202804b41e6062d44002028058141b010680a01600030ce2d0281141402028043ce66060080a014a9d58000c338b402005050c40405008dd8180a01010000d6001900405008354181c050080a016
  | 6, 1, 9 => 0x639c1405008598180a010046400606028040500949814020d014020d6060800e05008599820c028042c0d605008340500b3981820038082801601014020d0f0958180a028042c486570083405008358180a0137402826050083405009d58180a0100570006339900405008359560c090080a226
  | 6, 1, 10 => 0x760301402028118141a02804081660a8286202028059560c5a8080a016758303a02028058180a590080a046198280405299498180a0101402ea6010680a76008358140200888001e6748301402028059d00c050080a016558303a0202805814020d014025260602804050097d81402029d8021e6
  | 6, 1, 11 => 0x3036020280541e0a1000834016060280405020e58240a0101402496060280401000e58bc0a0101402526060082805020358460a010680a01664030140202ab5814020a014081e61583c141a028058180a0101402ee60603c1440028059900c0501402166060d040020280581402028043ced6
  | 6, 1, 12 => 0x506c0405008799740c050080a04665830140500859818670d8080a016090280405008198180a610c40a306063bcde02028058001b010680a015060080a014c1d58c40a488080a01655830de05008598000c01010000d5000303802028054000a01010001e5062dc0e02028059960c050080a326
  | 6, 1, 13 => 0x6070040500949800020d014020d5063c414020280581802028102c0d6050080a013a8798181b0101402526060280a040b16181802008002c0d60602862050205981802028041acd60602802000b1618180a1880400166000cc36020294d4180a780080a016000300405008354180a6115c0a016
  | 6, 1, 14 => 0x50080a010f1498180a013cc0a046338083405008358003301014a60d506029e402028058000c5e0b40a015010680a01069d59e20a010680a0160003004050097d41402028041a1e60619c04050083581402028059c1e600178360202805418205901c04016052f0da02028058180a5e00802006
  | 6, 1, 15 => 0x601402040b03581405008102c1e6050080a010f3a9814020d3700a016060740414028058560c10014020d60602984050085981802028041a5f65f0301402028118000c01140020d501014ec010687997c0c050080200600030240211001414020d014022e6060080a01069498100a028042c0d6
  | 6, 2, 0 => 0x5b9901402028058180a0101402f660508004050088581812010144416606029ea02028058000c0e8080a0450604c140202805814f4010680a016000303a02008014740a010500a0160608c04050083581812050140816664030de02028058460a01014021e60604814010005981012050080a016
  | 6, 2, 1 => 0x60288014028058180a0101408f86060280405008e180002028041a1e506029ee02028058560a0d0140222600030140200a094180a010b408006060280405009958180500859940d60006c0405008794660c5f8080a0160603c1431028c18180f10008020d66402804660280581e0a10008021e6
  | 6, 2, 2 => 0x66030de020280581402028045c1e6000ac141a00801414200106828016660300e02028058180a01014022c606028400200b918ce02028041a1e6060d0041402805818f9050080a016050c48e0202811814312380802006000200a010b0354040500834ea1e660828041a028058560a0d0500a016
  | 6, 2, 3 => 0x158301471028058bc0c038080a016060740405008e5814c2238080a01606028040500be98183e01014026a601069b805008358189901014020d60003026020280541e0a0d0140216600031b20202889414026e014021e606080040500939818c2038080a016000ac141a028114c80a0101402046
  | 6, 2, 4 => 0x280405008dd4140202bf0021e6050083414028898000c0101402385198f436020280596e0a010680a0160602804fb028118660a010680a04619828041a00801818ef050080a0162f0300a010b03580405008343cac6060280401003598180a10008282667a0083405008358bc0c378080a016
  | 6, 2, 5 => 0x1e8280405009b18182001050020d6608083405008358142001050021e665978d20202805814420101402266060080a01068e18bc33050080a04606029fa02028058183101014028562f0cc1402008019820a01014021e6062f03a0202805818bf188080a01606028040500a85818310e81402166
  | 6, 2, 6 => 0x198303602008018183e050080a01605068285702805804dc028041a1e606008cc050083581e0a238080a016000301431180014180f028042c0d6051080e02028058003d0501402165078280a010b07987a0c0500802006050080a01248358180a102f00a016060800a010b03584007010680a016
  | 6, 2, 7 => 0x5009fe05008798660a01014081e6640cc14020294d8240a210080a016198300401000358660a0101402256198280401000798d60a028042c58615830e205008358180a100080243664028041a02805818fe0500802006050080a01068198000c01374020d51983036020281180015050080a015
  | 6, 2, 8 => 0x301405020594180280014020d6050682805008599960a010680a016060280a010b391814020a014441e600030ee02028055566f010680a016658301402028059560c028042c0d60003004053b1d5418b701014020d6050680a011105981402008003cd661983004050203596e0a01014021e6
  | 6, 2, 9 => 0x60080aa40083581867050040016606028040500c118c80f050080a0160602805030280598202028041a1e61f8280405009a98000a0d0140816506028041a020018180281014020d60002834010005959633050080a5361891c3a02028058180a0101403016050c4041a02811814310106802006
  | 6, 2, 10 => 0x51080405009a98000c1f0080a0150602804051110d9900c0d8080a0160641414020281181823010500a226001080e02028054180a028102c0d60602804046800181420210080a0460602802000b035818670501408166060280a04670598000202804920d5040280405008358400701014021e6
  | 6, 2, 11 => 0x641c1402008019900c01014020d609028041a008018180a0280464166640280405008798180a830080a016010680a01020358100a0280408166000300405009ed4180a388140216605308041a0280580002028041a065060280a015c0598180a18814603962f0301402020018000c05008024d5
  | 6, 2, 12 => 0x60481405110598180a0101403096559bc04050087981805008882c0d6060280a01568598180a59008280160501402220b07981908050080200600028040529949400510501402165060280405023519960c0d8080a016600303602028058180a0280554166198303a02028058240a010680a046
  | 6, 2, 13 => 0x6028040500b5581447010500a016050c40401000798180a028042c396000300e02028114000c052c8040450643014020280581814028042c0d606028040500c2d9960c01014020d60602984020289981414028042c1e6658280405008799800c01014020d606028050a0280591c0c050080a016
  | 6, 2, 14 => 0x280a040b0794180a0101408256062c01402028118000c008002c0d5060283a05008598180a01010001e6000200405008354000a008002c1e506028040100095818b00500802006060c404050203580008050140258500030de02028114143101014081e60c8280405009698183101004000d6
  | 6, 2, 15 => 0x30621d028c1418b0338b40a016060292202028119980c01014020d6060292202008018003d348080a015060080a0106c119740c05014021660600a1a05008358180a16814025a6158301402020018000a238080a045000288e02008014180a0101402d76060280405021a98000c028102c0d5
  | 6, 3, 0 => 0x604804010003581802028061e0d6090280401000798180202805a00d61983c14020294d9900c050a00a016010140204068798180a01014030e6000316402008894180a5e014021662f03036020280581491010680a046063080405008358180a028048616605308040500879814910106802006
  | 6, 3, 1 => 0x60c43a02028059d60c050080a0162f00834050083586602028041a9560643036020280581912050080a04632028041402805a220a01014021e6000302405110594bc0c01014020d60602804016d001814020d014030e6061c40a010b0358c80a0101402226060280405880058240a01014081e6
  | 6, 3, 2 => 0x60280405021698180a570080a046000317e02028054180a0100400956060280401001698003f050080a01518874041a0280580019050080a0150606c4002028058180a0101628016198300405008f18000c0e81402165001901402028114180a02c4c0216606028400264805800640500802005
  | 6, 3, 3 => 0x511c3a02028058180f01014027565d030de020280583267050080a0162f1a4041402805814470101402396052b8041a028118180a014580a016051a4040500895814020d014029e600030040500a154ce64050080a046000305a05009694ce6405008020060602804058a8058180a0101408956
  | 6, 3, 4 => 0x60080a01112558180a01014031865583036020280587a67050080a0160645c1402028118180a4781402166060280405023818144201014020d6078083405008358100f050140216600178d202028114c80a0101402b86100083405008358005e3480802005061b81402028058186716814025a6
  | 6, 3, 5 => 0x602804010026195e0c038080a01655808340500835814020280408066000280405009b15d23d050080a0162f0080a0106879818b0090080a226001ac14050085947a0a0112c0a016060080a046d035814020d01403186060d06202028058140202804084961583014070280587412050080a016
  | 6, 3, 6 => 0x11c3a020280541802008001a95615848141a0280581812051000a01600028041a028114180a0100400756060280404000598180a8d0140216606028040502335818b00e8080a016001a404050089541e0a101080401605008340500b918621d01014021e606028040502261a320c050080a016
  | 6, 3, 7 => 0x50083405020358180a01004005262f0cc1402028c9814020d004000d6100080a01068798ce0a010680a046050083405023398ce0a01068020060546c041a028058003305008a6005061b8040500b358003d0d8080a0150619c1402028118000c370080a015060080a0406a558180a8d8080a016
  | 6, 3, 8 => 0x51c4041a028059745e348080a01605008340500ae19900c3b8080a016060280204000598002b0601c0a015040280405008118180202804449862f0cc1405008598000c0501460395158301420028118003d01014020d5078080a01068798191c050080a016001080405008354180a0101408526
  | 6, 3, 9 => 0x5008340500ab58180a008002cca676030140202805a3c0c050080a016000303602008014000c7f0080a225000301e070100547a0c05014021668e8301402028058180f050800404605008340500aa98560c05014026a60606c041402805814020d014023260602992050085981823050080a046
  | 6, 3, 10 => 0x40282805008598140202805c81e6060280405008e58180f05008026a609028041a028898660c0d814021660647c1402028058180f05009ba0160618804050083582a0c050080a01606008ae050083595602028041a1e6010680a01110358180a012880a046040280a01110598000c0d8080a045
  | 6, 3, 11 => 0x2014050205941802008001a756000083401000354141d010680a016000201401000594660c028042c0d606029e002028118000c01014080d5000280405020794660c378080a016050083405008e581802028101a98606008020006a618660c038080a016310083405008358041a0a014020d6
  | 6, 3, 12 => 0x300405008414180a01004002e65d028041a028058180a39814020d6050080a04068798180202c80020d6060280a01130598186701014080d6050080200068798ce0a01014081e60603c40020088981402028119c1e60619c0401000358ce0a01004001e600028540202805400020d014080d5
  | 6, 3, 13 => 0x1891308080a016060280a010b24d814bc010680a0160508084020a00581e0a0101402496060280405910058180a3781402166051c4040500879814020d01402436060280e05008598140202805701e60048404050083541402028103c526
  | 7, 0, 0 => 0x602804143301402e0006028042d028118000c050085a010032ac180a010140204706028042d0a01402e00000303a02028054560c050080a01023af81867050080a01700030240a028042cc0c050080a0102079c1812050c4040500b8301e0a0101402047002f8180a0101402c00000302402028894180a100080a01023b2cbc0c050080a017
  | 7, 0, 1 => 0xcc14020d01402ccc55830140202805cbc0c07828040500b800660c050080a01619830141b0101402e0c58048140202805cbc0c05080040500b800180216814022260603c14020d01402e0c05308400202805c000015828340500ab30180a100080a0170002862470101402c0006028048f02805818b0050c4040500bb21560c050080a017
  | 7, 0, 2 => 0x31fc0a0101402c00198303602028058560c07828040500b800000c050c40a305060280405008102ce001e8301402028058180f050080a010f3800180a013240a0160603c140202804a6e5e55830140202805c000c050080204003320180a010500a01700178660a0101402c3306028040500949c660c050080a0106b8cc1867050080a017
  | 7, 0, 3 => 0x3014020d01408c0c33828620202805c0000050680a010b2800180a01068020060003014070101402c5e06028040500889c000a18808340500b000000c05014021650602984020a01402e00060280405009618180a01068280500b800180a188080a01600028040500879acc0c05008340500889c0033060080a0106b000660a01014021e6
  | 7, 0, 4 => 0x32100a0101402c0c050080a0111079c186709028040500b830142001014022270004814020d01402c00060481402028058005e060280405023000bc0c050080200600030140202811a0c5e06028041402805c000c05014021606b0001420210080a01600030ce0a028042cc0c078280405008c1c180a188080a0106b800180a378080a016
  | 7, 0, 5 => 0x1405008583ca00060280405008958000c58028040500b000180f050080a046000301402008003cc00060c40405008358560c05008280500b800000c378080a015000286202028043cc00000300e02028054bc0c050080a01193800180a100080a04600000180a5900802a00060280401298018180a010500a010f38ac180a0101402227
  | 7, 0, 6 => 0x481402028043cc00558301402028118005e051a4040500b0001491010680a0160603c1402028042ce0006029220202805818b033828040500b800560c050080a046000ac180a0100400c00000288e02028055560c050080a01113800180a01014026a60003014026e81402c00000300a010b0354000c050080a040f30304612050080a017
  | 7, 0, 7 => 0x301402029d802cba0603c140202805c180a01014020d4abaac180a0101402ad70619c140202804b4e00061a40405008358000a57008340500b2f8bc0c050080a0170019cc80a0101402c00060280405009698000c052b8040500b0000064050080a015000301402008c000cba2f030140202805c000c078080a01113000181201014020d6
  | 7, 0, 8 => 0x301402028102cc00060280401000598000c050080a0166b000180a0d8080a016060280414028042ce00000301402020014180a0101402220b3ae9560c050080a017658cc180a0101402ec019830140202805c000c0500828050230001917050080a0160003014020088800c0c05008285702805d903306028040500b800005e348080a015
  | 7, 0, 9 => 0x30460a0101402c00060280a01020598bc3306028040500b800560c050800a0160003004053b0041ac0c33828040500835c000c050080a0129300014020d014020d60019c14020d01402c00000cc14020294d4000c050080a0106b0001867050080a0160602804050083530e0006028040500b398000c01014020d4ab000000a010680a015
  | 7, 0, 10 => 0x30ce02028041ac00338280405008798000c01014020d3ab00000020d014020d500000100a028042ca330603c140202805c0000060080a0106a800000a01014021e50003004050083530c0c0500828050090dc660c05080040500bb00180a188080a0170003014050085994c00000303602028054000c050080a01563000180f0508004016
  | 7, 0, 11 => 0x3014200105002c0c05080620202805c180a100080a011338000002028041a1e500304180a0101402c0c05008288f02805c181205008340500b800bc0c05014021660002804050087958c5e06028620202805d563306028040500bb2c1812050080a0170602984310101402e000602804dc028058000c050080a011730001402028041a1e6
  | 7, 0, 12 => 0x603c240a0101402e00558301405008598bc0c050080a0112b80018b7050080a016000cc180a0101408c00198301402008019560c050c4040500b830240a100080a0171983014020a01402e000003014026e8054000c013700a0106b000180f05014021660602840070101402e0c07828620202805c000c050800a010b31781812050080a017
  | 7, 0, 13 => 0x301405008882cc0c33828040500811c00c806028040500b00014020d01402046000001402028040ca0c050800405009a9d560c09028040500b800180216814020d60003040070101402c0000028040500925400c1060080a0106b0ac1812050080a017062dcce0a0101402eab06028de0202805c000c050082805113030240a01014021e7
  | 7, 0, 14 => 0x30240a0100400c00060080a01020358000a0101402040f3000180a610080a0160604814020a01402e006603014020280580000060280a040b2800000c050040016500000100a0101402a00060286202028118000c050c40401003000180a0a014021660032c180a0101402c00600301402028058180a18808280500b801560c378080a016
  | 7, 0, 15 => 0x3c14020d01402c0c05080040500835c186705080040500b8001420010680a0160003014690101408c0006028d202008018180a18874040500b8301431010140239706028d2020a01402e5e06028040500835cbc0c33828040500b830240a01014021670017814020d01402c002f0301402028058180a010680a0106b8001812050080a046
  | 7, 1, 0 => 0x31bc0a0101402cab06028040500835c000c18874040500b2ac1867050080a0170608c1e0a0101402e0055828041a028059560c050080a0166b800bc0c01014020d6001781402028043cc00060280405023698560c050080a0106b800186901014022260003014d90101402c0c050080a0106879c186707828040500b80018020d014020d6
  | 7, 1, 1 => 0x30140202805c8c0c33828040500889c000c31028040500b001560c01014020d6002ac1402028043cc00050083405008898002b060080a0106b0001802028041a1e600030ce0a1681402c000603c040500835800001e828040500a8001e0a01014021e60000014420101402a00060800405008358000c01014025306b000142001014021e6
  | 7, 1, 2 => 0x18671681402a00060280405020358000c05008020006b0001867050080a046000300405008c01ac00060280405023398000c338280401003000000a010680a0450000014020d00400a00198301405008598180a010500a0106b800000c050080a0450619c14020a01402e3306028620202805c006205008340500b00014020d0500a016
  | 7, 1, 3 => 0x1402008003ca0c5b828400202805c000c050080a011cb00018020a014020d6000280414028043cc0c05008340500811c000c05009620500b0001812050080a2260003014b20101402c00060080a01110358000a0101402220f3030ce0a0101402b8719830240a0101402e0c050080a010b035c000c051c4040500b030460a010500a017
  | 7, 1, 4 => 0x187101014020d60003014bc0101402c000602804050090d8000c01014021606b000180a028042c586000301431028042cc005d030140202805818b707828040500b978180a0101402047000001802028101aa00000280405020794000006008020006a800180a0e8080a016
  | 8, 0, 0 => 0x602804050094d8bc0c050080a01606028041a028058180a010140204606028042d028058000c01014020d5000280405008794180a01014020d60619c1402028058000a010680a015000301402028054180a348080a016060481402028058000c0501402165060286202028058660c050080a016
  | 8, 0, 1 => 0x180a0101402166000301402028114000c0500802005060280414028058180a0101402226060280405008c19560c050080a016158301402028058180a01014021e60603c1402028058180a100080a016
  | 9, 0, 0 => 0xc050080a015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe620f2000000000028a5acb75cc65e48aff20c01fe27c60700673436eabad29a45
  | 0, 1 => 0xffb6ffdd116519528037c03ffffff81c019120d457f907f8006734ca95ffffffff
  | 0, 2 => 0x19000d001d839f8ffffffcb9577bf7fffff22ff057ff6ffdd46400340033be1bff
  | 0, 3 => 0xfffec0e000001f8ff74833401fe41fe0aff20cd00627c60703ffff03ff884f803f
  | 0, 4 => 0xff22ff050066005c00000007eba409a00ffffffff8c80068000000c875cdfde5fa
  | 0, 5 => 0xdd00fa80090022b10830000440e643fffffc0e06efc66f00037c03ff89f181c0
  | 0, 6 => 0xd1a80001f8ffffffcbfffe41fe00ffffcdfa8ce686d0377f737ea01900140
  | 0, 7 => 0xffffcde2ff90ff817ffff378001be65ffff21ff02ffffe07008808c81401be01fa
  | 0, 8 => 0xddfdc0e07fffe07039bebcb9401be01fa44204000737f6070313e3038189f181c0
  | 0, 9 => 0x3b073f1f806f007e86524348b89fb81c0c4f8c0e07ffffffe8ec1cfc7e760a7e35
  | 0, 10 => 0x80d880e0737f607000000c81432007e3f19cd00a000001902bffff37eb45bf65ff
  | 0, 11 => 0xdf00fafffffff000000fc0189ff81fffffdc0e00003800fc037403ea76007e00
  | 0, 12 => 0xfff8ffe05defc070000000001fff181c0ffffc0e07ffc7ff0374833401fe41fe00
  | 0, 13 => 0xff20f2007f907f81777e303800000643fffffffe00c8086817fc830001cdfde5fa
  | 0, 14 => 0xff20ff000cef86ffc033402ebfe41fe00c4ffc0e00000000ff13ff03fffe41fe3f
  | 0, 15 => 0x22df32ff8cef86fd777e7378a00007e3a00df0dfff37c60703fffb3781ffff81c0
  | 1, 0 => 0x3f1afffc66f008b7ccbffffff81cac4f8c0e02e90a6817ffffffea440e643f
  | 1, 1 => 0xbb00bf007fffe6f0313e30381cdff81c0ff20ff007fffe07179883c801fe419a00
  | 1, 2 => 0xbb96bfdd7fffe07d4037c0381ffffffff3b063f1d006f007eb77f737ebfe41fe05
  | 1, 3 => 0x3b073f1f8066005c2ef7eff8001be01ffff20ff055dec5ff0313f703ea01b001c0
  | 1, 4 => 0x3f1f8cef86ffc0000340033ba1bf5ddfdcde0625860600ec1cfc7e01be01f5
  | 1, 5 => 0xfffff2e0737f797e8673402e000007e00fffff2fd0cc206cc3fedb030033901b40
  | 1, 6 => 0xfffefffd737f79703fc83c801fff1ffc0fffffffff35b796eaef7ecbf5fffbfff5
  | 1, 7 => 0xff20cd007ffffff0000000001bbf19bc0c4f8cde2fffffffe80000340a33901b40
  | 1, 8 => 0xfffdfffa91011902800080015452d7fbafffefffd7ffffffffffff03ffffff9bf5
  | 1, 9 => 0xa296b2dff310790000000340bffffe5fafffffffa8c82868d6ee5aff75ffffffff
  | 1, 10 => 0xe632f2400000068d798c3c901cc65e48a80d880e07ffffffebfffbfff5cc658080
  | 1, 11 => 0xffffffe07ff47fd028b7acbf545bf65ffffffffffe2186020377b736ebcd6de5ba
  | 1, 12 => 0xff25ff1a80001f8ebfffffff40092004500003205627460503ffffffffcc65e48a
  | 1, 13 => 0xfff8f2e00000000140000fc6bffffe5c0ffffcde000001f8fffffffff5fffffff5
  | 1, 14 => 0xc4f8c0ffa2102681713e3cb9589ff81ffe6b6f2dd6efee07c3fffbfff5cdf1e5c0
  | 1, 15 => 0xa296bfdffff6e6dd777f73780339a7f75e6b6f2dd000000003ffe33781cc65e48a
  | 2, 0 => 0xffedc0a0737f607c3fccbfd0001be01ffa296b2dd516fc07000004000b45bd65fa
  | 2, 1 => 0xd800e00c80868168b7ecbf5fff19bc000000005514bd96fc0000007fffdbff40
  | 2, 2 => 0xffb6f2dd514b596e8673436ea339a1b753bcd3fbaff987fa03fc83fc6a339a1b7f
  | 2, 3 => 0xfff8f2e07fffe0703fffffffffe41fe00ffffffffddcbdfefffffffffe000e003f
  | 2, 4 => 0xce786dff13ff038033be01c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf8c4fc10000074772a212d3700e77c68bffc400efe87c74773e31072e8aef69647
  | 0, 1 => 0xffc4ffdc6be185d5c00ec03bffffe0000f8ff1c55ffe27f883e3138d17fffe2e23
  | 0, 2 => 0xf8ff1c1197838b88ffffc0c07f18979fcffc7ff11ffe27fdd3e313f3f80e7607df
  | 0, 3 => 0xfffc000000007ffffe313f041ff89feabffc41c10687c00003fffc0007a187d003
  | 0, 4 => 0xffc7ff55fc620e5d0000003beaef69603ffc4fffe7c620e0800003f3f9f1f9f9fc
  | 0, 5 => 0x3800ee001d8022f4303a0000e060603ffffe8ee7c7e0e08000ec03b9a1f151dc
  | 0, 6 => 0xfcfe00007fff3fffc0c07f189f820ffff1cba7c620e083e3f3f3f9a1801154
  | 0, 7 => 0xffff0301ffe3ff88ffffc70400077c7dfffc7ff33ffe2000001c0c0c0600760198
  | 0, 8 => 0xf8fc00007fff8000f5fec0c06007601dc073b4301fc7e0000343e3afbfa181d1dc
  | 0, 9 => 0x2f071410001c007701cec0c8fa1f00000d0f808007fff8b880bc1ffffe5e082e20
  | 0, 10 => 0xd0c0a8ee7c7e0e0800003afbff189fffff8c40000000071a2ffffc5041510969fc
  | 0, 11 => 0x3b00aa7fffff8800003fff9a1f60003fffc000000018000c00e002a85e082e20
  | 0, 12 => 0xfffcfffe7c620000000ec0007fff80000f8fc00007ffe7f883e3107041ff89fe23
  | 0, 13 => 0xffc4b4107fe27f99fe3f000000001c7dfffff171003818180fff100001f1f82820
  | 0, 14 => 0xffc4bc107c7f8e7fc000002a9f1897820d0fbe8ee00007477f43efa3bfff89ffff
  | 0, 15 => 0x73be3effc7f8e5d35fec0c060001fffc003b4befebfc00003e3f07041fffe0603
  | 1, 0 => 0xfffe7ffe0e0801cec0fbffffe0003d7fbebef839da180ffffc5c400e07c7df
  | 1, 1 => 0xf8c4bc107ffffe7f343efa3bff1ffd1dcffc7ff11ffff8000fe312d041ff882820
  | 1, 2 => 0xaf84b7dc7fff8055000ec0001fffe28202f041710001c00663e3f072e9ff89fe23
  | 1, 3 => 0x2f0417107c620a4c3e312f040007001dcffc4ff11fc625e7f343e3a3b8007001dc
  | 1, 4 => 0xfcfe039da5f7c0003f3f9f1f839fcf8fc1c10686074660a0105040007601dc
  | 1, 5 => 0xfffffc107c7e5a6e3e31052600001fe20ffffb4dc7c620e4c3ff100001f1883820
  | 1, 6 => 0xfffcfffe7c7e7e083ff13f041f1f9f9fcf8c4fcfe7c627e6e3e312d371fff9fffc
  | 1, 7 => 0xffc4fc107fffffff000010c07f1f9f9fcd0f8ebefffffffee000000c07f1883974
  | 1, 8 => 0xfffcffba0381f1a2c000c00075109ffb8ffc4fffe7c7e7e7f3fffc03bffffff9fc
  | 1, 9 => 0xa884b4ff83807180000012c8ffffff9fcffffffba14020a083e312f371ffff79fc
  | 1, 10 => 0x73be30000000e5d01ce38d100e77408880b8a0ee7fe27fee3e3f3f3f80e760000
  | 1, 11 => 0xffffbc107fe27fdd3e312f3f9517f69fffffcfffe001c70223e313f2e95f09efb8
  | 1, 12 => 0xffc4ff1000007fee3fffffff80076004700000301e86074553ff12f3f80071c088
  | 1, 13 => 0xfffcfcfe00000011c0003fee9ffffc600fffffc1000005e7f3fffef371fffffffc
  | 1, 14 => 0xd0f8e8ef839da591f43e3afbfa1f601dfa8bcf4dc7c7e5a6e3fff3ff71aff1d7dc
  | 1, 15 => 0xa884bcfe7fe20e5d3e3f3f041f189ff74afbfb4dc03818180ffff072e80e01c688
  | 2, 0 => 0xffc400007c7e0e5d3fffffc40000001dca884f7ddd45f80000000c0007517969fc
  | 2, 1 => 0xd0f808ee0381a591ea2fed371fff9f9fc00000045d443da6ec00000007ff89fe20
  | 2, 2 => 0xffc4b4dc57c3dbeefff1c7eeff188bf77ffc41fba7ffe7faa3ff13fee9f18839ff
  | 2, 3 => 0xfffcb4dc7fffa180ffffffff9fffffe23f8fcbcfe54425a6e3fffff3f8000601df
  | 2, 4 => 0x7c638e5df43ec0001f1fe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 33 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 33 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 291 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 291 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 291 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 291 then wireAt i else 0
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
  | 4 => 27
  | 5 => 907
  | 6 => 2431
  | 7 => 518
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf19b8fd7e142300fe026ede5d39d18ddd309aec1ce7cc619c869d70ec7d66cf2c7bbf2b1c3631c3ac0157f67afa0edfba9f52712a46dac2c8218963b7944272b6a2d525564999d935c30de1a547929cf519c74d846693309376b2cd829176b1b1ca1ce671b45cd1916a01e67
  | 5, 0 => 0x13ffe50313d294b213984eae12ba000912857f18127037711204503611defc601123b9b6110d57ae10e1078e106c1999103cdd2d0fe383630f75b0f30f586f7a0f5770040f4edbfc0ef43f040e1f84460e0551ba0ceeae850c97884e0c005de30b8c13510b6d2d6f0b4959530b421e740ad678a70aa0e22c0a7636890a5bfb47098448750955c10108c9527908bb2bbb08b47a6f08b46d5107c9f3c007bc7fc907b4043607acbbe2077f1cbc0701241406376bb706154b7705df92ad05d65b6e0590fa070554bdf6051582a004fb00430497631f04714ffc046bbe17045629b90400e12e03a491dd03762add0368bfe702a5056e0182928b015ed70f00331187
  | 5, 1 => 0x2771f82227567fb0270d52a326f269b326da064925dc19c5252fa98f250cea5a24d6e65524b4c28b2487d8ab2477388c23fe67a822e97a3322ca97c422a781fa225e4919224ad9b12248ecbb2237edd722036b8a21f98d9721e62a11216d7a3821412ed0210d330a20ecf69420dbe0ac20bb71d520a16037207a0296205cc11d204549321fc514821fa4a2421f66fca01f45146f1f2c62121ea855b71e5b24051ddc5a801dd582d21dd17c301d7e65fd1d53e53c1d517c1d1cf94b9e1c4daaf61c43610d1af5c5311ae87a1c1a99b1c8194914c41919229118ce4563189d091c183664e116c7959f16984a9f1671c000155c33f914a57554147c5e31147a7c80
  | 5, 2 => 0x3be507a23be4467f3baea5363aec227a3ac937f83a63ed503a600f1b3a47077a3a2314f13a2053b838baf3f33896f2ff37de57ec36e1d29b365a797a3653434c3607db3a35c72fed3521345c349520fd3413545f334acb1d32de71b93225ab8231fef06431ed082a3163ed563151a5e831513d233128373f30ead96730c9662530ab672330a5445730643156304966122fa505202f496efd2eddd8e62ec0976d2eb1ac052e6185372da292fc2d75a4bc2d3c86422d2ccf662ca0bc072c96022b2bd07ab52b9d21d42b295b8d2b110e752ad88cd72acfd1142a7454f32a43bdb529f668c6297d4b2e294fba6a28b19eba28af0f2227d2f8de27c728fc27c15b08
  | 5, 3 => 0x501f7f6e4fabd6564f6cd3ef4eca71f04e6ca2fe4db1f1634d86f1124d5bd7454d25de044b4964224acf225f4a5212a74a386d4849f9baf8495a7c6d4910229f490bfad2479b3bee475f5a0a475df73546982dd04675116846350c6645bec21545a24dbc456c2c50452c95ff4501006944f7360344afe8bc44753636445eab0944417414441d8edd440e11d343e2c35c43c13f6443917b7e432dd54842d40bab42c8b26d42b148b74294d34c422c88e241d8fa5041cda712413a3cf6410624c640a2a446409320ef401f04723ff0debc3fe561fe3f1f9ea13f0f45cd3eff9b933efe5bf63e9d7cfe3e7bdb3c3e5872673e0c6f773d7cb2043c5785a23bf7ccec
  | 5, 4 => 0x6141224361112fe560a19771606c39ae5fc451835fae814d5f8ee12d5f68a9365f00f1455e3ee1675e212f2d5da56bf65d88f3125d81d5df5cf348025cc0eb535b0a049759e07bb9599fea5958d9178758c2c6fd587c92f457b43d0f579b6b65576bff6b57395e0956fa989856ed10d556cfcf5c56a9d78a569939d656846ff55644c3cd561dc42b55fb87a655dd7ca455b8b06e5562fcac5558c17b549a4ac85490d7a3548dbe3c546707aa5466b4e7543226eb53db321d53bda56d5331920e53098ed552fe10aa52fcd26152dd4bf352bc576e52b494f1524699ac5231ee735228819251ad22195162311750d61db850b402e950af715150aaee3050544ac7
  | 5, 5 => 0x72ef4fa272e90b6f72d89bea72bb763c721e35b271c518ba70f1e388709332d070914ef8708bb60f702fd4f0701cf4a66ff9b2446fe9af1e6fcf7c926f14c6696e9195b86cbdc00c6bfbbaf16bf30b8a6bd16a806aa753196a9ffc5c6a5a41316a0c2dc36a00ee966a00723769824dff69745ed869592dd86927953668a10beb685adb43682348c96814f88c67feea3b679f09076788c198676679d6676595866731ccca672a002a66ad73996691d6eb6686b87b65faa51c65a46021659e9c6b659d3459656b876b653667d865184cc26505990364dd7991648f534e63e1849a63b4cb7f639ac23563555d9e62ae114f625f42146219c07961f19aa861c1332d
  | 5, 6 => 0x83ee79d683d5b7698371c0f682792a79825c59ea81eb5168814b3bfd8138775080ffe0b180cc89b18038e1bb80145ab980055d777fe81bfe7f1902ea7ef2b1a77ec8dabb7e5bf7627de9d7737d5789437d346cdb7cd5bc237cd542697caf569a7cae874b7c85922f7be82a607bdfbc4f7bcae8e77b674cfd7b53a8f07b12f6c67aecab4a7a86e3677a809ad77a55d19b7a4f30ed7a24d2d279a55d8e79194a2f78fb772d78e48e2c78ab6b3c788d0285782e51cd780242b177fc31c8776d45b77700b2d476ed86bd76cd4aa1768080cd762488c1758e41987517cdda7512e03974b91d227430f06f73ea1ca073875f8a737b63017375ca2f73051bfa72f86fc1
  | 5, 7 => 0x93fa0fbe93f81db1938a3e909307cd8b92ce1f13929b1f7d928b545d927bba2c92273e609223be0891ff40fe919b2b019197aaa991469112913d335e912a48b79066665590397c758fcd2c5e8fac0d398fa40d598f6866798f2345b78f1ff9da8ec604988e5851788e3b37fe8dbc10688dac6c488d7fae5e8c48a0d68c1ca3678b84ec7a8b81749c8b7a1ddf8b39b1518b37d44c8b22f7a88b1b5dcd8ae521fc8ad976ef8abd1cce89c92b4289505a3288fc8b3488f189aa88e62a3a88be5f7b8888f5368850b45587e4d9d087e1305b87af202587551cfc8728da6486c4d473869393868682d19e85ea6c4d85a645548542731684cc18da8461cac883f764c7
  | 5, 8 => 0xa5d88301a587ef79a571541da564a793a4d96244a4aeaeb6a46ab5f0a4205ca2a39baa74a3944943a371dd51a36e1e3da2e5c9f2a2e2e1d2a21ab8f3a0cb89369fd4b0e69fab8a059fa258349f50eb269ea22bc19e8b334c9e6486e59e09605b9d5a802f9d2b73f39d20f50a9cce6cd09c867a959c8611d09c6637919c5d0bec9c5ceb8a9c09d5579bfa67369be9739f9bdceb779bb208479b7dc1f89b7758f99b7483d99b715ea49b50d8189b49b8c99b37dba19a2bada79981941d98851a809790c3c6971bf8db96e9e378967d58409600106295eda81095c2fe0a9586f67894fe3cda94d8025494c43e2394adac8894a121dd949733169466909a946055f0
  | 5, 9 => 0xb4d9c79cb4d8a491b4b5a76ab3ef7083b3eae622b3c5cf7ab3b4bc20b34fcdbdb32f23d4b324a4ecb30c8635b305e1feb3054767b2d1273fb2a785d3b2945323b268a6d4b212b05ab1c09175b1861eb4b169e113b10f2980b10ee878b10e8c60b0afdba8b059d610b00a13e1af97ab48af7648c1af02f7cfaeea3562aeaf6c03aea1600cae706143ae4b73bdade6b0fcadc00e47ad7cccf9ad7173bbad615d8facff2e02ac4461baabfded92abef8951abc7f59cab7ef357ab3be23dab0ac33baaeaa4e5aa47204fa9b0afe9a97adcf9a97a1359a94442bda833feaaa82e9d01a8057101a7f7bc8aa7e30ab1a750aa6ba70046f0a6f1f9b3a6a4a073a628d5e1
  | 5, 10 => 0xc75168a8c5b112dec59fc0aec5921f83c4d4bf06c49c0200c448aba7c3f79baac396635bc36b884bc333797fc287c799c26e32b6c240d00fc1f7fab9c1c09b5fc1b944a2c18f0d0bc16e4a72c12042a6c1167097c102f9acc0f68211c0708bd0c06cbe93c059166cbffd5d69bfde9ce0bfc5ac50bf9a9619bf302a35bf127b4bbef91149bdd20a3abc7df7d6bc5034b2bc49544abc20f7bdbbfaae96bb922986bb7edd1bbb54541bbb061627baff17e2baa306eaba97a12eba489460b8696c95b82a782bb82a2ef3b8049893b7c7d3f2b72d2784b6c4b8eab6a7e85bb6964efab63b08a3b62f9937b5e7ec3cb5d85e5db5b223d7b57cd3a4b55d01d9b4fad3f5
  | 5, 11 => 0xd6cd5221d667abafd5f9d715d56f3979d569cf2ed56905a4d50a3290d4ca5a0fd4a93385d4a3ada8d468dee0d45cd41dd4292597d4063ec3d3df83a5d38c193cd37e654fd3581d76d31c46fdd2d6c1bdd2d3ddb4d2c4ed02d2bd9645d28d1a37d277b693d25262bdd18accfdd0d20906d0c2ac87d0af71d2d0826981d045f5a7cfcffbf1cfc0be03cf77926acf53a206ced5b2eececf96e2ce8a324bcddc79d8cdcde70fcdcd228ecd37041acd080362cc5a96aecbfe0db4cb9dafdbcb0364e6ca643e0eca414cacca3feb16c9a0de8bc98d7a86c92ec9cec927d3aec90fcc94c908be84c8b6aa8cc8b23f65c8abcc3cc82a972dc7cae821c7ad4639c759d868
  | 5, 12 => 0xeb8b7e3eeb82f204eb7502ddeb6dfb29eb1b6e2feaf985feead07b4feabaf0c7ea23eccee9fdb248e9af1405e990cc0fe985edbfe9603af0e905edace904b8b0e8bef6e1e822043fe7fb4921e780b900e77104a7e718f0c7e6fe28b8e6ea8aaae6a76407e60c1fe6e5ceabb2e5c7dab8e5a7ff4be5572061e52e6b12e5295c25e4cd9420e4b11416e482b6f2e448ab41e421b0a2e3e339b9e3c1d732e34e8640e250592fe1b85703e07990c7dfb45692defdfa91de24a900de19948addea5fb9dd7b6dd4dc07b689dbda7165db87d582db74bc77daa5302eda2d3028d99f7cc1d88b5c8ad86beb13d84c483fd81e6830d7baa53ed7a1487bd795ff0dd7212213
  | 5, 13 => 0xfc87876cfc4bdf0dfc18a2e5fb60b1c3fb590deafaf4d96bfaed60d1fae209a8fad49e64fa7d7a9bfa68dbccfa34cc8af9f2bc57f9d6078bf966a8f8f8e140f5f87ff6d2f8552d96f7519363f71871dff705609af6c58004f6afb293f68c5e80f670ee1ff645297df62dadc8f565de1cf4eff3a7f4547d69f41130fdf3cc26d3f351d816f32669b1f2e68d42f2bc5fc9f28e77d8f269eedef23b1c21f2304c6af1ede64ff1c86833f1be7355f1b361ccf13c54d4f09f7f94f09bc323f09adf86f0124c6ff0072691efb04f33ef9c23ccee7e4df7ee58fa21ee186a88ede2d17eedccf8fdedadff26ed21ebc7ecae6a47ec2d07c2ec24d236ec148d02ebdc1242
  | 5, 14 => 0xff9fe113ff6b27afff1cbc2bff127368fed98cb1fead55befe9fca13fe866009fda179b9fd874095fd42e1d2
  | 6, 0 => 0x5cb228a05a6a92d05a67f11056dd09e055b65f4055117fa054eb9050547f87505304ddc05282ac1052113ca0515ad5c050be13904fcb53c04e53d5104e366e1049cd408049cbf2104868c99042cf214041496a10411d7ce0407b84903f088e203b5e5e903a47732037e42a2031b25530316ab75031436280310647d0305f88f02fb182402dd4af802d7b68402aad8e5028ba2db0275ba3c02723e8302714a8b0249e0dc01fcf09001fa9aa101eafbdc01e9167001bb25e70195e53b018ad87d018aaa500182928b0171deaa012abd690123132301132df20106f93800f602d600ec6a2800b46f12009b257f00988d36007ae5d9005b5bd00009a84900006513
  | 6, 1 => 0xdc41b950dc39dcc0d7ea6b60d64d7280d14f4620d0d0cec0d017f180cf293570ceeae850ce438740c7219fb0c6442c20c5825150c4e07950c44e77a0c2944a50c0926f30bd083430b92fe500b8b0e640b6453460b5faf070b4834000b0a0d470aec4be20ad83fe70ad639d40a95a9480a0a9cd009e47caa09dd977109c1998109bee778099fbfb709963d76098045f8097e8971094eef6a094bd591094a8c4d090b75d7090b0ea008fadac108b46d5108b32f4d08930f90080eb65e07c0dde407bebadc079a495a0767ff0b0743171b073490940723e62e0709fc1706f6912806e00d0c06b906bd067bd036067229d9065509120625603705dd65b705d93b0b
  | 6, 2 => 0x13856e1d13563d92135345c51314808b12f33d6d12e1fd3a12dfbe3b12ba96b6128ee29c12872fa412857f1812816d0c124c541f1242871b121598db11ec1f3611e9c8bb11defc601183070811600bd71147a3e5114779611146f90511209ddf1116768010e8f32d10bb6602109d7f54108a63211064af33104cab731020b1db101e5c6810148b421002e6fb0ffa7feb0fe7e4e10fc4edaa0fc480530fbe106d0f85a7b30f47d8700f31fd0e0f1856a80ef43f040ef334200ef2bc500eefe14a0ed4e4720ebe28290eb501360e9fcc080e6aa20b0e661f960e5217930e4b342b0e3b84b60e2d19890e1309630dfb131f0defae890deeeb1f0de61f830dcc95a4
  | 6, 3 => 0x1a81b71a1a7dadc01a7a80db1a404ce91a15326519fbe32c198b5690195f7430195a01f61944d73e1929336c1921bd37191d249a1908f28618f451c718c30c7f18885d7b1886e8891862019b183209ed182837d117ceed351797c5f91797be3e175c431d174a07b617170405170c809616c8c6fa167e43791675c5e8166d6905165250f9164969a2163c630c162990ae16164c01160bd22e15dbf44f15cc54e915b4aa2d15a63ccb1588fb521584e12d157b115d15538b3d151a1ba51512d2af14f4da8514c5ab2114bc695b14ae738a14829445147c5e311468faea145db8a314401599140a4a321409312d13f1d01113a6ea75139bcf061395f3d3139148db
  | 6, 4 => 0x214d9a3f21232dd1211ab642209d2e052096ae6e2056e73a2020f11d2011469a200e8bfe1fd601cb1fc942531fb8c0521fa668601f8b2de01f66fca01f4297af1f3093441f271df01f2029b81f05a4041ef0ebb21ee1a9111ecf10d51e82f8591e5595b21e5417921e48fa021e21e6bd1e13f64e1dfb0b3b1dfaa2761df6e4fa1df1f33f1ddcec521dd19c921dbce6a31d95d35e1d65dfe01d61377d1d54e7a61d1d0a8a1d128ffa1d0d91fa1d01a1981cfd437f1ce9147f1cd5241e1ca87acc1c9f5b061c880e9b1c782fed1c6806ef1c4f4e3d1c47f0511c3d0cc31bf2c4b61bf09d851b9bbe8b1b9a05171b530c821b386f901b1d00451af01f9f1aad09c2
  | 6, 5 => 0x29aa03b12984e2502962e93a294bc9bd29365b90292b96652900eaf528fc5d39289ef64028960ff82870b65228656f4e2839a41028129bc427fc4ade27ee9b3a27e07bc527cd189d27b45350279d6687274c75c8270d52a326be1635263032c9261b6be326117e5d2610c82a260f6e3d25bbc8ca25ac5da425a317f42594ed4825894ddf256e45e7256c3388254e209f2544673c252fb56b250d82d0244e871c24393d132433cda0241d2fd823e1b79223e163702358b0d5232ff0322329fa63231235b122dc426022b46f1f22a8142a22a0e31e228a46c0228213ca2249cecd2227ee162204deec21d4889f21b2e97f21b11fbe2197575a217ec63221795897
  | 6, 6 => 0x30a978b4309e63f73096c46230643156305fd654304ef4653040ff02301610c62fd654342f9ed8a72f8f29322f7d70fe2f7217c02f3fda462f349eed2f1d37d02eff6b282ed5ee352ec86fcd2eaad29f2ea9c4de2e99af172e6913092e6441012e612e902e3fde392e2278742dd851c72db911722d9f92a02d9b5d922d96e7962d8447b82d3c86422d3836de2d0434492cb60edd2c575e252c3cc1332c2385d22c0724b12c05adb12c00dc7b2bacaf8a2b9d9c032b7ed27e2b7e2d3c2b62a3b82b5507272b538c662b3f102b2b25fdc12b25408f2b10927c2af890b62af292e22ad87f422ad412d02aad0c422a9ca23b2a8726532a5fe1a72a087c4c29c6665e
  | 6, 7 => 0x374d8fff3732628f372b90eb370e908436fb77fa36c87cc536bdccf436981df536809510364d22af363100bd36160fa33608b43935b5602535ac5914358c57e335615de435502848354094553537f89935259d0434edaf9d34db400534cf4cd834b28331349a9b453489776f347a28ff347764e43470c8d2347015563459aff034578658345536ba343d686b342a1d17340c7ccd33b6c05a33ad81e733abf8c333a51c4a339841173394088e338b31d0338585033380696e337ede0f335bfd9d332976b233054d3b32ffb61d32e5fbbc32de71b9328d09d4327c7d0432624a7831f15804319270f93191ecb13182c1843133177030ead96730e0603f30b6f8ce
  | 6, 8 => 0x411a626940f1f83f40ddaf1d408d101340803a2b405811df402189734015833940104b0040003edd3ffe0e3b3ffa4b3b3f559bb83f2316133ee3e92a3e2b4c813e0a75e93dfc52873deba0da3dd9844f3dc954373d759f8a3d73b7573d569d113d009e5e3cfff9103cc8e4c13cb983e73cac98fc3ca83e843ca1eda63c64e1a83c23597c3c03b1ee3bfb07063bf504133befd8773befbd413b903ebd3b801f053a3056653a28f4283a1af7bb3a0f69333a053c9839bf395939bf3683399ca66b399646fb39707f66393df5b339306768390efd9138a48c4838a1b82a389e255f386d9723385d71d1383c1753381cf2e237e9340437bbfe183794aa803773ca85
  | 6, 9 => 0x458f8164457466f9457123d1456c2c504548fc9f4547f2b14543079845257b09451074f24502f49d44f70ae944f427f944e8875e44be426a44b24bb144ae92f544985a31448ccbfa4489d6a6445be67b44460e5c442676e944265af9440ee24e44099ede43ec13cd43e90cdb43e7abde43e2c35c43c3c56c43b9fafd43b26b0043a3fdeb439799af43940cff438ca306437d8b7f435f4aaf433ec291432dd54843235f37430ce00342f5735442d64e0242d4fca742cbe09342c236e442b67b9342b140be42a4eb8042974bd84296c29c4294d34c428f1aa542871327426b12b7421f0a7a42091b8b42016d4c41e0e8b341cda71241b7c93d4149bbcb413a3cf6
  | 6, 10 => 0x4b3cd6284b3089c34b29f2c94b1a0b6d4afca5f14aeb452d4abf23fb4abdd9484aa42aac4a9118094a751f1f4a5ba75d4a2b3b3249fe4db549d94a2549d06f9e49b4329d499fc189499f19ae498f85ad4988a750495d2a02494068f6493264304913ae2a48f0e1b748e3e2ba48cc845748cb8ba948bebb54488497fe4869cbeb483ab654482fe28e482b45f94809862848087f24480783c147ecd01347dcd74c479f329a4735526046fdcfed46f58d6646eedbc446ba3b7f469a12ae468acc0c4680115f466bdf4546494fac46420dbe4639a6ae4637ada746311eac45fd373045fb4db545d317b145b8e52545b8d22945a9e8d845a50b4d459ba3ac458ff3f2
  | 6, 11 => 0x52394b2852373d2d522a8a28521d00865204fa0351eb990b51ceb842516c606351611096515b11a05123367651025fde50f6580250a5caf8509c6edd50889b34507c9830506b030a505cc5335049aeca50442788503b09ef5028722c5026d5c3502393bf4ffec2f14fef30ad4fa482f14f8a1fd64f685a2f4f6591ec4f08a7674ee877534edc6dbc4ed97e8d4ed6b9b24ebe8c6e4e7808fa4e60c0d64e34d9da4e2ffb6d4e23a7bc4e0c57614e0a97704dcda6e44db493984d99e4c54d7ccff34d74c1dd4d4b5b834d2ab7824d0dd1664ce89eff4ce4c50b4c9d5bc64c9490604c9177bc4c7d78f44c65983e4b9a7a3c4b92b2004b6c17214b67e8c44b60bd8d
  | 6, 12 => 0x57cec5c5579ca9095791265b577cf5a6577c8da357487f2957465f61574216ff573df851571e44ee5703494d56c8c1ec56b603a056a9d78a56960dfd56955d3e5690511c56572a5456506d5d56044b0855fcae2f55f8799c55d0fa89559928b055726eed5561144c5553781c5519d1775509b3a45507004654dece4654ccae1c54c0dd0954a84f8e54a275ab5492f4d25489a33d5486619254486e5a543226eb54311a025427b0da5421a0ce5414431954031c8153f307aa53d83d4953c352d253c3340953b5926153a506a3539b9d7b539aa298537ed69b535f5a8c533caf1a531d45d152eb35f452d884c652a6b2765289d0275282c4d352482654524699ac
  | 6, 13 => 0x5f3174415ea560e25ea496115e8116495e707b965e52d1185e1fa2885e18cdcb5df47a175dcbb9cc5da408b75d9b48db5d95c95f5d8c17b35d54e8625d5391525d330abd5d0e05ab5cd9a9d95cd1aec05cb0fdbf5ca835075c9703a35c4d967a5c4ce0575c2226565bc3759e5b76b8005b721f565b094c6b5ad4c1415acfe0485ac228715a95668b5a7bc13a5a681b715a569ccd5a36b5d35a33ed005a1d4a1959efeb3c59e07bb959cb6e3e599de54c595dcf5f592f979c5926c2235925387058b534da58add89e58a3843d588d557b588a56635888f59058832fe75878034e586b889358684bb2584c652d5842d63c582cf1e1581f1d515805f67257fae948
  | 6, 14 => 0x668025c56623ca1d661e231a65a1274265941c5d655dbc93653e3486653667d865356ba565200410651a294265181343650c26e7650bbeb064ff364964c593d564a95846648c8d73647dc223646ea94263ee41f763df35e1639738336391a14e63444b2162fe02b962fbf0f662e0403b62bc2c9962688d946223e038620abc3061f20e0061ee216d61c1332d61a94713619e0c4a6195108b6186961a614fc2ba614d5e5f613f5b926132336261305b966127e562610858a460c765b66091ceba608c374360874bb8606cabd260608f0c6047a30f603b5257602e360b602c8b2a6005bb5b5fea92455fc1d4295fae814d5f9562395f8585315f423ef65f3e9b10
  | 6, 15 => 0x6bcffa2c6b9292336b90307d6b8e3c296b7378616b4ae8f26b4a802d6b2cd6606b2c38376b055cb56b041d1e6adfe9d76aa024d86a991c3a6a9840066a7c8f2e6a69113f6a5e0a7e6a1185fa6a00ee9669eca8aa69ddd22e69dcfde069a9ac80699807cc69979b576996de4469901a93698d473369799ccb695f393b695ac76f69393e0e6921a5eb691012f56905677c6903742868c6807d68c5b77068bba3c768ad2aaf6888f6dc6879541d6877815a684c31e368051db367f9105867e83eaf67d2a577679a5fa0676061496754bf00674d25b6672a002a6711cf2a670bab9566d36c7366ce382566c80b7566b68a8e66b64f1a668b4587668876656685bbcb
  | 6, 16 => 0x70e23e6a70db7dda70a4ec557085eca770643e857063024f705a1e7e70562b0b704092847028496d70235e05702168bb70172929701691ec7007986c6fc13b4e6fb1d3d96fb103f26fa8e7b46f8dfe9f6f82a4e36f766de26f496b4e6f46ac7b6f23f42b6f228fcc6efd8ad46ef691846ed843656ebd57ef6ea7c8676e6994e96e66862c6e5c19a56e3b11d76e12fa816df7c8646df797666dec2ca96dd46a746dc6df976dadfdf66dad3cd36d69e5cf6d5f81be6d537d9a6d3563826d281fbe6d2731a66d264d456d1fd0896ce8631d6ccab9e86cbfad2a6cb6da576cb46a0c6ca6b3576c93bd2a6c7c239d6c7bd31d6c6881536c0aab466bfbf0636be3f028
  | 6, 17 => 0x78d5dad778c6240978a17cd778305a7d782e51cd781c2e8277e3282077d7040a7784776877668221774a79117722710d77080f757705a68276ade48576a3c8f5767947af7669104f76549d66763f65a0763971fe75c2940c7534df8b752bf97574f66e2e74ed443e74e8e1f874da50c174cc1eb474a3baee7486f64374803566747a3f0b747577fd746a92e3746a7344746a5acf746738527466764a7460e1ba745205ec7445d9ac73dde66573bfedf9733cf8d973186ed672e4caff72d9acbe72aac89a7298d9a3729535bd7276daf2725235547242d8b17236850572026a7771e73c0e71e1065b71b85b1971aaa56a714bf4b271261842711ba77470e894f5
  | 6, 18 => 0x7f27a6f47f0bab1a7ebebec37ebbd0217e881a727e735faa7e6c0e627e4c92827e4549697e4118b87e408e727dfc07137dbfabec7db40f0d7da8609f7d33988d7d0dd7437cee1c6f7cc1f5777ca0d9757c8fd8bb7c68dc7b7c63dea67c5a0ed57c41d1a27c3128037c1c521d7c123e747bf065337be775387bce1c077bc7a4607b938ce87b80e0d17b5ca93a7b55e1427b5586887b411bd77af0fa4d7ae674f47acb015e7ac973297aa3c0637a7cad1d7a55d19b7a46dc267a3eedff7a30087a7a1ea6227a0fd0de7a09b91f79f099be79d6ee7079d6c07279bff56a79ad3780797da5c0796432427961ee367912d87e790159e178fb681078fa216678f2e4c9
  | 6, 19 => 0x85cd759f85bae2cc8594a3118584ee99857113ac856ec4e78562be0d850286618495373c847646b7845691e48400f28f83fb870283ca7e8583bbbd3683a5db0c837eddbd836f2b47836dc3d6836a0b798369de458359964e83472a54832917548317bde883053ddc83016104827b89de8260face825c5958824155438230877c822b1897821ae10181f75a9a81d6f8c081bd20d981b541e481a9b2eb81a7a22d817645f3815e70218159323081357f02812b052180fede98809a5b558090867280885fea8087040e8083e01380823d4a804c01417ff359607ff13e087fbf1c007fbb11107fb377357f6599de7f652aa97f606b487f48cca27f447e6e7f346c79
  | 6, 20 => 0x8db3de1f8d9b17048d8503ae8d7ea37a8d74ee898d7250948d6293558d3112d08d1690178d07e8af8cff9f0a8cf2901b8cd8e3ec8ccdbc7c8ca41e328c98febe8c966ed88c7e9ded8c62c8108c38421b8c2cd7968bf7d2038ba1c52c8b940d9a8b86f96b8b7f2d768adbc1878adb12158acff6fb8a5697e38a1f0fe08a047f3289d3a35a89a5ce7a897288e3892653668924b56c88f189aa88c7625988aca28188993fae88935dc2888a989f887af40c88343d62882cc980882b52e3881fa4aa87e244fd87d23ab687bd2f0087b9bfce87a267fb879c7459878422ea876d61f28764abfe87551a4f8743b743873dc3a1870f40dd86d3ca0786d09e7585f195e1
  | 6, 21 => 0x944a693c94483744942d68f7942578b393fa0fbe93f36aa093f1466993e32f7a93b3ce419384ea1d93609e0293555a6e92e927fd92e1d45e92d48aa392bc348b92bc0a0792b58a0492b29dd492b18d5a929b8114928b07269281e854925d83d3925d149e9234cfd691f7440b91ef972891d8495591ca25c8919457ef916f109191609d829158140991565bbb9132a11391111d1b90f7ab0390f3dba290b686f190b5a53b907db2ff906ead7590665652906471f0904bd94290316cb0902d1099900ffcbd900e76628f854ce58f4b17338f09deba8ef3375c8e9c39338e97b6848e7758598e756e3a8e72363f8e58c91a8e4c076e8e355f3f8e11170d8dff0775
  | 6, 22 => 0x9cc79d289c8e94219c68f2b09c6428d69c3073a59bfa27a19bcb15519b4ae5739b19c6969a69739a9a468d509a272de599f2669599e3de1e99885fb9996eb13b995ce72299574d21994f8fd0992e0c169918bd15990d267498cbbc439898eea49894ba3b9892e2fd988113159868fda1986797969861bed39854b03f9852f4fe9825e3e89816f00697e650a697e54dd197dcf60797d0469897cde5b797b4a2c6979af3a1974c9ec297443339971257e396c8c3be96639a3e96369fde95eda81095d2248b95c0773b95ad9a33958bb35b957dc1d395717bae9508321d94cce0a094c9e0f594afa25994a525ac94a121dd949ea121948c19af94829444946e2fe8
  | 6, 23 => 0xa2a37a2aa284b218a281c3b0a277298aa25f9f20a249d209a2436531a23eb0b4a22b998da2156ebea20b3f14a1f8cb44a1f82d45a1e6ac37a1dd9bf3a1c674a6a1b751d2a1b569bda1b2a572a1b122faa1af63c7a19872e6a18a0fb5a1840059a18204a2a16aa7f5a129565ea126137ba10508caa0e28ec3a05639b7a02f7e99a01cb7e5a002c2ff9ff788ff9fd5389a9fbd8aa89f9677639f8a4dfb9f7687e29f558bab9f50eb269f3b96c59ed5c8239ec2218f9ea82ca99e81b9829e6aeb0a9e4941f59e2f579f9e0c3a529dcecd2d9dc571129db7f1b39db77a2e9da655e09d94053f9d927dfa9d8f59869d6060569cdae0bf9cd905209cce32699ccd8526
  | 6, 24 => 0xa935c2a9a9307f59a900d718a8f9c62da8d45c80a8c9a928a8c1066ea8a99344a8a2588da85c7758a835730ba7df694aa7c5e9e1a7a4673aa7624535a7305970a72a6868a6f1f9b3a6e0c42ea6ccd3f1a6c87843a6c5136aa6c0ad41a6b74a89a6a865e3a6821376a65d3eb0a612a4b4a60c24b1a5e25b97a53cb197a5176a28a50aa9c1a4ffc1daa4e7811da4e5e5c5a4d17b18a4c90798a4c75f54a4969beca48e133ea4893bc0a4437d87a4353d8fa430b761a4263c0ea3fed766a3f9b541a3c0589fa3b0136ba381103ca37e9296a36e1e3da3662063a3630f8ba3491945a343aaf1a3387437a323d1d6a2f410e9a2f356d8a2dc9af8a2da1c03a2a89f32
  | 6, 25 => 0xb0edb9d2b0b46aecb0ae9157b07cc75eb061a673b0495190b047a031b0346cfdb03303a9b02bdf96b01d5c0bb01bbbb1b010c9e3afff3aceaff0b3ffafce7e45afb5e774af8a1d58af692d46af3dff24af0fa927aeea3562aea1600cae98a7faae5892aeae2a9f83ae2a4801ae227ce1ae1a988cae0b3453adee3baeadd0e2b9adcbeecbadbad0efad9e34a2ad8e852dad86a78aad53df27ad4ae950ad44cd45ad11b27aacf55686acd447e7accb4d93acb381cfacade7ceac4f3716ac179c01ac092051abf6fde9abe385f9abc3a638abb50ed8abaa187eab86ccdaab58fe01ab5134f3ab4adef3aaf972f6aaab48c3a9fceee3a9cf9bb0a9a24419a9550c6b
  | 6, 26 => 0xb7686052b750cc4db718087ab70e598cb70da361b6ec4614b6c786adb6bcd302b6ac893fb6a8623cb69fb3f2b695c502b68f0ee4b67a6c83b674f44cb6655e70b6624043b649f185b641033ab626c2e9b61bbbcbb5d94b11b5bdd1e9b59101f1b5810d73b53454dab52dd880b4e69fc1b4dc2474b4ba7cc3b4ab3525b479dde1b4565933b42b7e98b4233395b41c591bb418b767b411ad49b403383ab3e7d6ceb36f8b01b36cf23db34e23acb3409a61b3059859b3015292b2f2f20fb2ed1210b2e88c22b2bd1e92b2b5749db27ac599b263ccc7b25492b5b21e5a6db1f3ef10b1d34426b1b4e60cb17f934fb13ce325b128d2adb1131ba4b1107dcab107ec5e
  | 6, 27 => 0xbede9d84be8728dbbe500da3be4dd9e5be491ee8be2129a2be0b409fbe04800fbde33854bde2e5cdbde07031bdd65f54bdb93cd6bdb31a36bd599848bd58d725bd431433bd19efbcbcebedfcbcad69a7bca9122bbca26d43bc95e543bc60b320bc306841bc20f7bdbc17a11bbbfa99f8bbd776b0bbc346f0bbb03a6fbb7e415fbb6bd15dbb61075abb17fc66baff0650bad50313ba48d2beba3f9f51ba37da16ba35f4d0ba0b8e5fb9fb368eb9d8ae23b9bca21db9aeb543b9ab478db9a46ffab97c19d7b95528a5b9341b68b8bf4dffb8a02191b8940c8ab841e99fb82815c5b81417c9b80761e7b7f8ad14b7d4bed7b7c9650db7c1b355b79a6cebb785fd33
  | 6, 28 => 0xc5e00587c5c6d979c5ba9f02c5ba6774c5af86c8c58b717ac58596cbc57e2f84c578a196c53ba9b8c51d9f0ac50133acc5005d91c4ff5e1bc4cf76b7c4bdc8fdc4b1e4c3c48a34eec425d95dc40b0599c3bdca3dc3baea2dc3746678c36b6523c344b8bcc331b6dec30e4354c2e0a862c2d9e4c6c2d82581c2be4c71c2b1ca53c2a4578bc29a51a8c29795dfc2923671c27d1ff7c24dd167c2456a57c225b6f4c200ebf0c1f781b0c1ea0bffc1ca31ebc1ba709ac1a34ff5c18bff01c17980f9c1609bf4c1489750c0e48d2fc0c2442ac0942f47c018dcb9bffce247bfcd030dbfbec3a2bfbb256fbfaf7eb4bf8e12f1bf762516bf6964e8bf4917c6bf2f22e0
  | 6, 29 => 0xccc6d1ccccbb6ac7ccb48c12cc9e836fcc5aac27cc46cd98cc2f5768cc15e8accc003137cbef4cebcbecc0f6cbdb53e5cbb11ca7cb79af71cb6232a4cb4d2461cb37556fcb10e57acaf10798cad61f45caa766facaa07736ca136dafc9f928a4c9b36a0cc9a89e02c9a57ac7c9a47334c99947a4c97a82c9c9294ec4c920fb21c9113a5fc9008e79c8d7a820c8bc2448c87e88bdc8747b1ac85c2637c84df7d9c83ef911c82a8908c7f8b3dec7d0788ec7cbd850c7b5f8c0c7ae3754c7ac3e4dc7a5af52c788d32fc7678797c756fb03c72d62cfc71a2258c6f4cbfec6e5ff54c6cae7a4c6a511bfc692f31bc64b54e4c62a5ef8c604b4f5c5f3bf54c5e4cb44
  | 6, 30 => 0xd3fc0a2ad3fbbc43d3dc7724d3b21256d3667cc4d310a41ad2fa22ffd2f84e60d2cdbae4d2c73222d2b01556d2827921d25c3106d2589f5fd24aaebdd21a5b9ed210ff83d210eaf4d1fbad68d1e779bcd1c1dfe6d19ee022d177c44fd1690a2dd1330e04d1191397d0e4bf6bd0db2249d0cb15f5d0b9d72ed0917aeed085de35d03cddabd025f364d0209b90cff7cfbdcfec73a6cf8a692fcf268209cf0e756bcef77fe4cedc0be0ce87f72fce4f0824ce2d033ece260240ce25e1dece19a895cdf3c989cddb0704cdd6e1c5cdcd228ecda4accfcd9d87ffcd9b80fdcd9b1e41cd7bc5d5cd735c46cd58b4e5cd51d13bcd3f1bdfcd0c7999cd07ea81cccca186
  | 6, 31 => 0xd9cf4590d9b83d9bd9b00bcdd9aef127d98408abd96b7b26d9515938d9317436d915f03ed91139afd8f38acbd8d4ca31d8b98fc5d8b6a7a5d8b288f7d88fec87d877d9f3d85ef5bed857ce59d81e6830d803ef8ad7f91da1d7f1cc35d7ee8a8ad7e93eb9d7ddb634d7cc49b8d7b95473d7ae49cdd7ad942dd75d2b5ad740a434d73f7ff3d6e87297d6db8641d6cd5221d6bfe655d6b36c94d6b2d422d6a6c6e4d66a973ed644d1f9d614e71ed5faf238d5e99621d5c70cecd5b63666d5a9b448d5a5aaa8d59691a4d56d22fbd5323613d520cc98d4c21be0d4ad251fd494b939d4881d89d478b81bd44fc958d4360881d420c70bd40df3f0d404ae6dd40497d5
  | 6, 32 => 0xe2065f60e1fddb31e1f2e32ae1f0ff94e1eea7dae1ee9eb3e1e93f41e1d8b09ee1c55e5de1bded32e134fb8be1335efde10b881ae0f1b8eee09c715ee089a037e0632a72e054aec2e02f146adff5a6efdff51e1cdf94332edf8aed44df89049bdf2f86c6df2a53e3def81b2cdea8d90cde6855d2de67d8a8de4e3a7fde41ddf0de0c3c24de00eed6dddf9d47ddca0a6adda09adcdd5389e8dd4fc351dd3073b1dcf6714cdcf521b5dcf11299dcdf7a17dca2c892dc09a643dbced990db79a63ddb795f39db55f75fdb1bc209db02d8fadafc49ffdaf91602dae6c016dac86283dab059badaaa3ff7da83fd7cda7928b3da2b6631da254cc4da1fe125da06df54
  | 6, 33 => 0xe7389a09e72101e6e708ad03e702f0b4e6f27c41e6ece11fe6d02556e6c5136be6a9fc4be68852d7e6804f56e676dd55e671749ee66f4d47e650bdace636c59ae5e8cc5be5d2ac75e584970de570f64be5700c35e567b1e3e5679a30e561650ae5537acfe550bda7e5362e5de5295c25e51f3580e513e5bfe5124593e508e978e4f948cde4868d5de470819ce46fae44e43b5a18e430bd3fe408cbe7e3deb627e3d20c87e3c1d732e38af691e37f4cd6e351032fe34e8640e33d85c7e335c3d3e31dd7b9e316675fe311aa77e2e95e6fe2d7d676e2c4efd0e2b23c11e2ac9aede27ce94ae2770febe2651018e25b306be256c2c4e2484714e222acbce20b2cb1
  | 6, 34 => 0xee96fe63ee94612fee343dd0ee22ba00ee1b43fdedfac2efedb92b30ed7903f1ed50e68eed448ad2ed1d6c8aed1c2ad2ed14e0faed14113aed04c123ecfe3b71ecfd2616ecf1f586ecec6050ece788ffeca16706ec9b2373ec148d02ec0d4252ebffa574ebf14dd6ebdda1e5ebae919aeb97f878eb82f204eb64c08beb3fd966eb0c2bfdeaf3f0adeab50c52eab3c607eaafec59eaadceb4ea9a2511ea939c50ea79f822ea159c91e9fdb248e9f2de2be9b3a7dce953c3a4e909e6e0e8fc4555e8f61dd8e8f2dc2de8c70189e8865fd0e8804a03e862e599e84ec6abe822043fe810d8e9e7fb4921e7b880aee7ad1545e78ee382e75126cae74c36a7e7471321
  | 6, 35 => 0xf51912dbf5175ac9f4eff3a7f4bc1a41f4aabfaaf44a6762f443a6d2f441d76af3fc9f94f3f86399f3ee5227f3d7256bf3cdea7ef3ab496ff3a30cc9f3823af6f35b1467f34c98b7f34c419cf34b7220f326fe5ff300e757f2ed90e4f2ec4f5bf2d73ca8f2c99a06f2bf7865f2b2e1e0f2a4052ff2500e80f24fe464f22bfdbbf21735f1f1ff73b9f1a4d52cf1a46596f1a0c301f18ea2a4f181f457f167ff71f15e3fc4f1522293f1462474f1024a4cf0f73589f0f2a8acf0e3d991f0d903c6f0bb3d21f09bc323f09884d1f07636edf059a541f04d10f8f00edc4ff0028f8fefd1a167efb699f9ef8adb71eefe61a3eedf6ba2eedaafb9ee9bc24cee9adc24
  | 6, 36 => 0xf9c8091af9c67263f9c5e7f4f9925109f98263eef97a9bb6f967373cf94077d2f93a7825f92f2fbdf9294722f908b37af8eca86df8ea1f78f8de110df8d89f87f8ca5d59f8b18d5af8ae28d7f8aa157cf8a5ea08f875437af84b64c4f84a3846f83b5188f82a493bf824cffdf800d94ff7f92999f7f8eda3f7f45882f7f132c2f7eb446ef7d8f2dff7bb7936f7b5cfe7f797df51f795479cf780e867f7631d01f74dd677f74cdf80f72155cef700b5dcf6f68726f6cfb2e5f6c2b189f68c5e80f686fcc4f66fe633f66afed4f64c7153f634be31f62dadc8f602f2b3f5d06147f5bed4fff5ab74e9f5929109f55e7540f55cfa0df548ac5cf53f756df53953df
  | 6, 37 => 0xfffcab18fff7638affe79f62ffe4a18affc0ee5cffa1059aff82c712ff4a70b6ff4636b6ff372517ff34dafdff343c92ff18b6cdfeb9becafe968953fe6b3c8cfe62c6aafe4a8b5afe2dab6bfe046961fdf10938fdebdaa2fde4d615fdd092cffdbfdbd3fda5b8a9fd64f5d9fd54e1cbfd46e288fd465e40fd3c3506fd373313fd33c874fd2c2bb4fcf9e8fdfcf95f06fcd8cfbffcca172efc8b3068fc5dea43fc391fecfc2f1863fc1b694afbf9cff3fbdcfa7dfbb203d7fba38222fb99469dfb7e49c5fb622b55fb534a36fb439ac1fb3fd64cfb19ee34fae5e85cfabcf2b0fa9f241afa598b61fa0096f8f9ea6636f9ea6467f9d6ea03f9cc8b31
  | 7, 0 => 0x22ec1f37228918452100ebab202c3c241eb71bda1e68f14e1e4218c01e1e6ccb1cbf76191c3278921be1f9781bde04401bb39d141b8e04da1ad67adb1acbddc71a81b71a1a404ce91a0469c9195f74301957d9d61886e889172a91d01717584a16efb45616da2179163e719b152d734814c1a58d145db8a31450d9ba124c7d47121598db1201c27a11e7cd94119f7c54104f97020f58b4be0ef334200ea8706b0dc70b680d9783eb0bf45c850a2114ba091b8bef0900182608f8b390086f3c1907b25e6a05cb81d605cb228a0569d20e05304ddc044e667703b5e5e903a809000275ba3c0205d3ff01fcf09001eba0760165ceae0112603d00a1405b0091c189
  | 7, 1 => 0x40bda86c4096061c401f7a963ddc935b3dc29e753d6b66b03d0c9a153cfa3ba43be43ee63b801f053b1a2ded3b0e8a8f3ab958783aa0a12e3a33bd14399ca66b399b0e05393df5b338d1056b383c175337d9ef1637c9d5d936487f013627e8cb358d480d34e41ba733f9da02327c7d0431f1580431a0703c3191ecb13139f6ef3120cccf312002092fa6a07b2f563d172f1459e42ec86fcd2e496aee2e2278742dc3c7bc2d299f7e2ce64b1b2c694f432c10fe662a3149d12a2668082a0c732229989ac22962e93a289b38b22839a41028384c9b27f405f926460bbe25a9ce352581a054253422e6251a2e0024fe151c241d2fd823b7f5d72306141d22f5885f
  | 7, 2 => 0x5e11b6335de2eadb5dcf7d955d490d725d14cb615c2c0a3658bee1c658b947c558b4109958446e8f575860645755de3e5732413c57020a4e5636ac8655fcae2f55835f9454a275ab543bc2c8523d81b05105c3a050e66cfc50889b344fee7b674fc4bec34ed059404ecd458b4e47719d4e2ffb6d4e0f42f04dff09a44d74c1dd4d4c88cf4c1c455a4afc36454a9ddf6a4a19f4e5499f19ae49445596494068f648ce277c48cb8ba947bcca59479898e74779459b473ecbde472a00a44700022046915195460e446945f44f8345325ae344d0662e44b1ccd144460e5c44265af9441a2456433ec29143008fa7429514f941b06599418d4402412fc6e5410e0e70
  | 7, 3 => 0x817645f381357f02812c2c8f802e4f707f6599de7f4135bb7ed29f3b7dffc10e7d41b43c7d1812c87bbaadb37b411bd77b13a5737acc46037a96a99b7a8814957a1ea62279bff56a798c9eea794d83857853c2607839cd7a76fc678f76b2c6f176ade485761bee367610a8cf75a6680a758981c7744bcd4e7445d9ac7435e8ff71b915307192843a704f405f6fba6cfa6f52180c6e66862c6da1da9f6d7c93306c6881536b3863c96b07f9c36ab349886a1a9a796a0f53d06952295a69393e0e6903742868c5b77068bba3c768884d476762bf3a674d25b666c80b75653667d8648c8d73643375bc640080c561ad965a60d834c35f542ded5f3e9b105e540abd
  | 7, 4 => 0x9dd878eb9dbc80f79db09a989d51c5ee9c94cf369b942d679b78659c9ad404d699574d2198be557698031e8297c4fcd69775679497204d5596dcb885969046ad967ced4496134ad595ea24b1957dc1d394c1b63c93d0639a93b66eb4938a29819360afdc933610cb92bc0a079282389a9204ffa791ef972891af0a429132a11390eadd1d90522e0e8fd6f0de8f7c96298f6a6b898ef3375c8e9142a78e58c91a8dae27558cff9f0a8cfd18e58cd8e3ec8c7e9ded8b622bdb8b14505d8aceb9468ab6b04b8947884588bbe23387c081bc868dd36a862dcc4c861f6ee98610d792858bf50a848fb5f983cdf05783b3fb71831faa8c827b89de8233f95e81a51471
  | 7, 5 => 0xbe2129a2bd5303dcbcc31c1bbc569538bba8f595bb5360b3bb4e45bab9d991f0b99876f9b7cc6ce5b750cc4db6ac893fb60b817eb5810d73b4d3ee5bb4a21b1eb479dde1b3ce3ca8b2eed09fb2df212ab2ca1feab1ba6d0fb1793095b166c5ebb0b46aecaeb2b205aaf972f6aaa6de28aa55eb51a99603b6a975d895a8c1066ea7f95c36a78aa80fa7305970a70f0fe9a6e0c42ea6821376a664eb58a5b49906a4d17b18a4c4297fa4b57573a3a04b14a3868a3da3491945a323d1d6a3098e65a2f356d8a2e90667a1944aaca16452a8a116bab7a0ffbe86a0c6a72aa0acb2449ff788ff9fbd8aa89f9677639f6683e59eb03ec29e1bd5bf9e0ad3b09dfc9f41
  | 7, 6 => 0xde4e3a7fdda09adcdc431513daa42842da547b24da226944d8c16ed4d79d5069d74161eed704a15ad5fe33e3d5a5aaa8d59c4180d543b5f3d410a580d3b21256d389dde9d3798aa9d2bea29ed21d3d83d210ff83d1df93b0d177937fd1191397d0da2292cf0e756bceda4d2dce30270ccd9b1e41cc9e836fcc4b2813cc47a547cc3269eecafecd51caed0908c99fd69fc93de1eac8ec71bfc8d0be88c890f98ec7ff5cb2c7ac3e4dc7a5af52c7902569c771c7d6c72d62cfc70fd321c6b1a4a1c692d749c68f959ec68eba89c628a439c5f6e68fc5ba9f02c57e2f84c50133acc497efddc44ff00ec435fb28c2be4c71c2a4578bc0e48d2fc0ca2c5ebfa8fee2
  | 7, 7 => 0xfb7b4988faf24518fad67edcfa1ea177f8d43880f74d31f7f5fffff6f499f33df467baa1f3d1f12df354f555f2500e80f204cb47f1fa7d4df1c25fd6f1120e1af0f81934f0bdfbf4f0bb3d21f09ecd18f054d800f043348fefc8dff8ef75757feea47380ee94612fee3f4a8eee343dd0ee1b43fded4766b6ed448ad2ed04c123ecca6adeeca0c8ddebd8eed4eb0c2bfdeaf3f0adeaadceb4ea8783a3ea79f822ea6d8ebdea56ee67ea18036de8865fd0e81063c6e6a9fc4be6804f56e66f4d47e5537acfe5249f21e335c3d3e2cd9f8ae23bf65ce2065f60e1e6525fe18bd8efe185d94fe14111c7e0a604e7e054aec2e02f146adff5a6efdf323e79dea8d90c
  | 7, 8 => 0xfffcab18fe0448a3fdf10938fcca172efbf13dc3fb7e49c5
  | 8, 0 => 0x938a298166c80b7536487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x180a202000000000500000841020031002202002100e20200344062020000008101000280e20200000021000031484202000000e100000000000600048c42020031040202002440e2020034041202000008410000000c01030000048101000180e20200000c41000000000002000000000400000000030000080101000000a101841400e3020000002101000008410100000000010000000000d121006302
  | 1 => 0x210022020040484200003200220200000c410300324c820200000c810000048c8202001400a202002440620200320062020031084202000008110000420c120200304c020200420c520200240c4202000000a1000024041202003100a20200200062020000002103000000e10300008062020000006100003400a20200104402020000006103000080a2020020480202003408520200000061010031006202
  | 2 => 0xe10200000c8102000000210200000c4102003200a2020000006102002100a202002400220200314c42020041081202001000a202003408120200320c420200210c42020000041106003140620200344802020021006202000000c10300214842020020002202002000e20200410c1202000080e202000488420200314022020031080202000400a202001400e202000004c103003200e202003140a202
  | 3 => 0x2140e2020021080202000008510300240062020014002202002040220200214c42020010406202001440a202002000a202003040220200404c420200324022020021406202002400e2020032080202000004010200000c1102001040220200000c51020000085102000008110200000c910300000c0102000000a103000004110200000801020000081103002040a202000000a102002040e20200000c9102
  | 4 => 0x440a20200204c42020021402202003040a202003040e202003240a202003240e20200304c4202003440a20200324c42020020406202001040a202001040e202003400220200104c420200304062020032406202003000a20200244c4202000400e2020004006202002140a202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x80701030203050201060303040306030406060300050403020100
  | 5, 0 => 0x180d0206170807161514131211021007020f0e0602020d0c08030b010a010904
  | 5, 1 => 0x202142201020802091c041e0d0403202120081f1e021d1c091b0d081a0f1906
  | 5, 2 => 0x6032d0b0e14022c2b141d142a070e0d290728062721070d2609252423090815
  | 5, 3 => 0x2140106302f2e1e0214140608080d0928060914030410210d0403231f02030c
  | 5, 4 => 0x708080e0d0a032201073629080421353404092133093233321e290331060802
  | 5, 5 => 0x3d04152b1a2f252826172f233c0a3b093a392b253837020606023506182d1f03
  | 5, 6 => 0x63a0702351e02062f044118191b020202062807073d19070606403f1e15063e
  | 5, 7 => 0x62114250904090621143b2f441f4302063e4202031d06143f0804080619042d
  | 5, 8 => 0x41e062121181c4514021a19020a04210a020619090908301e02091e0e17331a
  | 5, 9 => 0x19210e4713021c153c030702022a460f140806072a150d090e062d031a011406
  | 5, 10 => 0x22d211806060202442d040204213a4a2a490a1e3a1107431c1f2d0206082f48
  | 5, 11 => 0x25062b1709022448094c041e0729091a4b0103370216040935012f171e022f04
  | 5, 12 => 0xd4706024e0604213a260618180b34073f2a040a0e3e2402484d07022b140608
  | 5, 13 => 0x71e080602211328370d2d090343032a0706142f1e020f42072a030913141e09
  | 5, 14 => 0x64e042314091a021c2a09191a020e330814020904310e022a02020f211e0f21
  | 5, 15 => 0x10633041e08092104091e212e07180214140704020306214f3b020206043621
  | 5, 16 => 0x909210209021e013f071e273c3802141a02063009020b010608071901011407
  | 5, 17 => 0x2d034307300608043a2109083002022d4c2011080719281a043c21210448091c
  | 5, 18 => 0x2064d02242117485014142a0434212b091046033e0628060d0907092102071c
  | 5, 19 => 0x5102140608432102473219082f022a2a193807430422091f0c27060604020c4d
  | 5, 20 => 0x1a072e023e01150902041e162701062f21232114480602230214020602140217
  | 5, 21 => 0x928093a044c210b2f250253041f06520409023d061e2428233f310209140602
  | 5, 22 => 0x1e3c2f092a291c074c0828210430330755022e071e215414062b020325060f43
  | 5, 23 => 0x2d1a0609022a0d19170b021414060641071c0919041b041a5756072b3f064f25
  | 5, 24 => 0x210807142a2a480b2e0b3d02580243010807090802070a26142b020102191a39
  | 5, 25 => 0x301140202072a382d080c04033e072102020226193a060e32071919153a542d
  | 5, 26 => 0x2002073a0317021e142b401e255908032e010914575604023704210847280202
  | 5, 27 => 0x1414020f411407021e3a520209111e042d21040908210b180f1e182508140e1e
  | 5, 28 => 0x306042b2f032f25020e09
  | 6, 0 => 0xa1d1e011d015a271d5a582a02015b0902010608070204020403095a212a020a
  | 6, 1 => 0x2636214621f08610a605c02095f1e2f022a021406092720085e025d0e230a5c
  | 6, 2 => 0x25d08081e021e2b02070a0809650f64025c2e02022d14080908104f08010208
  | 6, 3 => 0x81e045a0a0a022102285a01215c010266080204040901295c21020209021414
  | 6, 4 => 0x168022801020204650621010867020906025a2528141e02022f14085d081402
  | 6, 5 => 0x1222a682c0e1d69080701281d5e5d04020202212f040a0209152101620a5a2a
  | 6, 6 => 0x5a0265026b01022f2b096a02141f1e090c192a07020862080b5f1c385e025702
  | 6, 7 => 0x67082d010228025d0901020608081e020262605c180202026502010607104c09
  | 6, 8 => 0x280a5c212121091d0202140a5d0a1e08023f08026248285f5f010a1c08083b0a
  | 6, 9 => 0x25d2a5e010215020803625e011c02026b06025e080902041e0804046c025f21
  | 6, 10 => 0x6f01240215254802021e5c6e0222016506140a08020b020601026d0a02021c02
  | 6, 11 => 0x80401145f1e026b26091e025c085e0128072a5c0101020208095c092b022f02
  | 6, 12 => 0x2081502244808020808080208180802020808020a32093b0802020102025a33
  | 6, 13 => 0x2086a080108022d230201020148625c2f5f6f14026202020a01620609071409
  | 6, 14 => 0x555c022e0402062f1e145c225c2108075e2b626602025a1d02020a022a02096c
  | 6, 15 => 0x8012b0601150a5c1e0102091e027101022533010f285a097015082801072001
  | 6, 16 => 0x85a0a5a0a0a2d080102725e021e01625c1e5f0a01095f6e4f3a5c281e601406
  | 6, 17 => 0x18146c0262575f5c345a080229021702013a08015c0208070902022f2b020859
  | 6, 18 => 0x5c06685d5f1d08020b69145c011d09085c6625025e1e0262095c14061d625d02
  | 6, 19 => 0x210c2508020633145c6b625c62021d025f025f19015e01012b022e65020f170a
  | 6, 20 => 0x622b0409010a1e08210210671414015d140802020b04042b021f147302216202
  | 6, 21 => 0xa065d286b14025d0601080208095a085a3a626f0a645f451e01405a02020902
  | 6, 22 => 0x660817096b08020a02025a0657022b5d010202256a026a185c1e09212d1e1a02
  | 6, 23 => 0xe1d09085d5c0f0109080208080175010a5d02025a0b745c025c022b02020102
  | 6, 24 => 0x95f08025d2f02020b15146201082208085f21251e080801170a010a045e1e08
  | 6, 25 => 0x12f0a2f025a02091515015a1e01082a0a625c08695f010208265a076f625c5c
  | 6, 26 => 0x8760208064a090201085d5c1404020a0a3f21026b2a3302026a080a02020a0b
  | 6, 27 => 0x421080902010b096214025d5f010902024c2b145e211825080602223b020806
  | 6, 28 => 0x5e5e5d042f0106021e1520010204042b140202135c210201250862021402145a
  | 6, 29 => 0x20e071e2f140a0a15260a5c6f29011421024317082f5d020f012b0a2f6e0601
  | 6, 30 => 0x1141404021d015c1702210107022a02010802080108045c02020a0a141e295a
  | 6, 31 => 0x1322b665e025f0b2b02252f25090202090d07012a021e021e011d092a1d6c02
  | 6, 32 => 0xa0b070a09080914025e1a140102020234012b023d010214042502775d061406
  | 6, 33 => 0x17a1429601379680a146a1d141e1e01011a081d2f0204011502781e28212068
  | 6, 34 => 0x22801081e650a0a0f1d06100862676c2a141f08145c0c02080b02625f06085e
  | 6, 35 => 0x1702020a081406020208020860025a0a0802095c02330809095c010e097b0943
  | 6, 36 => 0x20215140b082a325d252f0402025d60620204217c065f14211e01025f03022a
  | 6, 37 => 0x95c08652b7e027d620a0f250908021e091401012f0c6e0609152f2d171a1401
  | 6, 38 => 0x2f14080a802102085e7f0b021401220229080809025c2b2f091a012515070a62
  | 6, 39 => 0x14140a6802085f810202040214212462100a1409080b5f0268671402026e0462
  | 6, 40 => 0x10284070a028308020209623b08826c6b0e0f02621e5d0202025f020f0a1e5f
  | 6, 41 => 0x4f6c65045c020208185c022102020628015a5c020162060a02140806022a0106
  | 6, 42 => 0x66026267035f5c095a0262020917620b5f04021e0202232a080220285a080969
  | 6, 43 => 0x265026f010201085a060f012b851e2f0814040802625c1525020a6842020828
  | 6, 44 => 0x26b62095c01090402026e24070260020602026f5c14011e5d0808011d060208
  | 6, 45 => 0x1c28020802190a1c025d0201082f0108655d024f02040108090221020a1e325a
  | 6, 46 => 0x5e42021f0208020c1d0803140202096209085f02865a4c025a0828140a141467
  | 6, 47 => 0x23302015e0601080103011a5f09020a21015a02061d0802020265021e130606
  | 6, 48 => 0xd4308025d01081d0806035d096c0b010402660802151e0a080101025c420b04
  | 6, 49 => 0x1d4f015a2d1d011a0214095c0808170808026208011c02062f5f0206146e870b
  | 6, 50 => 0x48671e665c010202020808011e2448025a0102155d02280802025a605e5f0228
  | 6, 51 => 0x95f02041d0301081a5d5d021d0a21020202145e025a02010224090a01025e64
  | 6, 52 => 0x2d0106014604020b5d020688280a0206080602020a5c3a0209093a145e180d29
  | 6, 53 => 0x201236a0a021c0a01288a08092f0a04282d891415210101021d0a6608020208
  | 6, 54 => 0x2e080a140a6743140709021808081e1460024c1408080924080a6c0a48010108
  | 6, 55 => 0x208063a025f028b0108020b5a5e5e02020a1d016f5c0108080109093b020801
  | 6, 56 => 0x1015a235d6f17176506382b01025d0a6a0801025e02021d34020702010a5d17
  | 6, 57 => 0x102016202040a08216e030a5a211e145c0202182b084d1401250201010b0a01
  | 6, 58 => 0x1e090602671e020202241e2a48080b0802025e040a025c2e210b5d4d02045c0d
  | 6, 59 => 0x5a04080a0117211401130201670d3467026509652a028d02141e280802025d8c
  | 6, 60 => 0x170e0b016e5e02080802175f015c1d09040808081302020128080406021d0e21
  | 6, 61 => 0x211e15010a1e14080b3d01015c0214010a6c0101433a2a08025f1f1508081e02
  | 6, 62 => 0x42e325c5d2108190208622f1a025f150b025c02092b5a1e044d5c251f02098e
  | 6, 63 => 0xa6e4f0902010608602f092a5d021502015c62016c5f5c2a0902090208141e5d
  | 6, 64 => 0xe282b2901250902061a025d2614210a02620106062a062a5e029002178f0221
  | 6, 65 => 0x8025a01080902145c02012f33060207080a6f02620b1462025f0401140a0808
  | 6, 66 => 0x21e082a1f2f5f07150123010908020a0257083b261e143a08092a57085c021e
  | 6, 67 => 0x17622f0108026217156b5a1e5f011466080a08096f01920a5d01625c01290291
  | 6, 68 => 0x15d061e07016501020208094c041d065f2a0202020b0202060202090401081c
  | 6, 69 => 0x108656a5c06025902011e14140208026493020b0b3a0214650a14026c013a09
  | 6, 70 => 0x1062a02021d02015a4c08092f6b14076808151e02015c66026a1e69025d3402
  | 6, 71 => 0x6228080108089402065c020802622802085f090a022802025d0962025b0a0a0a
  | 6, 72 => 0x10040a6f6802191d1421015f021d14621402140a025f01026e0a06022a020f04
  | 6, 73 => 0x2a0d2f016a0815250a2f956002025a445d2a08242e1d4801015e65016a340202
  | 6, 74 => 0x262096514020b5d0202011e0206015d09020202025a02010206090608141f2b
  | 6, 75 => 0x82a140b04010108280821140a04020a092f212f011502060915175a025a01
  | 7, 0 => 0x5d0208010209020a0202656a62080a02080202140a5e0201016f5a1d080a6601
  | 7, 1 => 0x80a0a026208016b5c02080a60016e0a0201085d02620809085a0a0208085e01
  | 7, 2 => 0x66010808020102625f0a080a02620a086b01015c02080a0a0802080108010202
  | 7, 3 => 0xa010a0a011e020908080201086a62626b5f025c02020a020a0a025a020a0a02
  | 7, 4 => 0x801020a0862015f02020a6e020a1402020202085e0201015a080a1d0a1e0102
  | 7, 5 => 0x1d6602140201015d020102080102080202085e010809010201010801021d1e02
  | 7, 6 => 0x6b5e0a01600a6601010902626b5c010102015c086a010a0a025d020809085a0a
  | 7, 7 => 0x80209020102020a6c0a02085f600a08625f08080a680101020a02015c0a025d
  | 7, 8 => 0x1402026f14021d020a0201025a010a60016f6c015f026e0a5c0a0a6814020a02
  | 7, 9 => 0x10a0a020201010a5d6c6c0862086b5f010a0a5c6f0a680a0265080802080102
  | 7, 10 => 0x1010809625f01085d6f5d08080a011e5c02010a020a020802020802655a011d
  | 7, 11 => 0x8010108141d60025a0208085c025d02080902020102010a5f650208015a0201
  | 7, 12 => 0xa0209026c1e02080a020202080a5f010a09026a0201080a080a680a01010a65
  | 7, 13 => 0x80102026e0a5d0901020a02086f1e01680a08020a0a5d0801086e0a020a015e
  | 7, 14 => 0x1e08020101010202026e5a0260025a015d660a5c02080a14021e020a02026502
  | 7, 15 => 0x20a016a5e086c01025f0a0a0a5a020a68020166085c14026a080a0102020108
  | 7, 16 => 0x85f01080202
  | 8, 0 => 0xa0a0a0a0a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_21 roots_21 5 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 4 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 5 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 6 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5 : ∀ i, 0 ≤ i → i < 432 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)))))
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
private theorem z6_976 : ∀ i, 976 ≤ i → i < 989 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 976 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 989 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split z6_496 (range_split z6_512 z6_528)) (range_split (range_split z6_544 z6_560) (range_split z6_576 z6_592))) (range_split (range_split (range_split z6_608 z6_624) (range_split z6_640 z6_656)) (range_split (range_split z6_672 z6_688) (range_split z6_704 z6_720)))) (range_split (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848))) (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 z6_976))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 333 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 333 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 16, 18)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (12297365780834156293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.not, [5]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [13]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130285__k11_aux

theorem PEqualNP.Outside.V_meta_130285__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297365780834156293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297365780834156293 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130285__k11_aux.upper, PEqualNP.Outside.V_meta_130285__k11_aux.lower⟩
