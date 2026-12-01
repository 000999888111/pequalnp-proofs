import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105330__k11_aux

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
def goal_108 : Nat := 0xfff0fff0ff00ff00f000f00000000000fff0fff0ff00ff00f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffcccccccc0000ffff000000000000ffffcccccccc0000ffff000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xfffcfffcff00ff00f000f00000000000fffcfffcff00ff00f000f00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xfffff0f0aaaa0000ffff000000000000fffff0f0aaaa0000ffff000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffccffccff00ffff000000000000ffffffccffccff00ffff000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffcccceeee0000ffff000000000000ffffcccceeee0000ffff000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xfffffcfccccc0000ffff000000000000fffffcfccccc0000ffff000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffffff0ff00ff00fffff00000000000fffffff0ff00ff00fffff00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffffcfceeee0000ffff000000000000fffffcfceeee0000ffff000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffccffeeff00ffff000000000000ffffffccffeeff00ffff000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffaaff00fffff00000000000fffffff0ffaaff00fffff00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffffcffccff00fffff00000000000fffffffcffccff00fffff00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffffcffeeff00fffff00000000000fffffffcffeeff00fffff00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(8, 72), (12, 44), (12, 76), (36, 44), (36, 100), (40, 44), (40, 104), (64, 72), (68, 76), (68, 100), (96, 100), (96, 104)]
def r1sG : List Nat := [8, 12, 12, 36, 36, 40, 40, 64, 68, 68, 96, 96]
def r2sG : List Nat := [72, 44, 76, 44, 100, 44, 104, 72, 76, 100, 100, 104]
def mpG : Nat := 0xfff
def pool6G : List Nat := [74818940841032]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65b34d30
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x11110000000000001111000000008080000080800000808000008084400000044000000440000004402020000000000000202000000001111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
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
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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

def isoMv_114 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_114 : Lower dom_114 roots_114 goal_114 5 :=
  lower_iso isoMv_114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108

namespace S_110
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (34, 98), (36, 44), (36, 100), (38, 46), (38, 102), (40, 44), (40, 104), (42, 46), (42, 106), (64, 72), (66, 74), (66, 98), (68, 76), (68, 100), (70, 78), (70, 102), (96, 98), (96, 100), (96, 104)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 34, 36, 36, 38, 38, 40, 40, 42, 42, 64, 66, 66, 68, 68, 70, 70, 96, 96, 96]
def r2sG : List Nat := [72, 74, 44, 76, 46, 78, 98, 44, 100, 46, 102, 44, 104, 46, 106, 72, 74, 98, 76, 100, 78, 102, 98, 100, 104]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [77026587454536, 46344314308652, 77146440353890, 105717036100708, 41842752243756, 74818970870344]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x6fa4df1d
  | 5, 0 => 0xdef7f98aa59fed9b9894e44c79f125725b7c8c2539eefc3e05ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa880000aa880000aa880000aa8955540000000000015554000000022220000222200002222000022220505000005050000050500000505aa000000aa000000aa000000aa0151500000000000015150000000028280000282800002828000028285555000055550000000000000000
  | 0, 1 => 0x50500000000000005050000000000000000000000000aaaa0000aaab515000015150000151500001515002a8000002a8000002a8000002a8000000055550000000000005555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x63c505b6315563a105615905315805673105635405
  | 6, 0, 0 => 0x631505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x19bf3ff01ff0066cce5c3f843003c1f8019f00780f79ff8000
  | 0, 1 => 0x780003fff8fd9ffbff0f803f803f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbbff7ffa9ff50e6cce543d0438afd5fba9bf51785f79ffd56b
  | 0, 1 => 0xa82f9400154a3fdbff9d40a8015802b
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
  | 4, 0 => 0xa2ecc04
  | 5, 0 => 0xf4e039d680fe88316ec57d015485778c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(16, 48), (17, 49), (17, 81), (20, 52), (21, 53), (21, 85), (32, 48), (33, 49), (36, 52), (36, 100), (37, 53), (37, 101), (65, 81), (68, 100), (69, 85), (69, 101), (80, 81), (80, 112), (84, 85), (84, 116), (96, 100), (96, 112), (97, 101), (97, 113)]
def r1sG : List Nat := [16, 17, 17, 20, 21, 21, 32, 33, 36, 36, 37, 37, 65, 68, 69, 69, 80, 80, 84, 84, 96, 96, 97, 97]
def r2sG : List Nat := [48, 49, 81, 52, 53, 85, 48, 49, 52, 100, 53, 101, 81, 100, 85, 101, 81, 112, 85, 116, 100, 112, 101, 113]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [40773288743216, 76025573748836, 75957123952721]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033000000000033003300000000cc000000cc000000cc000000cc00030003000300030003000300030003088008800880088008800880088008b30033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00f003f0cef38c0dcb6fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfaafdbaf55ff5cef38c5dcb6fffa24
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

theorem low_122 : Lower dom_122 roots_122 goal_122 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5000500050005000500050005000500, 64, 72)] (by decide +kernel) (by decide +kernel) low_114

def isoMv_115 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_115 : Lower dom_115 roots_115 goal_115 7 :=
  lower_iso isoMv_115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

def isoMv_118 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_118 : Lower dom_118 roots_118 goal_118 7 :=
  lower_iso isoMv_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110

def isoMv_124 : List (Nat × Nat) := [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_124 : Lower dom_124 roots_124 goal_124 6 :=
  lower_iso isoMv_124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122

theorem low_119 : Lower dom_119 roots_119 goal_119 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa00aa00aa00aa00aa, 80, 81)] (by decide +kernel) (by decide +kernel) low_118

theorem low_123 : Lower dom_123 roots_123 goal_123 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f000f000f000f000f00, 64, 72)] (by decide +kernel) (by decide +kernel) low_115

namespace S_125
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 44), (12, 76), (13, 45), (13, 77), (16, 48), (17, 49), (17, 81), (20, 52), (21, 53), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (32, 48), (33, 49), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (64, 72), (65, 73), (65, 81), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (80, 81), (80, 88), (80, 112), (84, 85), (84, 92), (84, 116), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 12, 12, 13, 13, 16, 17, 17, 20, 21, 21, 24, 24, 25, 25, 28, 28, 29, 29, 32, 33, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 64, 65, 65, 68, 68, 69, 69, 69, 80, 80, 80, 84, 84, 84, 96, 96, 96, 97, 97, 97]
def r2sG : List Nat := [72, 73, 44, 76, 45, 77, 48, 49, 81, 52, 53, 85, 56, 88, 57, 89, 60, 92, 61, 93, 48, 49, 44, 52, 100, 45, 53, 101, 44, 56, 104, 45, 57, 105, 72, 73, 81, 76, 100, 77, 85, 101, 81, 88, 112, 85, 92, 116, 100, 104, 112, 101, 105, 113]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [75991483690056, 39703841952048, 40807898296364, 45188514145328, 92519054725424, 76025707376740, 106777809267784]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xce189fc0ab927ca773bf584e7330ab0913568186
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc88888888cccccccc8888888b0303030303030303030303030303030cccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030300000000030303030000000008888888888888888888888888888888b3333333333333330000000000000000
  | 0, 1 => 0x3333333300000000333333330000000000000000cccccccccccccccc3030303030303030303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4361a069543616543180675436065432106
  | 7, 0, 0 => 0x5436106
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfc0e6ffff336c80e3e00fcf0e3cfc000fffc000000fc00000fffc000000fc03fc0fc000000fc00000e00e6e38b336cbffffc00000000
  | 0, 1 => 0xfffc000fffff00000ffffffffff1c1ff030f1c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfedf6ffff77fd89e3e09fcf0e3cfe490fffd55b524fd1124bfffc04922bfc93fc0fc982409fc50614e09e6e38b336cbffffe490aa92b
  | 0, 1 => 0x6dbc000aa92b000006dbd55b5361c1f6030f1c3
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
  | 5 => 1
  | 6 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc897d527
  | 6, 0 => 0xf476c5d5d61221bdc3e03a508b6345505c549113596020a7328aca9e20e0c8c4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x8989
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(8, 72), (10, 74), (12, 44), (12, 76), (14, 46), (14, 78), (16, 48), (18, 50), (18, 82), (20, 52), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 48), (34, 50), (34, 98), (36, 44), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (64, 72), (66, 74), (66, 82), (66, 98), (68, 76), (68, 100), (70, 78), (70, 86), (70, 102), (80, 82), (80, 88), (80, 112), (84, 86), (84, 92), (84, 116), (96, 98), (96, 100), (96, 104), (96, 112)]
def r1sG : List Nat := [8, 10, 12, 12, 14, 14, 16, 18, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 34, 36, 36, 36, 38, 38, 38, 40, 40, 40, 42, 42, 42, 64, 66, 66, 66, 68, 68, 70, 70, 70, 80, 80, 80, 84, 84, 84, 96, 96, 96, 96]
def r2sG : List Nat := [72, 74, 44, 76, 46, 78, 48, 50, 82, 52, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 48, 50, 98, 44, 52, 100, 46, 54, 102, 44, 56, 104, 46, 58, 106, 72, 74, 82, 98, 76, 100, 78, 86, 102, 82, 88, 112, 86, 92, 116, 98, 100, 104, 112]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [92523366339120, 46344314308652, 77095372337234, 77129530749026, 46292337583152, 39703858532912]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 12
  | 7 => 9
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7c01d373
  | 6, 0 => 0xe2591e0ab7ad71a7abe7c3928870eb766b69b9de4b190a20365b9890135a9b850882b9170794ed70055a1b150114de3f
  | 7, 0 => 0xc9dcc0d1c4b9451aafb03a389629d1cc54c670e04900c2cb44996c4834e3af2317d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa80000000000000000000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402a2a2a2a22222222282828280000000055555555555555550000000000000000
  | 0, 1 => 0x222222222222222200000000000000014141414000000001414141400000000282828282aaaaaaaa82828282aaaaaaa800000000000000055555555555555552222222222222222222222222222222200000001555555540000000155555556222222222222222000000000000000055555555555555555555555500000000
  | 0, 2 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a151515151515151515151515151515152aaaaaaaaaaaaaaaa82828282828282805050505050505050505050505050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x4188205
  | 6, 0, 0 => 0x20c4e02586271940660c4732988312e006189a650188311c0f6188eb50188313960620c4d301984188eb6188ea02590311cc56
  | 7, 0, 0 => 0x8311a006610623980e4188e6015e64188e6038083138c060308311ccc418a47301d04188e603906289cc07
  | 8, 0, 0 => 0x8311cc06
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
  | 0, 0 => 0xe3e007e3c38f000e771c6ccdb2f0000000000003c0007fff000000fc000003fff0000007e00ff03f0039c07e000003ffff800000000
  | 0, 1 => 0xffc62000000000000001f8000000fffe07e3ffffc00007ffffffffffc6238e4cc9343fff8000fffff0039c000000003ffffffff00000
  | 0, 2 => 0xfe3e1ffffc38f038ff71fefcfbeffffe07e3c38f3c707fe070f1c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2e3e04fe3c38f049e771c6ccdb2f9251249000003e4947fff556d48fd08924ffff011229fe48ff03f3a7dd4ff363cdbffffc924aa92b
  | 0, 1 => 0xed862208088024a09013f8506142efee4fe3ebcfc000036db556d4ed86238e4cc9341b6b8000aa92b1279d04122248bfffffffffffff
  | 0, 2 => 0xff3f1ffffd7bf0f9ff73fefcfbefffff6ff3ebcff4707ec070f1c3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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
  | 6 => 22
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcce14829cbfa0de6adb1ba19a419e3219d9a7797907d6bac8bcd310f8329b9df74da41bc72eecb34718be26f6806fd8b4b8d8662442820143ffaa2fb3ae8338a2f2285752f039330233de51b1ae1f04014e06d240bd32a63
  | 7, 0 => 0xef1d8f74a6db65159f0900429eb586be743552236b3ea21163fab46e635d6ed160b05f565f4485972faee1db2ebb9d352cdfff6127880699183a16db14e06d24112cbf771007ca6d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21012020218404708080000000061840a6081121022420330404000100001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x77caba8879087365423210
  | 7, 0 => 0x11011017777111110
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 2 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 3 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 9 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 0 = true)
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
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (10, 74), (11, 75), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 48), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 48), (33, 49), (34, 50), (34, 98), (35, 51), (35, 99), (36, 44), (36, 52), (36, 100), (37, 45), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (64, 72), (65, 73), (65, 81), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (80, 81), (80, 82), (80, 88), (80, 112), (84, 85), (84, 86), (84, 92), (84, 116), (96, 98), (96, 100), (96, 104), (96, 112), (97, 99), (97, 101), (97, 105), (97, 113)]
def r1sG : List Nat := [8, 9, 10, 11, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 38, 38, 38, 39, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 80, 80, 80, 80, 84, 84, 84, 84, 96, 96, 96, 96, 97, 97, 97, 97]
def r2sG : List Nat := [72, 73, 74, 75, 44, 76, 45, 77, 46, 78, 47, 79, 48, 49, 81, 50, 82, 51, 83, 52, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 48, 49, 50, 98, 51, 99, 44, 52, 100, 45, 53, 101, 46, 54, 102, 47, 55, 103, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 72, 73, 81, 74, 82, 98, 75, 83, 99, 76, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 81, 82, 88, 112, 85, 86, 92, 116, 98, 100, 104, 112, 99, 101, 105, 113]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [78199130434636, 92665553244498, 106820859472996, 43015295095088, 47448137680940, 106958985244770, 106786498031697, 43015295092780, 77129547592034, 75991513719368, 41911704891436, 78233354121316, 92523383181616, 78199130435665, 92665553236050, 73852487740514, 46344331151660, 92526871654500, 107014602772848, 47448137680944, 92665553236040, 45188548547120, 47396160889904]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 3
  | 6 => 76
  | 7 => 586
  | 8 => 360
  | 9 => 30
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc3e04f95349b65192d99747e
  | 6, 0 => 0xd6946bccd690fc56cf8f0bbbcb86a2abc7b96c6fc71279edc41e00eebb3ff649b94de724b44cc998b04d615ab0234f19afafe856ae8b4903aa793673a99fb17aa5954f23a3d0c1c79e0d3c669a3bb3bd99d67eae96cebf7395d39c858afd911c8732e838872810b68594411283be44477d927788768d1777766e18c4763caf5a74070af9731368806f37d28e6a062aeb67e984235d4dcd66596e9e05594311d45926053c56253d1a5378db2c531b6d5d50d5b99d44d1be1d3c4ef0623a8c391a35d42ab52adda69b2a3ca36d2889e54f279f043a214cac541c913b191a11743c12abb3dc10b48f0b107ec1da1044b6da0d3cf79f0518e215044bd92201c6b552
  | 6, 1 => 0xfdbcb709fd9ba290fad26babf3f366eff3c96089f0b5cf1cf00f7b8bed8ba572df4548b4df1d9d62df0b6312ddfcd206
  | 7, 0 => 0x1a3cd7d119f11f49198ad6421970ba1c196137c71930386b18b820461885cd5418197f5f179f56e01779615f171b46a816d7bf6816d43253161ca6fe15fca23615e1007b1527cf5b14ec006314e9bf2214048346132f3bae1247350612429a0511b2c035112d69cb10c2f5051092fa65107ee1450fa5fd120f4dab8f0efbd24b0e657e930e262e370daa57250d77f2150bfbc2280b37ca880ac3c2f00a35e04f0a16031a0a03363809ecdd2d09b6e33a09928d3a098f4acd093deaba087b508f07f0224907b3f6a50706b2c406a874ac044817e303f8ce1903b4ae7b037712070187ef96018444850173efe300ee7a9a00ed565700bd337000b9ea4b000152b3
  | 7, 1 => 0x343f2e5734126f5e33f93bed33158497328181fc31932a8630df2e77303fa68f2fa77c282ea2529b2e5c60432e5488252dfeff862de73c532da94dc12d993d4d2d0bae422ce16d0d2bebff812adb17f52a77c53e29e3487529c92c4f29a05f79291da7f329118cb728e7344628b48a2f282ad52b2773b8db272ca4862604191425fe02b425b64e9e25771f2b2559c8a3251ff9a024a7126b246cacb824226c1b23daaaca237db9712346bf0422290fc921b6d0cc20ae55402098f7d22039438d200418631fb8a6361fb278471f9e8a101f5c86281ef3bdcc1e5468921e40eba91e15127d1e0400751df8bd821d0202471c98c68b1c71e4881c2ddfdb1a5e9e63
  | 7, 2 => 0x4c0247bc4bec6c984bbd02394b730a184b5bdbda4b4d97c54a77870c498c6bec491384b748471d1647e2b92d47c2e0ae472ee203471a41aa46eb99b446cafe81467018b646250cd245c6590443ea1d8f436df6ca434e2aa4431c0f574311732d428bfec142870bdb41f812fb41eaaf0b4141bd054131399b412ec88440af39184002d3a33ff90fc23f8ec7693eecbc8d3ec585cf3ea2494b3e7ea2cb3dbcd7213dab0aa53d80d1ea3d41a8e33d3953f53cf23fa03c19e0613bfa6a933bcc15eb3b93fa653b0369a73af7f12a3a34bc2a3a292a323943548b390150a338128bbe37c37a0f377e35a0377e238236c2c61036269e4a35ecdf8f35cc9a9f3504a780
  | 7, 3 => 0x6937a9b76929db106747949567241fa06714e3fa66e94840666162a16613982b65b6965d649f9cbd643aed976403b65763686534630a18df61eb1f0e61b207b2612176f46115383f603392ad602730d05ff310fc5ec709475dff6d5a5dfc7ba45d8ee80a5d557ca95d358d865d1cf2565cc2d6e75cbea6015cab9ecd5beaa7ec5b2f385c5ac17ba85a9d9cf059b96e77592d247658bd71e3584c301f5814b27556ef226256be6d8f56b3e7e05690d60d5670a31955beaadc556ef3b35452cfc05429d84b53d021ab5374d84452f1a43952f0824e527181ba523ac7af515c6a36509bc78750447e7d4f9b58fd4d7ce0cc4d6c88044d3e1ed84c83a5fa4c6ecdb0
  | 7, 4 => 0x8b6ea78d8ab0e49f8a26b63889e0e4fd89931a8788eb7e15883da61f880cee8688088dce875bae168717529286815118861c87ec861c2e0f85c8c271847892e4845f39ac845e76be83bb23a983337b9381c1eef57efe8b0a7ebd748f7ea358697e70ae527d0d2faf7c4de4f57c2e1b827c09507f7c06d0a07b32273d7b205a2c7abc8ee479f31e18799459167923b56e78adaf3c786ac26e77e533ec770b5dba76f25705763e86c575f567b0754e146e744c28c073803e2a73728860727c2282713c407e70bbaed6708c04e07063380a6ff9f4c36f80bd8a6e93a4626df680d76cf2899a6ce793366c5f0b096bc2002f6b34f9f16b12ba756a4092026989366f
  | 7, 5 => 0xa5577d20a543498aa5034202a4c2c051a45feeeda3e62296a3bb63e1a3b10deea385af78a30fcab5a2c9a55ca1e887fea1bba7cca179265ca0c698b2a0ba5741a03607f49f7181e09f1579969edb3ba09ecfa8da9e0341399d7f04d19cc802e89cc457d79c8253ef9c44ea4b9c2486ca9be130f59bbab80a9b92527f9b6abb3c9aff38ec9a9c48d3996de2db984822e4981c1dba9743c199970c89ac969687e395bef7c69546dfa1944352c793cbe0d292ab66599248a43491e919b991d10b0191b68eb691748ace912a510d90716d3c9037466e8f6d02cd8f5a87fa8f397cbb8f190fad8dceafe18dc931fe8dc0145e8d3a47a58d32f1478cadea3e8b88bec2
  | 7, 6 => 0xc0f11e14c0c99b53bfed5b53bf74741ebeeeeb2fbea80c7dbe86d256be2daaedbd7d5e91bd3de92cbcb84041bcb49530bc21c0afbbc3745abacbd0f8b9f711bab980fefbb93fae28b8f8f515b84bed37b7ee2817b75cc096b6a0808bb6022235b5e996d6b5af351fb55bb435b5371cfab532e75fb5092363b4b86120b4a14b19b430c5d5b3bb917db3532f07b30c7f63b29ba3b2b23a4e17b20a6775b1a6cc0fb12eba5eb08b6749af6debc9ae31e507adf88a58ac82173dac65e7a8ac1c9af8ac132a3dabbef497ab40f1f2aa8dbee1aa8645b2aa735ec5a9f54c86a9de09e9a767e5cca736751fa6eefa16a6addebba6a2b598a5f12649a59124a3a56f79fa
  | 7, 7 => 0xd6159a45d5fe0f03d5cab487d58069dad545c405d5221d85d4918872d43ee6d4d40d082cd3fd2036d39f0defd2866056d24b9753d240b5b8d19027c3d12fb3d4d0dc7e4fd0a6bfffd0916c12d045cd86d036e7cecfe00e55cf765337cf4c4974cf007eb0ce973472cdc1954ecd2f2893cd2dcdf1ccdedb45ccd33dd8cc9c318dcc669e25cc478247cc3ff22ccbaf31f0cb37e1d1cb214f4fcad384d9c9e265edc9949b77c93799a9c8d67235c8c84686c8220fdec748471ec6f2a4f0c61b2b47c56630fac537b917c53386e3c5330afec4a27a40c44e8db7c3b495f9c3aba13ac39c7124c3246cf4c2c43e82c2b3cc2dc1dcdf04c1d8c557c17e92afc10feb56
  | 7, 8 => 0xf81ad457f7c4f1aef7ae3510f76b5307f6767b64f44badfaf430bb52f41489fdf3619473f23e7812f1814993f0c425b5f0bb5d0ff0b3f493ef6f7f02ee0f2c2aedb1d2a7ecc37b31ec1a55b1eb477ce2eb27efb9eaf44f31eab89a10ea9f9bb1e9d2a346e984d8d0e8b96856e8555ecde83bfeede7f9ecdfe75a83ace7151fd0e6e67530e6c7555ae5abbc3ae592816be441dd62e4205b86e3e3aaefe3b08f7ce3abda58e3873068e2d27f00e2a40986e1e899f6e0d99f93e08e32fbe02fe6a6de770fafde50faa1de38ced3dd8dea65dd76bad4dd596074dd17d239dd008157dc81d057dc2eb288dc198727db31edb9d988d2ead92a8695d8796747d7f3cddb
  | 7, 9 => 0xfcec1601fc792c06fbf8e9a3fbc92630fa7ee474fa7e6a0efa06cc4ff9946afaf8e60afef822de5c
  | 8, 0 => 0x3a292a3238b59803379bce513758d8c134a6bbf33415ef49331bd8e23271372f316461b03158e5f72eeb9d9e2ecb0af82eb4e17b2de250752d9c2f0a2d3767d92d137bb42b61d0852b1fd4852603f20d25eb3ab625cf8ed225050bbd24582c84242898c8210bef7d20d53b2f20d44a152073dbac1ebe6d631eb998df1cf51ab41ca7503e1a80a4a91a69146e19056fde179e925316a9a7d614e4c63814d87607144d75e413e03d4013b0aa6913525e1412034bf41134d98b10cf47f7107bd7e2100673930f5b4b4d0f5129f60edacd9f090539cd08acfdab07e8d250072f7f9a0706b2c4039fa6b5030285c302073845015fae6701203cb500e40cbc00672439
  | 8, 1 => 0x61437d3a612176f460de9ed75ffebdc45fcb7c025e76f40d5e10b92b5df314645d220a4f5d17af7e5cf92bd15c09abb45bd7019d5b104e755a4f1bf45a3189ca59e3bf54595bcad858afec95587c4011582b812f56bc14ea561caa3e554b8737535bbafb53580fea52f4ce4052c74340528778155214412e5193eedc502479b54fd860234ef8d9b44db846f84d5b0f1f4d2c78994c52afd94bda97b44b7de22049f6a9c1493f1e6c48c49ed0485d3356484a46c9479eb2bf4750e8494747e7a84729fcca451c491b4210a9cf41bf3ebf416b83fa41533fe14129e34b3fb6052e3ea9d6383e70b6583db6d5af3c72e43a3c47a3c83c44578e3b256fed3b20111c
  | 8, 2 => 0x8a31c075873a7812869920c38679d8ee863e8dca8612f9bc84554d61841082cd8379858d8366f5eb8335bccb82912c53815e91d78108163e80761e00802e66108028538a7f4e6f717edf79a77e64327c7e439ce07caee35a7b6994847a915ed17a4a86af7a2aab227947844078bbf1df78668a147824a817781bbe8877a9b5ef7761408c7656ba3b75ae762f751a8a6973fcdb2e73d65445739aba4d73254b117238ba20705be07b702538917014b70e6f1ce2016ddf9bf86d7021b16c53776b6b35032c6aad1ab56aa09af06990f250694327da68ef120d6734e6cc66a00faf6633c4bb65c297b665a3f96a63457f726252acaa61c4ca09619d587e6176ff93
  | 8, 3 => 0xbcb08eaabca76cc7ba7e2584ba09eb20b9b6b765b7f3667ab6e81122b655f301b63c66bbb4e46663b41962a2b3a73663b38388a0b2eae545b2de2e72b2aee19fb270e6dfb1b9b89cb1969067b1835a13af29480ead512624ac857047aba938e9aaab0016aa2928b5a8836763a7451c10a6132c8fa3a5a005a22ad984a0580e3aa01ea3699fdffdca9e80c2f39d74f3089d4346a79c8471599abe4f199a1ae87b99f35381999d40fd99563c299953801d9856c76d975d6505973ed5bb971d1063971b78fa9570bdbb948b2054943c37c093ef512a9315886a924c0e449121e4c89089b0019016997d8f0d1f5a8e158a828d7050208ca08ee28c9532ee8b46ae33
  | 8, 4 => 0xe4ee52bee3e7eb29e3db6be9e08b28c6dffc3c88dfb16006dfae7212deea97d0dd999779dd2676c2dc73032bdba8f6f6db9cc1d4da67937eda117184d9b0c9aad9997548d92f797bd7e537bfd7db7475d76b586dd7575791d744e4e4d64c5e49d6324223d60cd6cfd4f48d21d4950c5cd3dcceafd395ba5ad382f9b6d134612bd08ef8b3d051f780cfe6cf45cf7e006acf56029bcee4c0d7ce2f4783ce21b05ace077de0cdfdc547cd6a2309cd1d64afcd1adb1fcc905a49cc498e70cb9ed109cb510693ca6f605dc9b8ff51c9a9074bc93813c2c8056c20c74fc98cc4c3a943c44cc87bc28f7a3bc24a4dcbc2054b3fbf258e37be9151c1bdbf2075bceb6ddd
  | 8, 5 => 0xfe1aa226fd04dd5bfcfd74c7fcb712e5fc5a1117fbd7cab9fa3b72c5f9eda84ff891dd94f855826cf7e6fda7f7c4f1aef7705476f6d70d67f6968bb6f5d284e5f4e5aef1f4d26aa8f43262c4f3efffe7f2d80fa1f28e22a6f2301733f1551f9cf062e301efd70c9eef463ff4eef0d408ee4e9137edc22ff3ec628b55ec622596ec489f2be8083267e7ab06f8e6c9add1e6b6c017e548998ee5439b84e4fa4eb6
  | 9, 0 => 0xf7e6f7f4f1b3c92fddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eb34acaf8ad4d2290aa83b7faa71f529c904481bd867a875885e9baae7be7163e4d8b8bdc4328eb0136c21e2330be63352efa42272a92cbe429b9032425b09a1419d93785120d0f3e0ebf39420c51f0e90a79ceff06b831c8
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00fffff0f0ffaaf0a0fffff0f0ffaaf0a0ccccccccccccccccccccccccccccccccffffffff00000000ffffffff00000000ffffff00ffffff00ffffff00ffffff00fffff0f0aaaaa0a0fffff0f0aaaaa0a0ffccffccffccffccffccffccffccffccffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000fffffcfceeeeececfffff0f0aaaaa0a0ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xffffffffff00ff00ff00ff00ff00ff00fffffcfc00000000fffffcfc00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeefffff0f0fffff0f0fffff0f0fffff0f0000000ff000000ff000000ff000000fffffff0f000000000fffff0f000000000ccccccccccccc0c0ccccccccccccc0c0ffff0000eeee0000ffff0000eeee0000
  | 0, 3 => 0xfffffcfceeeeececfffffcfceeeeecec00000000ffffffff00000000ffffffffffffffffaaaaaaaa0000000000000000ffccffccffccffcc0000000000000000ffaaffaaffaaffaaffaaffaaffaaffaacccccccccccccccc00000000000000000000000000000000ffffffffffffffffffccffccffccffccff00ff00ff00ff00
  | 0, 4 => 0xfcfcfcfcccccccccf0f0f0f000000000ffffffffffaaffaa0000000000000000ffffffffffeeffee000000000000000000000f0f00000f0f00000f0f00000f0f03030303333333330f0f0f0fffffffffffeeffeeffeeffeeffeeffeeffeeffeeffffffffaaaaaaaaffffffffaaaaaaaafcfcfcfcececececf0f0f0f0a0a0a0a0
  | 0, 5 => 0xfffff0f0ff00f000fffff0f0ff00f000ffffffffffaaffaaffffffffffaaffaafffff0f0ffff0000fffff0f0ffff0000ffffffff00000000ffff0000000000003333333333333333333333333333333300000000ffffffffffffffff000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff00ff00ffffffffff00ff00
  | 0, 6 => 0xfcfcfcfcfcfcfcfc0000000000000000f0f0f0f0aaaaaaaaf0f0f0f0aaaaaaaaccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000f0f0f0f055555555f0f0f0f055555555fffff0f0eeeee0e0fffff0f0eeeee0e0fcfcfcfcccccccccfcfcf0f0cccc0000f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 0, 7 => 0xccccccccffffffffccccccccffffffff00000000eeeeeeee00000000eeeeeeeef0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffff0000ffee0000ffff0000ffee0000ffffffffffff0000ffff0000ffff0000ffffffcceeeeeeccffffffcceeeeeeccfffffcfcccccccccfffff0f000000000fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 8 => 0x330033003300330033003300330033f0f0f0f000000000f0f0f0f00000000000000f0f55555f5f00000f0f55555f5fffffffff0000000000000000ffffffff0000ffff0000ffff0000ffff0000fffffefefefeeeeeeeeefafafafaaaaaaaaaf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 0, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000033333333333333330000000000000000cccccccccccccccccc00cc00cc00cc00ffffffffeeeeeeeeeeeeeeeeeeeeeeee11111111111111111111111111111111ffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffffffffff00000000f0f0f0f0fffffffff0f0f0f0ffffffff
  | 0, 10 => 0xfcfcfcfc00000000fcfcfcfc000000000000000055555555ffffffffffffffffccccccccccccccccccccccccffffffff00000000555555550000000055555555ccccccccccccccccffffffffcccccccc33333333333300003333333333330000ffeeffeeffeeffeeff00ff00ff00ff00fffffafaaaaaaaaafffffafaaaaaaaaa
  | 0, 11 => 0xcccccccccccccccccccccccc00000000ffffffffeeeeeeeecccccccccccccccc0f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ffffffffff00ff000000000000000000aaaaaaaaaaaaaaaaffffffffffffffffffffccccffffccccffffccccffffccccffffffffccccccccffffffffcccccccc
  | 0, 12 => 0xf0f0f0f000000000f0f0f0f00000000ffffffff00000000ffffff0000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a000000000ffffffffffffffffffffffffffffffffaaaaaaaaffaaffaaaaaaaaaaffffffccffffffccffffffccffffffcc
  | 0, 13 => 0xffffffffffffffffffff0000ffff0000ffccffccffccffccfffffffffffffffffffff0f0fffff0f0000000000000000000110011001100110011001100110011ffaaffaaffaaffaaffffffffffffffffcccccccccccc8888cccccccccccc8888cccccccccccc0000cccccccccccc0000aaaaaaaaaaaaaaaaffffffffaaaaaaaa
  | 0, 14 => 0xffffffffaaaaaaaaf0f0f0f0a0a0a0a0eeeeeeeeeeeeeeeeffffffffffffffff0f0f0f0f0f0f00000f0f0f0f0f0f0000fffffcfcfffffcfcfffffcfcfffffcfcccccccccccccccccccccffffccccffffffffffffeeeeeeeeaaaaaaaaaaaaaaaaffffffffeeeeeeeeffffffff0000000033333333333333333030303030303030
  | 0, 15 => 0xffffffaaaaaaaaaaffffffaaaaaaaaaafffffcfcccccccccfffffcfccccccccccccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaffaaffaaffaafffffff0f0fffffffffffff0f0ffffffffff33ff33ff33ff33ff00ff00ff00ff00fffff0f0fffff0f0ff00f000ff00f000fffff0f0ffffa0a0fffff0f0ffffa0a0
  | 1, 0 => 0xff00ff00ff55ff55ff00ff00ff55ff55ffffffff00000000ff00ff000000000000000000111111110000000011111111ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffffff0000000000ffffff000000000000000000555555555555555555555555
  | 1, 1 => 0xffffffffeeeeeeee0000000000000000ccccccccccccccccccffccffccffccffffeeffeeffeeffee0000000000000000f0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffffaaffaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafaaaaafafaaaaafafaaaaafafffffff00aaaaaa00ffffff00aaaaaa00
  | 1, 2 => 0xffffffffaaaaaaaacccccccc88888888cccccccccccccccccccccccc88888888f0f0f0f0fffffffff0f0f0f0f0f0f0f0aaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111110000000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffcccccccccccccccc00000000cccccccc
  | 1, 3 => 0xf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffccccccccccffffffccccccccccfffff0f0ccccc0c0fffff0f0ccccc0c0ffffffffaaaaaaaaff00ff00aa00aa0033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ffffffff00ffffff00000000000000000033333333333333333333000033330000
  | 1, 4 => 0xf0f0000000000000f0f00000000ffffffffffaaffaaffaaffaaffaaffaaf0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffffccccccccddddddddccccccccddddddddfffffff0fffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 1, 5 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffff00000000ffffffff00000000ffffffff000000000000000000000f0f0000ffff00000f0f0000ffff0000000055555555000000000000000000000000005500550000000000550055fefefefeaaaaaaaafefefefeaaaaaaaaffffffff00000000fffff0f000000000
  | 1, 6 => 0xaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffffffeeffeeffffffffffeeffeeff00ff00ff00ff00ff00ff00ffffffffffffffffffaaffaaff00ff00ff00ff00ffff0f0fffff0000ffff0f0fffff0000cccccccccccccccccfcfcfcfcfcfcfcffffffffffffff0f0fffffffffffff0f0fffffffff0f0f0f0fffffffff0f0f0f0
  | 1, 7 => 0xffffffffffffff000000000000000000ffffffffaaaaaaaaffffaaaaaaaaaaaaccccccccccccffffccccccccccccfffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0fffffffffaaaaaaaaffff0000aaaa00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 1, 8 => 0xfffff0f0fffff0f0fffff0f00000000000000f0fffffffff00000f0fffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f000000000f0f0f0f0f0f0f0f0ffffffffffff0000000000000000000033333333333333333333333300000000afafafafaaaaaaaaafafafafaaaaaaaafffffffffffffffffffff0f0fffff0f0
  | 1, 9 => 0xffffffffffccffccffffffffffccffccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000003300330033003300000000000000000000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff0000000003030303030303030303030303030303aaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 10 => 0xffff0000ffff0000ffffffffffffffff00000000333333330000000033333333f0f0f0f0f0f0f0f0ffffffffffffffffffffffffccccccccccccccccccccccccffffffffffff0000ffffffffffff0000ffffffffffffffffff00ff00ff00ff00000000000f0f0f0f000000000f0f0f0f00000000000000000000ffff0000ffff
  | 1, 11 => 0x3333333333333333ffffffffffffffffccccccccccccccccfffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00ff00ff00ff00ffffffffffffffff000000000000ffff000000000000fffffffffffff0f0f0f0f0f0f0f0f0f0f0f000000000000000000f0f0f0f0f0f0f0f
  | 1, 12 => 0xffffffffffffffffffffccccffffccccffffffffffffaaaaffffffffffffaaaaff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcffffffff00000000cccccccc00000000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffffffffccffccffccffcc
  | 1, 13 => 0xffffffffffffffffeeeeeeeeeeeeeeeefffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ffff0000ffffffffffff0000ffffffff000000000000000000ff00ff00ff00fffffffffffafafafafffffffffafafafaffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00ff
  | 1, 14 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fefefefefefefefefefefefefefefefefffffff0fffffff0fffffff0fffffff0ffffffffcccccccc0000000000000000fffffffffcfcfcfcfffffffffcfcfcfc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40908070050403060500504030201005
  | 6, 0, 0 => 0x408070b2300600040314220500600210408072000600041f1408070060003141b051e006000408070c1d1c6000403141b001a600190410070c05600040314180b00604140801170b00700161408071500600040312010b006000414010b1300600120807110b0060004100c050f006000e0d0c050b0a6
  | 6, 0, 1 => 0x4031401150060019040208070560004032f050b006002e04031405006002d2c07050b00600040208050f00600040208072b006002a08070c050b600041007052900600280312050b006002104080727006000408070c261a600040801070c2560004031b052400600041f0208070060019040314010b6
  | 6, 0, 2 => 0x408073815376000403140b001c6000314010b1e0060019040807270b6000403121b050060004141b051300600080736051e006000408070c0525600350408070c346040314010b000a70004080733050060004320807050060010070c051e00600041001070c00600040807310b006000410073005006
  | 6, 0, 3 => 0x20807051e0060004060807050060004020801070060004020807001a6000410074105006001608070c1500600190403141b056000403010b2400600041007400c0060008070c3f3e006000410073d0500600043c01070c00600123b07050b00600043a08070c006000403141b2b00600043908070b006
  | 6, 0, 4 => 0x807270b1e00604143b01070b007000403140b470060004100746050060021040314010060004031422010060004080705450060004030207050060008070c050b44600041f08070c006000407270b43006000408074227006
  | 7, 0, 0 => 0x45008070c0500700190408074f050b700080748050b1e007004a04070c0543007000408070b29004e70035190408070c15700210408070c4d007002e0403080c050070004070c0b47430070021070c05431e007000408070c4c0500700040807400c4b007004a040807052900700490e070c050b0a70019040807050b2470004080107480b007
  | 7, 0, 1 => 0x580807570c0b00700560408070c05007000408070c001d1a700040308010c15007002e0414080705007000408070c550b007000408070529540070004070b2b294300700530408070c0b0070004070c0b43004e70004080c050f00347000004020807050060035190408070b297000408070c0b5200700040851070c0500700040c15050f43007
  | 7, 0, 2 => 0x40807050b5d007002108070c1e001a700210408075c05007001904080d0c050b700042d08070b2b007004908070c050b5b7002e0408070c2b00700580410070c0500700040801070c001d700042f0807050b007004908074f050b0a700355a190408070c70004070c0543540070004590807152900700351904070c0b43700210412080705007
  | 7, 0, 3 => 0x40861070c05007000408074038150070049080746050b0a70021040807462b007000418070c0b4300700210801070c1e0070008070c051e001d7001904080715052970004600822070c00700190408070c5f0b7000408070c5e05007000407460b43001a700040807570c150070008074615051e00700082201070c1e00700041408010715007
  | 7, 0, 4 => 0x6608070c050b0070049140807050b0a700190408070c053470021041408072b00700040807650b2b00700210408070c001c7004a040801070c007001904070c150543700210408076405007004a04080730050070049080d0c050b0a70014080715051e0070021040807630500700624908070c050b70004080738050b3770035210408070c007
  | 7, 0, 5 => 0x6b0408070c050070049081b070c050a700210408070c6a007004a08070c051e007005a190408070529700040807690b2900700680408070c05007000408070c54001a700190407050b294370021041408050f00700041b070c43001a7000746050b431e00700040807150567007004908070c5f0b0a7040308010c0b000a80008070c0b471e007
  | 7, 0, 6 => 0x407050b67430070004080738050b6d700192e0408070c057005a1904070c0543700040801070c6c0070049080c050b0f0a7002104080c2b0f0070021080748051e00704140801070b000a800040741050b430070008070b2b291e0070008070c0b1e004e700040801070c5400700040c0b0f43001a700080c15050f1e007004908070c0b2b0a7
  | 7, 0, 7 => 0x2104073d0543007005908070c151e0070004031407150500700192104080746057000c050b0f431e007000422070c05430070000040807270b0060004081b0c0513007000408070c0b7000700070c0b2b431e0070004036f010c0b007001b070c05431e00700351908070c0b1e7006e0408070c0b0070019042d0807050b700082c0746050b007
  | 7, 0, 8 => 0x4080746054b0070035040807460b007000408070c730b007000408071505240070004080748050b00700192104140807057001904080765050b7000818070c0b1e0070004143b07050b00700190408070b291a7000308010c0b1e00700040e07050b29007000408070c05720070019040801070c157000807460b1e001a700710408070c05007
  | 7, 0, 9 => 0x140801070b1e00700041208050b0f0070019210408070c2b700210478080705007000408070c77050070076190408070c057005a190408070c1a700040807050b75007001608070c050b00700047414080715007000403080c0b001c7001904070c0b431a7001908070c15051e700041208070b2b007001408070b1e001a7000412081b0705007
  | 7, 0, 10 => 0x210408070c7d00700080c0b0f1e001a700041408070b001c7000403081b0c2b00700192104080c050f7000408070c057c007007b0807050b1e0070004087a070c0b00700190807050b291e7005a19040801070c700081b070c1e001a70004080779050b00700190401070c0b4370035041408070b007000408074f1505007000408070b67001a7
  | 7, 0, 11 => 0x2104080730050070004080c054b0f007000807050b671e007000408073d05001d7003504080c0b0f007000408070c058000700190408070c4d0b7005a1908070c051e70008070c690b1e0070019070c050b431e700210408073d001a700080741050b1e007003504081b070c00704031407050b000a800047f08070c0500700047e08070c0b007
  | 7, 0, 12 => 0x40e01070c0b00700048808070c0500700040887070c0500700040314070b001a7002108073d051e0070414080786050b008000408070c058500700045014080705007000414080b2b0f007000822070c051e0070008070c840b1e0070083190408070c05700040807820c05007002881080c050b0070004074f050b43007000414081b072b007
  | 7, 0, 13 => 0xe070c050b1e00700000403141b05006000848050b0f1e00700040d0c050b43007000408070b24001a7000414080740150070008070c153f1e007004a0408073d050070004080746058a007000807480b2b1e007000408075f0b29007005a040807460500700081b0748051e007001904120807050b7000408070c0589007000408070c0500267
  | 7, 0, 14 => 0x35190408070c0b7004a040807400c0070019040807460b2b7000408074f0b001a700190801070c0b1e70004080705290034700031407050b1e007000408070c150037700190403081b0c0570004071505294300700040801070b240070004140807058a00700210408074805007005a0414080705007004a0410070c05007001908070c0b1e1a7
  | 7, 0, 15 => 0x408078c050b0070076350408070c0070004080c058a0f00700042d0807150500700040807467d0b007005a04080c050f0070019041408070b2b700190414081b0705700190408070c0b1c7000408070c056c007000807050b241e007000408070c058b007000408070c8a2b007005a0408070c2b007000408073d055400700190408070c054b7
  | 7, 1, 0 => 0x408070c0594007002e04070c0543007001904080c0b2b0f70019080748050b1e7000408070c0500937004a0408074105007000408070c05920070049082c070c050b70008070c050b910a70008070c0b1e90007001904081b070c2b7000408070c05008f70008074f050b1e007000408070c8e0b0070019041408050b0f700040801070c008d7
  | 7, 1, 1 => 0x401070c1543007000408070c0b9b007000408079a050b007004908070c15050a70019040807400c15700080d0c050b1e0070021040746054300700046f070c050b997000408070c0b9800700047b0807050b00700210408070c47007000408070c059700700210408070c9600700080795050b1e0070019530408070c0b700040807651505007
  | 7, 1, 2 => 0x2e0408070c001a7002104070c2b43007003519210408070c70008070c051e0034700070c1505431e00700049d0807050b00700490807050b290a700210408072b2900700210408070c004e700190408070c058a70004070b2943001a700040801070c00347000408079c0c050070008071505291e00700040307050b240070008070c5f0b1e007
  | 7, 1, 3 => 0x408070c153f00700040807a1050b0070004030822010c00700040807480b2b0070004081b074805007000408070589240070021040c050f4300700040807a0050b00700042d6f07050b0070007050b29431e0070016140807050b00700040807050b9f00700042d08070b001a7004908070c058a0a700049e08070c0b0070049070c050b430a7
  | 7, 1, 4 => 0x2104140807001a700040807650b001a7002d0807050b1e0070004501208070500700047e1408070b007002e08070c051e007006b190408070c05700041208071505007000408074605001d70021040818070c0070019680408070c05700040848050b0f0070021040308010c00700190408070c7d0b7000408070ca205007002104080746001a7
  | 7, 1, 5 => 0x8070b291e001a700350408070c15007000801070c151e00700192104080705297004908070c0b0a1a7006e190408070c0b7043b0801070c0b0080021080746051e00700210414080107007000414080705001d7000403080c0b47007000408a6070c050070004140822010700700040807a5050b007000408070ca4050070004a3070c050b007
  | 7, 1, 6 => 0x350408070b290070004080c050f001d700040807460b004e70004140807058900700210408070c6900700192104070c054370021040807410500700041408070b470070021140807051e00700080765050b1e00700040807050ba700700490801070c0b0a7002104080c0f001a7004a0408074605007000408070c2b001d700046008070c15007
  | 7, 1, 7 => 0x210408070c8400700041408070b004e7000407460b2b430070001070c0b431e007003519040807460b7000408070c05aa0070004140815050f007000408070c05008d7001904080748050b7002108070c2b1e00700040807a90c05007004a041408070500700a808070c050b0070021040807056700700040807054b2900700070c0b431e001a7
  | 7, 1, 8 => 0x4a04080c050f007000414080705540070004081b070c004e7003519041408070b70004070c0b43001c70004590807461500700040208070c050070008074815051e00700040807050bac00700355a0408070c0070021080c050f1e007000408010c0b130070004080795050b007003504070c0b4300700040807460554007000408070c0500ab7
  | 7, 1, 9 => 0xb1120807050b007002104031407050070019040807461505700b0120807050b007001904082201070c70004120801070b007000408070c2b540070019210408070c1a700041b070c2b4300700351904081b070c70004080c0b0f004e700041208070b001a70008070c4d0b1e00700af0408070c051d70008070c050baead700040308180c0b007
  | 7, 1, 10 => 0x19041408071505700120807050b1e007004a045908070c00700280408180c0b0070004036f1b0c050070004b30807050b007000408070cb20b007000403081b0c001a70004080c050f54007001921040801070c700040c0b2b0f4300700190408070c051d7000748050b431e00704033b070c050b00800351904080c0b0f70004140818070b007
  | 7, 1, 11 => 0x210408074f05007000408b50c050b007005a19040807460570004080746690b00700040807400c003470019040746050b437000414081b07001a700040801070c4b007000407400c1543007000408b4070c0500700190408070c0b47700192108070c051e700040807058a29007005a0408070529007000459080c150f00700210408070524007
  | 7, 1, 12 => 0x190408070b2b297000408070c05b800700190408070c0b4e70008070c054b1e007003508070c0b1e00700040308220c05007000807460b2b1e007001904080c15050f70008070c051e3e007000408070c05b700700b6040801070c007000414080b0f001a70004070c058a4300700194a0408070c057005a04070c05430070003081b0c051e007
  | 7, 1, 13 => 0x5a190408070c2b7000408077d0b290070004080730150500700190408070c05547000408ba070c05007001904070c0b2b4370019041b070c05437001408070b2b1e0070014081b07051e0070008070c0b1e001c7000807480b1e001a700040e074f050b007040308170c050b00800040801170c0b007002104080705b9007005a1904140807057
  | 7, 1, 14 => 0x210408070c5f0070414081707050b0080019045908070c157005a1904080c050f70004031207050b00700081b070c2b1e00700490408070c051d700047e1208070b0070019040c050b0f437000408070b2b67007001408050b0f1e00700041407050b1300700040807bc050b00700080107480b1e00700041408220705007000408bb0c050b007
  | 7, 1, 15 => 0x4c00807050b6d700040e0d0c050b00700210408073d2b007000408070c8a001a700760408070c05007005a0408070c001a70019040818070c0b7000408070c050bbf700080c0b2b0f1e0070019040308010c0b70004be08070c05007007635190408070c70019040807460b1a7000408070cbd0b00700040e0746050b0070000040314010b006
  | 7, 2, 0 => 0x1904081b070c1a7000408070c05c50070028040314050b0070019040807c4050b7040801070c0b00c380019080746050b1e70021040705294300700040807481505007001904140801070b7000807400c151e007000408070c0bc200700120807050b000a700040801070c8a007005a040801070c0070019041408070b1a70004080705c167007
  | 7, 2, 1 => 0x21042d0807050070004081b070524007000408070c05c800700190408070c690b7001904080741050b700830408070c050070004590822070c0070004c70807050b007002104020807050070019140807050b1e700040807050bc6007001904080c0b0f1a700040e0c050b0f00700040314070b2b0070008070c058a1e007005a08070c051e007
  | 7, 2, 2 => 0x19080c050b0f1e70019040822070c05700190408070c840b70004070c050bcb0070014a80807050b007000408050b0f240070004080c050bca0070004031401050b007001908070c0b2b1e70019081b070c051e7000408074f5f0b00700040748050b430070019040807050b6770004080765690b007000408070c15c9007000408070b2b24007
  | 7, 2, 3 => 0x28120807050b00700350408070c0b0070019040e070c050b700042201070c43007002104070c43001a7000408070529001d7000408070c0b00cc700047408070c15007000414020807050070021040807650500700040807465f0b007000408075c0554007002104080729001a70008070c7d0b1e0070019210408073d057000408074f0b2b007
  | 7, 2, 4 => 0xb60408070c0500700cecd08070c050b700040807480b001a70021080705291e00700210401070c43007001904031407050b70004070c0543001d70004080746050034700214908070c050a700040746150543007
  | 8, 0, 0 => 0x801070c050b1e00800041408070c0b001a80000040807400c15007005804140807050b00800040807860c050b008005804080746050b00800cf040801070c0b008000004080c0b2b0f0070000080748050b1e007002808070c050b1e008000004081b070c2b007000408070c3f050b0080004c0140807050b008000408070c050bae0080000041408050b0f0070021045908070c05008
  | 8, 0, 1 => 0x1904081b070c05700210408070c051e008001408070c050b1e008005804080c050b0f008000408070c050b00c3800001904140807050b7000408070c050bd1008005804081b070c0500800b0210408070c050080019490408070c050b800000408070c058a00700005a0408070c0500700046008070c050b00800350408070c050b008000408070c050bd000800001904080746050b7
  | 8, 0, 2 => 0x21046f08070c0500800d7190408070c050b8000408070c050bd6008001904cd08070c050b80058045908070c0b00800210408070c05001d8000408d2070c0b2b00800d3040807050b290080035190408070c0b008000459080746050b00800d50408070c050b00800001904080c050b0f7000408070cd4050b00800d30408070c150500800041408d207050b0080000190408070c0b2b7
  | 8, 0, 3 => 0x4080748050b0070019040807050b29008000408070c050b24008000408070c050bd800800002104070c0543007000407400c050b4300800190408070c1505008004a210408070c05008000459080c050b0f0080021040807380c0500800002104080705290070019580408070c050b80004140807050b006d800ce0408070c050b00800040807380c840b008000459081b070c05008
  | 8, 0, 4 => 0x19045908070c050b800040807d90c050b00800cf0408070c050b00800d3040801070c0b00800b00408070c0b2b0080004140807050b1e008000408070c050b91008005a190408070c0500800190408d2070c050b8001904070c050b4300800d30408070c0b001a800210408070c05000a800210408070c055400800b104140807050b0080004080746050b1e00800b004140807050b008
  | 8, 0, 5 => 0xdd0408070c050b00800dc0408070c050b00800046f080746050b00800490408070c15050080021040308070c05008000021040801070c00700000408070c05001d70004080c050b0f1e0080000040807461505007000004082201070c00700d308070c050b1e00800db0408070c050b0080000210408070c001a7000408070c0b2b1e0080004081b070c051e008000408070c050bda008
  | 8, 0, 6 => 0x46f081b070c050080028210408070c05008004904070c050b4300800004a0408070c05007000414080738050b008000408070c050b005b80019040801070c0b0080000040746050b4300700000408070c0b4700700002108070c051e0070049040807050b29008000807400c050b1e008000408d2070c4d0b00800190408070c0b001a800210408070cde050080000041408071505007
  | 8, 0, 7 => 0x190408070c050b1e8000035190408070c0b700e10408070c050b00800620408070c050b008000408e001070c0b00800040807380c0b2b00800046f080c050b0f008000408070c050bc9008001908070c050b1e0080004080746050b000a8000408070c050bdf00800000408070b2b2900700000408070c0b004e70019b00408070c050b8000004080c15050f00700046f08070c0b2b008
  | 8, 0, 8 => 0x40818070c0b00700047408070c050b0080000040308010c0b007000408070c0b2b000a80004081b070c05000a80000040807460b001a70000045908070c15007000408070c050b130080008070c050b1e00ad80021040801070c050080000040c050b0f430070004140807050b000a800000408070c0554007000004070c0b2b43007000408070ce2050b0080000041b070c0543007
  | 8, 0, 9 => 0x4908070c050b1e008000408070c050b00998000019040807050b297000004081b070c001a70000080746050b1e0070019046f08070c050b8005804070c050b43008000004140801070b0070004080746de050b0080049040801070c0b0080021041408070c050080000190408070c150570000041408070b001a70058040807050b290080004080c050b0f000a800490408070c0b001a8
  | 8, 0, 10 => 0x81b070c051e0070008e5070c050b1e0080000040807050b670070004081b070cde0500800040807e40c050b00800005a190408070c05700001904070c050b4370035190408070c050b800040308070c0b2b0080000140807050b1e007000004080c0b0f001a7000408070c05e30b0080004140807de050b008000408d2070c15050080019040807380c050b800280403080c050b008
  | 8, 0, 11 => 0xd5190408070c050b800040817070c050b0080004e708070c050b00800280408070c0b2b0080004590807050b290080000210408073d050070000080c050b0f1e00700040308010c050b0080004d2070c050b430080000040822070c0500700190408070c050b0a80004080cde050b0f00800e6210408070c050080004140807050b24008000008070c0b2b1e007002804140807050b008
  | 8, 0, 12 => 0xe90408070c050b008002e280408070c0500800b00408070c150500800d30408070c690b0080019040308070c050b8000019040801070c0b7005808070c050b1e008000004031407050b007000408074038050b008000408070c050be80080000190408070c0b1a70049046f08070c050b800040807570c050b00800041208070c050b008000414080107050b0080058040801070c0b008
  | 8, 0, 13 => 0x19280408070c050b800b004070c050b4300800d3210408070c0500800490408070c050b0a800041408070c0b2b008002e210408070c05008000408070c15051e00800001908070c050b1e7000408e0070c050b00800ea210408070c05008000408070c050b00ad8004908070c050b000a800190408070cde050b80000040807050b2400700ce190408070c050b8000408d2070c0b001a8
  | 8, 0, 14 => 0x408e5070c050b00800db190408070c050b800040807380c15050080004082c070c050b008000004080715052900700046f08070c15050080019040801070c050b8000408070c050beb008005908070c050b1e00800af210408070c050080021040807400c05008000807480c050b1e0080004070c050b431e0080004590801070c0b0080008d2070c050b1e00800040807050b291e008
  | 8, 0, 15 => 0x408070c1505000a80004cd08070c050b00800000407050b2943007004a580408070c05008000408070c0b1e001a80004c008070c050b0080019041408070c050b800000408070c050034700284908070c050b008000004070c150543007000474140807050b00800ec08070c050b1e00800b00408070c0b001a800046f0807050b290080019210408070c05008004a0408070c1505008
  | 8, 1, 0 => 0xd304081b070c0500800046f08070c7d0b0080000210408074605007000408070c058a000a8000408070c050b00ee80004070c050b43000a800048108070c050b00800ed0408070c050b0080000042d0807050b00700002e0408070c0500700040807050b29000a800d70408070c050b00800d304080746050b00800b008070c050b1e00800040801070c0b1e008000407380c050b43008
  | 8, 1, 1 => 0x40807380c0b001a800046f0801070c0b008000021041408070500700d304080c050b0f008000414080740050b0080008070c3f050b1e0080004080748050b1e00800000408070b29001a70058040807400c0b0080008070c050bae1e00800040308070c15050080021490408070c05008000408070cef15050080000040801070c1500700046f08070c0b001a800d30408070c0b2b008
  | 8, 1, 2 => 0x280408070c150500800000807050b291e00700000401070c0b430070004600801070c0b00800040807de050b29008006f08070c050b1e00800f00408070c050b00800004908070c050b0a70000210408070c2b007000414120807050b0080049040e070c050b008000408070c050b00378000004070c0b43001a7000008070c15051e007001904080746050b00800043b08070c050b008
  | 8, 1, 3 => 0x2804070c050b43008000408070c050b00f18001904080c050b0f008040308070c050b000a900190408070c0b2b00800040801070c0b000a8001904081b070c050080000070c050b431e00700040822070c15050080004070cde050b43008005804080741050b008000408070c0b000a1a8000807380c050b1e00800040807480c050b00800002104080c050f007001904140807050b008
  | 8, 1, 4 => 0x41408070c1505008000019210408070c0570019040807400c050b800040807f30c15050080004036f070c050b008004904080746050b00800040308070c0b001a8000004120807050b0070004f2140807050b0080058210408070c0500800d304080765050b0080004ec08070c050b0080008070c050b1e000a8000408070c050b006d80019d30408070c050b800490408074f050b008
  | 8, 1, 5 => 0x280408070c0b001a800000408070c054b00700210408d2070c050080000350408070c0b007000308070c050b1e0080000040807460b2b00700000801070c0b1e0070004f408070c050b00800490408070c5f0b00800040801070cde0b00800000403081b0c05007004904140807050b00800b10408070c050b008000008070c0b1e001a7004904080d0c050b008000401070c050b43008
  | 8, 1, 6 => 0x4904080c050b0f0080000041408070b2b00700f50408070c050b00800000414081b070500700000408070c0b001c70008070cde050b1e00800490408070c0b2b008004904081b070c05008
  | 9, 0, 0 => 0x40807400c050b008d30408070c050b008041408070c050b008040801070c050b008280408070c050b0080008070c050b1e0070408070cde050b008040308070c050b00800040801070c0b007000408070c0b001a70408070c050b000a80004070c050b43007040807380c050b00800040807050b29007046f08070c050b008000408070c1505007
  | 9, 0, 1 => 0x408070c050b1e008b00408070c050b008045908070c050b0080408d2070c050b00800190408070c050b7580408070c050b0080004080c050b0f007000408070c0b2b0070004081b070c050070004140807050b007490408070c050b0080004080746050b007190408070c050b00800210408070c05007
  | 10, 0, 0 => 0x408070c050b007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 44
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff00003fffc000fff0000e3800000fff03ffff366ff00000fc1f8fc0fc0f3c3c3c78f0cff0000000fffffffc000000000000ff00000fff00003ffffffffff0000e3800000fff033333366cc00000fc1f8ffffc0f3ffffc78ffffffffffff000000000000000000
  | 0, 1 => 0xfffffffff000ffffc0003fff00000ff00000000000000000000000000000000fff00000000000000000f0ffe00000fff03fc03f80ff0f000e39c6e38e38cb3333366ccaff00000000000000000000000000000ff9f8000fff033333366cc000ff0000000000003fffffff000
  | 0, 2 => 0xff0000000fff00003fffc000fff000000000fc0ffff00000000000f000ff9feff8ff8fbf3f3f7efce00ffffe00000fff03fffffffff0ff00fffff000ffffc0000000000000000000000fff0000000000000000fc000fc0fc0f3c3c3c78f0000000000000000003f3f3f7e000
  | 0, 3 => 0xff9f8fc0ffff3f3f3f7efcc00fffffff00000003ffffffffffff00e39c60000000000000000000000fc1f8000000000000000000f000e39c6fffe38cbffff366fff0000fc1f8000000000000000000000000000ffffffffffffffffff0000fc1f8fff00003fffc000fff
  | 0, 4 => 0xfc1f8000fff000000000000ff00e39c6000000000000000000ff00ff9fe000000000000000000ff00001fffff000fc000000000fffff03e07fff000fffffffffffff000ff9fefffff8fbfffff7efffff00e39c6ffffffff3333366cca0000ff9f8000fff033003300cc0
  | 0, 5 => 0xfff03fffc000ff0ff00e39c6ffffffffffff366fff00ff00000000fff03fffffff000ff0000000000000000000000000ffff03e0703f03f0c3c3c3870f300ffffffffffffffc0000000000ff0f001fffff000fc03fc07f00fff0000000fffffffffffc000fff
  | 0, 6 => 0xf0ffff80000000000000000000000e39c6000fff033333366cca0000fc1f8fffffffffffffffffff000ff9fe00000000000000000000ff1c639000fff00ccccc993350000ff800000fff03f3f3f7efc00000fc1f8000fff03c3c3c780000000ff800000fff03f003f00fc0
  | 0, 7 => 0xffffffffc0fc0f3ffffffffff0000ff9fe00000003f3f3f7efce0000e3800000fff033003300cc000000000000000003fffff7e000ffff0000000000003fffffff0000000fc1f8ffffc0f3f3f3f7efce0000fc1f8000fff000000000000fffffffff000fff03fc03f80ff0
  | 0, 8 => 0xffff03e0700003f0c0000387000000000000000fff000000000000ffff1c7fffff000fcccccc9933fff000000000000003ffffffffffff00ffffffffffffc0000000ffff000ff9fee38fffcb3333366cca0000fc000000fff03c003c00f0000f0ffff8fc0ffff3ffc3ff8ffc
  | 0, 9 => 0xf0ffe00000fff000000000000ffff03e070000000000000000000000fc1f8fc000003c3c0000f0cff00ff9feff8ff8fbf3f3f7efce0fff00601007007040c0c081031ff00ff9fefffffffff3f3f7efceffffffffffffffffc000000000000fffffff000fff03ffffffffff
  | 0, 10 => 0xfc0ffff0000000000000ff1c639ffffffffffffffffff0000fc1f8fc0fc0f3ffffffffff00ff1c63900000000ccccc993350000fc1f8ffffffffc3c3c78f0cffff0000003f03f0c3c3c387000f000ff9fefff00003fffc000ffff000e39c6e38fffcb3333366cca
  | 0, 11 => 0xfc1f8fc0fc0f00000000000ff00ff9fefc0fc0f3c3c3c78f0cff0f001fffff000fc000000000000ffffe39000fff03fccff99ff5ff0000000000000000000000000f000e39c6ffffffffffffffffff00fffc1f8fc0fc0f3ffffffff0cff00fc1f8ffffffffc3c3c78f0c
  | 0, 12 => 0xff0000000fff000fc0000000000ff0000000fff00000000000000000f000000000fff03fc03f8000000f0ffe00000fff033003300cc000f0e3800000fff03fc03f80cc000fffffffffffffffffffffffffff00e39c6fffe38cb3333366cca00fffc1f8ffffc0f3ffffffffff
  | 0, 13 => 0xfffffffff00000003fffffff0000000fc1f8ffffffffffffffffff00ffffe000000000000000000000fff00601000007040000081000f000e39c6ffffffffffffffffff0000e01c0fc0fc0f3c3c3c78c08000000000fc0fc0f3c3c3c78000f000e39c6ffffffff3333366cca
  | 0, 14 => 0xff00e39c6000fff033003300cc0f000ff9feffffffffffffffffffff0f00000fff000fc03fc07f00000ffffff8fc0ffff3fffffffffc0000fc1f8ffffffffc3c3c78fffff00ff9fee38e38cb3333366ccaff00ff9fefffffffc0000000000ffff03e0700003f003c003800f0
  | 0, 15 => 0xf000e39c6fffe38cb3333366cca0000fc1f8fc0ffff3c3c3c78f0c0000fc1f800000003c3c3c78000f000e39c6e38fffff3333fffcca00fffffff000fff03ffffffffffffff03e07fff00003fffc000fff00ffffe0000000003fffc000ff000ffe3800000fff03fffffffcc0
  | 1, 0 => 0xff1c639fff00003fffcc99fffff0000000fff00000000000000000ff00601000000000c0c0810310000fc1f8000fc003c003c00f00ff00e39c6ffffffffffffffffffff00e39c6e38fffcb3333366cca000000000fff00000000000000000ff1c6391c71c734ccccc99335
  | 1, 1 => 0xff00ff9fe0000000000000000000000fc1f8fc0fffffc3c3ffff0cf000ff9fe00000000000000000000ffffe07000fff03fc3ff87ff3ff00e39c6e38e38cb3333366ccaff00e39c6e38e38cb3333366ccaff00e39fffffe38ff3333366ccf000000000fff000033333366cca
  | 1, 2 => 0xff00e39c6fc0fc0f30303060c080000fc1f8fc0fc0f30303060c0800fffffff000fff03fc03f80ff0ff00fffffe38fffff3333366cca0fff00601000000000000000000f000e39c6ffffffff3333366fff00000000000000003ffffffffff0000fc1f800000003c3c3c78f0c
  | 1, 3 => 0xff00001f8fff000fc03c007800c0000fc1f8ffffc0f3c3c3c78f0c0000fc000000fff03c3c3c78f00ff00e39c6fff000033330000ccaffff03e0703f000003c3c0000f300fffffff000fff03fc03fffff000ff00000000000000000000000ffff03e07000000003c3c387000
  | 1, 4 => 0xff0000000fff000fc0000000000ff00e39c6fffe38cbffff366fff00f0fffff000fff03fc03f80fffff00e39c6ff8ff8fb3333366cca00ff0000000000003ffffffffff00fffc7f9fc0fc0f3cfcfcf9f3d00ffffe00000fff03fc03f80ff000f0ffe00000ffffffc03fffff0
  | 1, 5 => 0xfffffffffffffffff3333366ccafffffffff00000003ffffffffff00fffffff000000000000000000ff00ffffffff000fc0000000fff00ff1c63900000000000000000000ff1c639000000000000c99000f000e39c6ff8ffffb3333366ccaff0000000000fff000000000000
  | 1, 6 => 0xf000e39c6e3fe3fcf3f3f3e7cfbff00ff9fefffffffffffff7efff000000000fff00003ffffffffffff00e39c6fff00003fffc000fffffff00000fff000fffffffff0000000fc1f8ffffc0ffc3ffc7ff0fffffffe00fffffffffffffffff0fff0ffe00fffffffffc03f80ff0
  | 1, 7 => 0xffff00000000000000000000000ff00e39c6e38e38cb3333366cca0000ffffffc0fc0f3c3c3c78fff00f0ffe00000fff03ffffffffff000000000fff000fffffc07ffffff00e39c6000000033333366000ff00001c6fff000fc033006600af000fffffe38e38cb3333366fff
  | 1, 8 => 0xffffe00000fff000000000000ffffffffffff000fffffffffffff000e39c6e38e38cbffffffffff000000000000fff03fc03f80ff0ffff00000000000000000000000ffff03e0703f03f0c0000000000ff00e39c6fffe38ff3333366ccafffffffff000fff03fffffffff0
  | 1, 9 => 0xff00fc1f8ffffffffffffc78fffff0000000ffffffffffffffffff000000000fffffffc0000000000ffff03e07000000000000000000ff00ffffffffffffc0000000000fffffffff000ffffc0000000000ff0f0000703f0000c003c007003f000e39c6fffe38ff33ff37fccf
  | 1, 10 => 0xff00000ffffffffffffffffff00ff03e07000000003c3c3870f300f0ffe00ffffffffffffffffffff00fc1f8fc0fc0f3c3c3c78f0cffff00000fffffffffffffff000ffffffffffff00003fffc000fff000f001ff0000000003fc07f00f000000000fffffffc0000000fff
  | 1, 11 => 0x3f03f0c3c3c3870f3ffffffffffc0fc0f3c3c3c78f0cffffffffffffffffffc03f80ff0ffffffffffffffffffffc000fff000000000ffffffffffffffffff0000fffff000000000000000ffffff0ffe00000fff03fc03f80ff0000000000fff000fc03fc07f00f
  | 1, 12 => 0xffffffffffc0fc0f3ffffffff0cffffe39c6fffffffffffffffcca00ffffffffff00003ffffffffffffffffffffc0ffff3ffc3ff8ffcff0000000fc0fc0f00000000000ff0000000000fff000000000000fffffc1f8ffffffffffffffff0cfffffffffffffc0f3ffffc78fff
  | 1, 13 => 0xfffffffffff8ff8fbf3f3f7efcefff0ffe00000000000000000000ffffffffffffffffffffffff00000fffffff00000003ffffffffff000000000000ffffc0003fff000fff0fffc6ffffffffff33fe6ffaffff00000ffffffffffffffffff00fffffff000000000003fff000
  | 1, 14 => 0xfffffffffffffffffc3c3c78f0cffffffffffff00003fffffffffff0f0ffffeff8ffffbfff3ffeffe00ffffe00ffffff03ffffffffffff00fc1f8000000000000000000fff0ffff8ffffffffffc3ff8ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x444424a4bfff24903fffc000fffaaddf7e846dbfff5fffff7efff01122fc1f8fc0fc0f3c3c3c78f0cff8892520fffffffd55555ab550ccff6dadffff6db5fffffffffffaa99f3c846dbfff5f77777efdd05566fcbfbffffc9f3ffffc78ffffffffffff924924a2aaaaa54aaf
  | 0, 1 => 0xbbbbdb5b4000db6fc0003fff00088ff490944924925ffffffff000444424a4bfff24903fffc000fff22f0ffe00249fff03fc03f80ff0f011e39c6e38e38cb3333366ccaff8892520924924a00000000000bbbbffdfcfdbffffff7f7ffffdc88ff490944924925ffffffff000
  | 0, 2 => 0xffccb6f6bfffb6da3fffc000fffbb8892520fdbffffd55555ab550f133ff9feff8ff8fbf3f3f7efceaaffffe946dbfff5ffffffffff0330092520000924a00000000000aa88924006dbfff5d55555ab5501122fc1b0fc0fc0f3c3c3c78f0088bb490944924925ff7f7fff000
  | 0, 3 => 0xbbbbffdfcfdbffffff7f7ffffdc00776dadf00000002aaaaa54aafff99f3de6924924a2222224488a5566fcbfb924900a2aaaa850aaff455e7bcffffe79cbffff366fff1122fc1f8900900a28282850a0c0000000006db6db5d55555ab5505566fcbfbfffb49a3fffe850fff
  | 0, 4 => 0x33a2fe5f8b49fffa3d683dd0f5cffddf7fef924924a2aaaa244aaffffffffff924924a2aaaaa54aaf55000016b924000a0000000000fcc5d01a074b60005c297c22f0a3f577ffbfffffff9fbfffff7efffff99f3de6ffffffff77777efdda33b2ffdf8b49fffa3f683fd0fdc
  | 0, 5 => 0xaaccb6e006dbfff5ffffd5abff0ffddf7fefffffffffffff7effffaaffdb4946dbfff5ffffffff550ff8892520db6db6fd55555ab000eedd03e0703f03f0c3c3c3870f300776dadf6db6db5fffffffffffdd0f001ffdb6000fc03fc07f00fffccb6f6bfffffffffffd5abfff
  | 0, 6 => 0x33f2ffff8900924a2aa82a50aac2291f3cc6249fff0376237c4dda1122fc1f8fdbfdbffd7d7dfbf5cf133ff9fe920920a2a2a2a54a8e22e69e619249fff01dc89d90775aabbffc946dbfff5ff7f7ffffd033a2fe5f8fc9ffff3d7c3df8f5c22b0ffc00249fff03f403f80fd0
  | 0, 7 => 0x1177fdbfffc0fc0f3ebebe7cfaf00336d8de00000002a2a2a54a8e2290f3c00249fff037403780dd088ff490944924925ffffffff000ffffdb5b4db6db6fffffffff000ddbbfd9feffffdbfff7f7ffffdebbaafe5f8fdbfffffd7d7dfbf5cfffffffffb6dfffa3feabfd4fff
  | 0, 8 => 0xaa99034040000360c0000387000228092400249fff01540158055055660c37b924000a0888881022fff8892520924924a000000000007700b6f6bb6db6da00000000ffff3b3ffdfef79fffebf7b3ff6fde22a0fe400249fff03d403d80f5033f2ffff8fc9ffff3ffc3ff8ffc
  | 0, 9 => 0x22f0ffe00249fff03fc03f80ff0eedd03e070240240028282040a31122fc1f8fc0b40a3c3c2850f0cffbbffdfeffcffcfbf3f3f7efce0ecc00601007007040c0c081031ffbbffdfefffffffff7f7ffffdefffffffffffffffffffffffffff22f7ffedf249fff03feabfd4fff
  | 0, 10 => 0x338092520fc9ffff155415a855000660c2196db6db5ddddddbb7751122fc1f8fc0fc0f3c3c3c78f0c00660c2190000000088888102251122fc1f8fdbfdbffd7d7dfbf5ceedd0340403f03f0c3c3c387050f577ffbfffffb69a3fffea54ffffa99f3dc6efbfffdf77777efdda
  | 0, 11 => 0x1122fc1f8fc0fc0f3c3c3c78f0cffbbffdfefe4fe4f3e3e3e7cf8edd0f001ffdb6000fc03fc07f00f22f6ffe19249fff03fc8bf90ff5ffccb6f6b924924a2aaa8000aaff011e39c6efbefbdf77777efdda99fffd1fcfd2fd2ffffffffff0cffaafe5f8ffffffffd7d7dfbf5c
  | 0, 12 => 0xdd0800120db6000fc015402b000ff8892520fffffffd55555ab55022f0db400249fff03fc03f8055022f0ffe00249fff03fc03f80ff022f0fbc00249fff03fc03f80dd000776dadf6db6db5fffffffffffff99f3de6ffff7deb7777366ddaddfffdbffffffdbffffffffffff
  | 0, 13 => 0xfffffffffdb6db6fffffffffaaf5566fcbfbffffdbffffffdfbfffaaffffe9400092402aaaaa54aa00a8800400000006040000081000f455e7bcffffefbdfffff7effff1122f81f0fc0fc0f3c3c3c78d081122d81b0fc0fc0f3c3c3c78500f011e39c6efbefbdf77777efdda
  | 0, 14 => 0xff99f3de6b6dfffa376237c4ddaf133ff9feffbffbfff7f7ffffdedd0f001b4db6000fc03fc07f000bbffffffcfdbffffffffffffffc1122fc1f8fc9fc9f3c3c3c78f5cffbbffdfef3cf3cebb3b3b76eceffbbffdfefffffffff7f7ffffdeeedd03e0702d03f003c283840f3
  | 0, 15 => 0xfc99e39c6fffefbdf77777efddabbaafe5f8fdbfffffd7d7dfbf5c1122fc1f8d80d80f3c3c3c78a0cf011e39c6e38ebadf33337efccaaaffffedf6dbfff5fffffffffffeedd27e4ffff26d03fffc204fffaaffffe946dbb6d03fffea54ff0aafffbc946dbfff5ffffffffdd0
  | 1, 0 => 0x44662ca5bfff24903fffc810fffff8892520fffb6da155540005500044002010000000008080000211122fc1f8b40fc0a3c283c50f0cff99f3de6ffffffff77777efddaff99f3de6f7dfffeb77337e6ddacc8800000fff6db5d55555ab55000660c2190c30c314ccccc99335
  | 1, 1 => 0xffbbffdfe924924a2a2a2a54a8e1122fc1f8fc0fd2ffc3c3dfbf0cf577ffbff924920a2aaaaa54aaf22f5ffe07249fff03fc2bf84ff3ffddf7feff3cf3cebbbbb366eefff99f3de6f3cf3ceb3333366ccaf511e39eff3ce38eb3333366ccfcc99618c6fff6db5f77777efdda
  | 1, 2 => 0xff99f3de6fe4fe4f3636366cd8a1122fc1f8fc0fc0f3c3c3c78f0c22f7ffedf249fff03feabfd4ffff311f3de6e38f3ceb3333366cca0ecc00601004004000808000021f011e39c6e79e79cb3333366dda0000000000000000000000000001122fc1f8900900a28282850a0c
  | 1, 3 => 0xdd0a001f8db6000fc03d407b00cddaafc1f8ffffdbffd7d7dfbf5caaaafe4906dbfff5fd7d7dfbf50ff99f3de6fffb6da37776244ddaeedd03e0703f02d003c3c2040f322f3ffe94249fff03fc03fd4ff0ccff6dadf92400002aaaaa54aafeedd03e070360360c3c3c3870a3
  | 1, 4 => 0x550000120924000a00000000000ffddf7fefffff7debffff366fff22f0ffe4b249fff03fc03f80fffff99f3de6ffcffcfb737376edca88ff490944924925ffffffff0001166fc3f9fc0fc0f3cbcbc78f2deeffffedfb6dfff03feabfd4fff22f0ffe00249fff5ffc03fabff0
  | 1, 5 => 0xffffffffffffffffffffffffffffffffffff924924a2aaaaa54aaf00776dadf00000002aaaaa54aaf550024b6b924000a00000000aaf00660c219000000008888810225002208010000000000000810000f391f3de6ff9ffffb77737eeddaff8892520fffffffd55555ab550
  | 1, 6 => 0xf011e39c6e3be3bcf37373e7cdafffffffffffffffffffffffffff444424a4bfff24903fffc000fffffddf7feffffb6da3fffe244fffddff491b4db6492fffffffff0001122fc1f8fd2fc0ffc3d7c7bf0cfffffffb4fffffffffffffffff0fff8fff20fffffffffd57fabff0
  | 1, 7 => 0xfffffffff924924a2aaaaa54aafff99f3de6fbefbeff77777efcca1122fcbfbfc0fc0f3c3c3c78faf22f0ffe00249fff03fc03f80ff0444424a4bfff2495ffffc02bfffff99f3de6db6db6ff77777ef88add09001e6db6000fc037406f00af011e7bcfe38e38cb3333366eef
  | 1, 8 => 0xaaffffe946dbfff5ffffffffff055776dbff924000a2aaaaa54aaff011e39c6e38e38cb3333366cca228092400249fff015401580550ffffdb5b4924924a2aaaaa54000eedd03e0703f03f0c3c3c3870f3fd19e39e6fbee38ff337736fccafffffffffffffffffffffffffff
  | 1, 9 => 0xffeefeffbffffffffffffdfbfffff8892520fffffffd55555ab5500000000006db6db5d55555ab550aa99034040000240000002040007700b6f6bb6db6da00000000fffbbbbdb5b4000db6fc0003fff000cc0d000070360000c003c007003f011e39c6ebae38df337736fcca
  | 1, 10 => 0x88ff490946db6db5ffffffff550005501a070000000028282040a322f0ffe006dbfff5ffd57fabff0ffaafe5f8fe4fe4f3c3c3c78f0cffffdb5b4fffffffffffffff550ffffffffffffb6da3fffea54fff0007000df0000000002a805400f000000000249249000000000550
  | 1, 11 => 0x1b01b0c1414183050ffffffffffe4fe4f3ebebe7cfafffffffffffffffffffffffffffffffffffffffffffffffffffffff444424a4bfff6db5ffffd5abfff000024a4b000000000000000aaffff8fff20b6dfffa3fc03f80ff00000000004920005c015402b000
  | 1, 12 => 0xfffffffffff6ff6ffffffffffaffffffbdf6fffffffffffffffdda44776dadffff24903fffea54fffffffffffffedffff3ffebffcfffff8892520fe4fe4f14141428500ff8892520b6dfffa15401580550ffffff5fcffffffffffffffff5cfffffffffffffedf3ffffe7cfff
  | 1, 13 => 0xfffffffffffcffcfbfbfbf7efeffff8fff20924924a2a802a00aa0fffffffffffffffffffffffffff88ff6dadf4924925ffffffffaaf0000000000004925c00015ab000fff9fffe6ffffffffff77fefffafffffffffffffffffffffffffff003349094000000000002a54000
  | 1, 14 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff3f3ffffeff9ffffbfff3ffeffeeeffffedfffffff5fffffffffffffaafe5f8924924a28282850a0cfffaffff8ffffffffffd7ffbffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 246 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 246 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 246 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 246 then wireAt i else 0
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
  | 5 => 1
  | 6 => 75
  | 7 => 1003
  | 8 => 796
  | 9 => 36
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6cae4da
  | 6, 0 => 0xd48e15f1cb3a8496c9fc4619c968cc95c8f613f3c75165a4b8bdc3abb7e317d5b122341aac7269deabd12954aa37dad8a5c3bba6a57168daa1699c799a639fb990c23d768ffe208c8bc8bc6c8b21ce048a09173485da3223847618a380491ecc7fa5ae597c37a3417b99fd1077612cc2749e2ab5720da31a6e0fe5c86c6130bb6bfbd3276ad703036999740e65cf04025fc939e25c48080056e69fc65231937b51a0e4ed503f77bf4f0994e34ea771444bef95cd459b86784448485a41f0658e402f759b340d56a933ccf4ea2f5c65a029184738284b9b1324f5051114ba7d4614a124131131a3fa0e606b250aa5ed650a1ac72509b6e33a0944bef20755ffb7
  | 6, 1 => 0xfb269130fad055b8fa2136e3f88565f0f3f85725edb1353ceb691b02ea4b2698e4d84ca6db9173f8d58ea666
  | 7, 0 => 0x105fae6e1058ad20103489f20ffd77280fced2420f944e600ee2c0970e150fb00df16a640d9376f60d2eb4f20c51f0e90c5044100c33e2950c1ed5c50bc669320b5267ab0b1f45b30ae790840abee11f0a885b390a8682730a74d4000a7485a10a5fd68b0a57795009e815d909cbe13e09c44ee90975d7d208b4f0a308b11dd40891d3ec0868d31f0854b334076ca8b506be0edb06b831c8067b72fa060dadcc05cdf2340573648d056cba43055d15d705356f3f04bc7839049c212e0488472a046c56c70352193f02c0323a0285c8da022824ec0217f6ea0209405601db182601d9bbc6017d7fcc01520e140126197400faa88400e3454100ddacaa00162e73
  | 7, 1 => 0x1d49169c1cadccc41ca124e21c355ec21c1edb651c1b4f211bf5e1041be02c5f1b8667f21b4ae3291b23afb81b0398801af41d9e1abab8251a4bff821a156fdb1931313f190d62d618cccf8b183977af183573b717e3b2a717e14ca5175e0d31175808f016ebb48e16d2a8051693c1f2166259e6166030cc1626646715c9631715b587c915611b671557faf4152e33751515ef10150872d614a27132145c0fbc143cdd4213b6b8d013b5581413a61972137d159a13675ed813525e141311b13612f79db51297dbf8128b58e212733d5012373fbc12344f22121cc611120d0f3e11f4392611d316a81164664f115b7150110d860010a1038e1099bed0107500de
  | 7, 2 => 0x2e08965c2de1a7bd2d5eedfb2cf997152cc663a72c8e4ecd2be8ddab2bdfc8002bd80c312b7c21eb2b60a86c2b0f830c2a8749b329b903242992dce7296ceded2912a4eb28a985ec289969d02891e9e22856dfbd283e12892839bed8274f281427480c6d274327e326897c5b265d765725c134f625b09a142595279024fefc26245a8f7723f4142323bd7fd6234d7525233bb58922f0cc6722ee679722cef4d622bcc22e22776461222cbc9921f97daf21c1a0cc21b89a8621811b9d21517fac21418647208cfc25202c095d20274475201ce9d31fbbfa2b1f3bfa391f0ebbb21f0d534a1e77574a1e2d3a7e1e0f1c991db1811b1d9922031d8ba0af1d4fe97d
  | 7, 3 => 0x3fea01423f9889103f61959f3e60d2653e5784fc3e14c40d3dff59f23dbe379c3d9eaab13d6d90453d3fcc723c6736603c5936f63c1464d73b869eb03b3bf7503acf206c3acbdbe63a3594ac39e0f84739d503af398ac868395d73d2393e297538ed7a2d3804dfb937ffac033770dabd37535db6373dbb2137246ae436633b5d3652973f35d2ac5934f5a8ff34e5111d34c7b03434905ba9347ab70e3407c4b833c743073382ae1f333fb7c933153461328d535f326242f332607e9c325fc72431e4767f312906ef311bc6c130ea050630e893b330c1874830be6335301b4dee300cc5472fbed9f72f996bda2f3605002f30353c2ee83a8a2e2d98992e17c79a
  | 7, 4 => 0x50216f3b4ff0fb434fcd1ab84f3155844f3059a84edfaee24edf82264ea8df604e6491014e04f6154deb255e4dac8f334d849ff84d5727714d4045134d3882744d00fea84cdeec904c2b5daf4beb223d4bda97b44bc4016c4b94d3bc4b4b224f4af7ca634ad8304c4a6df7934a50ca294a2d75e2495da13b494dc8ea493f1e6c487a7262480d3d3747bb4e75479b1e8f477d641f476700174763d5124640fdbc46007c0b45d30e8d45c7f056458999a045553f88453a48094536b55c44b7a228449cab7f446036eb4444f1a244376a154417dafc43c02be1435f33b64316f3cd42bf322f4255a6e041d1236f41c1ca594128b85840bd809d4086ee64405a00c3
  | 7, 5 => 0x6412c20e63e0daa363c01e07636e1bed62e8142262e3bf6262d9b3b162ccf2c461282ace610e0eaf5fe5c8375f8e52905f57bf115ef28c9d5eeead255e2af37d5e0501665ddd122b5dd693af5d89450c5d2738d75d01ad505c6f06355c19f3645bd7019d5bc1c96e5a6a83db5a3f1ea55a25d20559fde2ca59ed4b47595a8fb558d2377058a719bf587c401157ef206b57973c49571f670657070c4f56fa0d4956b5173b56996fef567d76b85600458e55ef0f1855e5f96d55d2529655cf12405463fdb55442c47554101a5e5402e19b53fe502253da855c53da5f275392541d5339be94528fa1ef51f71521511a28bf50ffbcde50e9c05a505c8c79504dfd11
  | 7, 6 => 0x76b425d47567283f7501708f748ce2ca7440baca74371f617431651f73fcdb2e73a42e1673a2ad4573405c567318b350731551ac72fb49e772e1d64372b157127278fd167263c3e372312b0471e3825271809d01716e1d207168e6707165625d710157bd70f9077f70abd6ca706c88ad703e3a6a6fdf32616f73b4f66f6568216f18b6bf6e28c1f46de78ef06da1d0876d5cf94d6d33b51a6c35f3ef6c0ff19b6bf1dd566be9d66b6b7f01cc6b5e63d26b35032c6b141f176b0090816af5956d6af45aa569fc76466884795d6807888b67f8662167ed2e82679e92206770f1946755fac267506bad66b5d12165a152eb64ab6bb2648a54eb6482279c642f99e0
  | 7, 7 => 0x878ee1848746381b86cf900d86a4b7d6867a87588654e1e884e3728f84da021e84b54a5f848f91948438a64b8422344c83f258eb837e504a82a29636828287ca82649a208255a15a820bd9fa81d3c32f8191f8fd8159c9f080e6c36080b868b780b06233806297bd80564e058055fccb800a23d07fa386e27f34ac6f7f16c98d7edf79a77eb5a29b7e7520ea7e69d7817e36f1407e1303e07e0913087d870b357d6c15fc7d31c4957d2cd0197d13eaf27cff4c067caee35a7c8e66227c8018a97b4e07a07b2246947a6cb7da79fe75a079a807f8798cf91f79368b1578b9629278af36c1789757187825b272776d562d7759e183772f27b177210dc977189268
  | 7, 8 => 0x9749778096e4dc7b969a32f49699d7ee9672941d95c4792d95981966957cf3de9574a010956579cb9412708293aa900793921dff9329b46892ce3a7a927c3e889254013c923e8a8f91e6ba4f919a97cf9181ceca9162ab09911ba78c9113a2ba9110daea90faa97290f3924a908c724c9063591e8fd09c778f967dc68f9127d28f58542e8f4736618f0e14ce8f0d1f5a8eec82708ee547f88ec5d16a8e9086588e756af48dbefc988d31ab898d2c73ce8d289ce68ce6217b8ccb32d88c7d96658c2d8d838bffee198bb8ea5b8b4ea12b8b4205528aa9e6148a6c67b38a36db318a24f0fc89a81592895afd8989187f7188c2a1f088b31da28867a2bc87ef607b
  | 7, 9 => 0xa681b707a640357ba637c91aa61fc95ea5b7b460a55672b6a4d3afe8a4cb275da4beb52fa4b5778ca46ae2b5a452839da416d481a3d1e73ea3b43106a2d4b0bba2c5ab50a25e975fa1ff4b3ca1d88848a1805d3ea17419bfa14e09a6a0fd57dfa073543ca00a0aa49fe99a059fdc34809fd19a899f73db939f31683c9f0c4dd99f07a1fc9ef5815a9e883d0a9e5a14da9e522e459e176ecb9df97a719dbfc3e49d8d93ed9d46d0fb9d16fe069cd608989cbc98229ca3790a9c952b279c115c8e9bd8e9f99b86401d9ad328379a8e5a319a7afd2d9a757b5a9a552cae9a4040769a383f6a99d39a8b99ae648c993a63059907b8ee985a6d1697e462b797acbdb1
  | 7, 10 => 0xb754e947b745e89db739b4d9b6c80653b6a008e4b6783b91b653d341b653c9a5b5c9bb84b50de9bfb40ce2ddb3dd09e5b398956eb354735fb34acaf8b2e6f780b2df2d80b2b73e45b1d6f7a8b12d927fb0eb5c7fb0b4eef6b0a12eb9b0560262afa095e0af104157aecd5a69ae737b25ae5f719faddf12e9adcaebecadadf519ad5428b2ad4d2290ac9d4b7eac9b84a2ac5bd2c7ac4d9952ac393ab1abab333baba21d90ab739c09ab5b4bf6ab3111f6aafffa6caae34780aabf6592aa1d5a1caa06d6bfa9adeff5a93de178a8e27163a8ba78a9a8b2df49a865ba7da84df81ca833fadca8218ab3a7d50aeba7d15241a71f529ca6f2a527a6d67604a6b6a45c
  | 7, 11 => 0xc5c05a0ac57678aac5186684c4d5dc71c49e94e4c465a25dc44cc87bc42072cbc3f5bf72c3e9993ec366cb83c2cd0c77c2935150c28f7a3bc28f3b66c25b691bc227ec9fc207bf66c1ae50e5c1a5fa8ec18604b2c1816788c11c134cc0f7b388c0ad224fc04b1454c047c27ec03691f8bfcc71d9bf40bc43bf0d2c90becbed58be6838b1bdbbc94abdb777b3bda6d551bd816734bd67066dbcd10156bc9c0c5fbc85fc39bc85e13cbc819999bc59c526bc1030f8bb710f51bb0ccadcbae0d912bace1b3bba9ef381ba307dcfba2541ddba181eb7b9b17a84b9042b79b89a4bd5b88be143b87796e4b8590262b7c2403cb78e6097b777c4cfb75b6273b7599c14
  | 7, 12 => 0xd4b3a06fd4ae4d3fd49d8724d48e1c56d47ddfc6d46a395dd43b4710d42cda16d3cffe8dd3c5372bd3bf3db6d31eb0b6d2f411f7d27663d3d168923cd10a9143d0f9b3c2d0a00e0cd0808f85d0463fbbd02833bad01e5080d008803ecfcce651cfb91ec9cef2af38ce85770ace7c4248ce529c19ce500fd2ce4969fcce26e691ce143b7dcdf784aecdd1fc9ccd679067cd3d5fe9cc8bc1fbcc5bda13cc3dd6abcc2a1858cc15e770cc057ca9cb9fec7aca8a5dd7ca4f4871ca413250c9e741a6c9b8ff51c96dabebc945605bc91f10f5c8b17495c793c55ac7701672c6db6c58c6bc353dc6adc326c6ac3bd8c6a56de4c661a852c65ac91bc62e0a1fc61e73d1
  | 7, 13 => 0xe68b35a1e6422b07e603d098e5eb0704e5d3c32de512fc49e4d7559fe4b8cef4e49b3e57e485ba91e44caa7be3e840e8e3e5fccbe3d9d697e3b596d1e3988f19e329c42fe2e25028e27f78bfe24ac5d2e18bb99ce164da7ce119059ee0f8803fe0dbc101e0c3e70de08bd51de02ea024e01c9ac7dfc005fcdf591b06dea88205de096a95ddbba01fdda7b50cdd1950dedcc77d80dc71d6f2dc185a64dbef145fdb57c61adb3a502fdb126aabdae8fa02da7d8061da053328d9ec8cf9d9c529f5d9a9e3e8d969bdaed94154fbd8c02ba6d8b3a6c1d893e048d7d4e6b9d7bdf7b7d79fc674d74b9fccd72631afd723b091d6fde017d6867c52d6540063d633f60a
  | 7, 14 => 0xf6d0cfe9f6cd4f05f6bee892f6be1b59f6a6a6fdf6819ca5f66c47fbf64e45d9f6331220f5ef83e5f5ef30d3f54e4889f53df61cf4f981c9f4c3c61ff494a606f49329d8f48dc47df46e1d1ff3cf99bdf3139860f2f19ae5f2c866d9f27f3024f26e0bccf264f621f2350efcf1ee5b8bf1b034b2f0eb88a8f0cda741effe0a6fefa41107ef102628eefdf988eecfa477eecbb1d5ee9f484bee763e2eee5ea42fedc161b4ed0991efecd6a87feca9b022ec9982bdec622596ec4c176ceb8e4cddeb5b6847eac73b67eab87239e9f30323e9dfdecfe9764113e95de944e9000c28e899e03fe87895c6e7911db5e776c717e6dac0d9e6d02b6de6af0601e6ac7296
  | 7, 15 => 0xffefecafffdf9f6affc23aeeff9e5649ff68985bff49b02fff3fcb85ff002d24fee102d9fe50ae50fdacc1effd8d0b63fd3cf676fd3b8b21fcef2995fcead502fc72c2dbfc5a1117fc5978d2fc10bd4efc09642efbdb7062fbccd141fbc2f2d8fba17b77fb5e3d05fb44f4a7fb1b8d44fb03e045faffe4f4faf72a31faa06856f9fde3c6f9ceb346f9450ecff91d257df85763bff84907b6f7efff24f7af1987f7aedcd5f766e720f6fb7735
  | 8, 0 => 0x10fb98ac1088948f1046f5440fd78a7a0f3fa5900f3ad1d20f0eb80d0f011b9a0e6e27760e0815b50dc84fe20d35e4690c995b070c773f860c6a0e1c0c6477820c5d09e50c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a4627ff0a1fa6d6092d7b59091c8009089092cb084ce4640833f081082f42f20816e3da07db97c8077fc41e074f518406f8520306e1b524069910f8068a02260636a78e05dedabf05c70dc8053879fc04f8aa7204d92638048b09aa0449746d0437229603c5ab7203adfa42033360f9031a46c502c61e3b02b2e7c0029f3d0301dbcf080163536b0151f42a011ae94c00ddf2a3009a68d500274461
  | 8, 1 => 0x265163082629e4ba254a64ef24ebbc0224b741472406283b23d66c0123ba19b02337f35b22cbe4a522a83ace224ab5592227758f22081eaf21f21be5209f67771fbbfa2b1f6c42e51f598dcd1f233dd11e9031351e4a28f41e4504de1e1f0c7f1dedaf2f1de9b2d51d6cc1251c92f1f71c726da01c4f9d401c21cf931bff427b1b7a5e6c1b23c1681afe2ed51a3c9bce19cec22118f6971718d249fc188bc8eb183573b7182316f117beeb921795e8971783eafc168f19c11674c53815ecdf7b15d1728715c9f8f4152eeb8e1526407d143b447a13d5d6711398ef5013741cbf1363b45d13172ba712afea60127e084312621fea1212504611f56dd811aa665d
  | 8, 2 => 0x3b6203c23ac240543ab903833a5d6d8d3a3de66b394fb8b438bf93663828b64037839df3375cae6736703f8936650291360b263135758c3a353ad8eb352bb7c4351f4ba5351f28e73517af4534fd8f9434f24128348ca959340a2dc333fa8a6f3380ffa73338a5e132a3cb5932624d2e326090e231604e143157935130f8a768307e3de22f6adf782efde7d02efb36e42ee480802e8161812e5ad0f42e33970b2dc2dfc42d85324f2c75d4d22c54b4db2b7606152b6276682adb030f2a709c152a4383fa2a134ad929c14690299e18fb2946da27292cd5a028f77bf628e43b1e28c93b4a28c111d32835eea327dc96a027b71d74277001772739bf7127335ae8
  | 8, 3 => 0x4ee79c974eaf31d84e456e254ddd2f934d4d1ae64d1f0d0a4ceeee9e4c976bcf4c197ce34beff0934bc1e32f4b8bd0864b1a6c944a80849f4a558d764982a83a48f21333488161e448812873487a726248729a8748262bfc47b97a1f47aa86504732c7a14719203d4674aa7a460f732745c4a49d455186bb454ab35b451cc42c451304ac44cc331244bce07c44a1f912446b0d1e44542e9c42f46acb41cdcf1041bedf3841a5e610416d3a7641579f7d41270551411db98440fbaa5140c24e1740bb7374404f1c0b404bf1993f565a033f3c68383ef803273e95daab3e5686343d79f0be3d64d1663d5b38783d4653de3d421e443cc69ad73bef7fd43b772aa2
  | 8, 4 => 0x63e0daa3632f3cb5632cf89862e4a82462e1516562af06496256236e623d59bb61ef8f4561ba2ea661aab76f615cecf9611f4c955fe8db155fdbcaf95f41db0e5f0070025ec4e5225e46c38d5e2929975d9313835d2be6265ce185ba5ccd19515bf1e6dd5bbbe13e5b79572b5b642e405b5f44915abc8ed05ab1743c5a659f51599a7f1259140b1a57fb0ff15709eed657071c3856d70d6f56cab36256b3b5c6566fec9355c416e955802c59551bf51d54faa4b654acda40547a381d5464510053f2a6e153e616ec536d36bc52d9dbb35288adbf528823fa5259d3f651fdb13b51e8ca485169f3c25148bef550d3f88950bb99714f67b15a4f47666b4f3dc68f
  | 8, 5 => 0x781b5a2d777bd8b3775fe21d7703944876f5200b769239d87610422375a338447579939175091c44744b2fc67433b9e77432ac4a74202eff73ff13d173f2d57473c806ee731551ac72b23c17726882b6723112c271e3484c712eded3709f29e0709007b36ff842d26fefbffa6fe334a96fdfd4706e9f6f316e6019a66def1a866dd143dd6dc9ac696cf77b1d6ce1db266ccba2d86c7230226c3fb0cc6c2af9786be59fe46b6945db69f7689d69f4777369a020e9698745fb68f2e2c1687be4eb686b79bd6845dcd767c38335679d2e7c670c27f966e9ba75668492776673a3f366337e2b65cf86ba65ac0cb865a9e554658d4dec650d018564ea79b1640b0b21
  | 8, 6 => 0x887fc317887d9a7e878f7c00874219ae873e4523873abcfc86ae6631866762fa862c0e7884c7ef06847d64f584515c6283eba4b283a7510f8335077582ef922682bdd06b825ef9ea81a0fddb81825f168162dfe3814eb243813494a0811449ba80f8674380bf2f2980a4cea98080963d805cdfa18059a252800163fe7fd0a08c7fc58d287f3218677eb1fcf27e66cd0b7e29b6107e22d36f7e1a41d17e1902957dbe67387da9a8a77d7af2fe7d4fed507cd1c3137c35fc257bf5a68f7be224367b4f81ea7b36ec387b34b1e67b0410d47ae5581c7adff66a7a8977857a7d51517a00961c79fcbc3979eac4a479925e63796de2c77922f37978cb407b789c2ad6
  | 8, 7 => 0x9d7dd3be9d5b548d9d1eedb49cf57c319c702a6a9c5f7a039c2db8489bab54569b2729919b2579739af4a6149a6fb1559a2e810c9a24df7599e605dd98a02c33986b230f980b978697c1956c97a08bf0971576b396c7ac3d96bfd52d969dce7695dafd7595a5e4029462b9ff9430861d93ed392e92e0a5cc92b76c1d9292db569258643392251e76919acc22916cbbed90ca03d590bdf752904481bd8fd5b8278e8a72468e51afca8dbb17a38d9263128d8d8c8c8d6196138d0fc2b58cf9d90f8cac0e998c564a1f8c2c63ac8bf9ac1f8bd5dd3d8b313f378b1197d98af104c38abc432d8a59084f8a2c30a9891d8b7389118686890870db88d05816888cc9de
  | 8, 8 => 0xb359fd8cb31d631cb2fefee4b2b08fa7b2716118b1979858b12b8a76b0ba412eb07988ffafe6373aafb0dd90af890e33ae97cbcaae42d19aade48d5aadb40031ad8f2f48acade3f4ac905a35ac88f15aac590283ac0707d9ac03c689abd1ae2faba72f48ab8dad2dab8d39dcab8343f3aa8f5ebaa9dcb0daa9167427a87d0737a854886da8249728a81a4110a7c9a9c0a7b45779a787170ba7325707a6ccf1cda69ea38aa637c91aa5bb94fba5863b51a4a1cf37a41dbc29a2dc573ea2bcd0bba2856c09a2816e63a1f93924a1d9244aa1b7ccb9a1227608a09966279f9d36f59f7083209f665d639f586b5d9f1e214a9f0c4dd99e87d3649e57715f9d99e600
  | 8, 9 => 0xcaa8a944ca247a61c954b4f9c92832a7c88e04d1c887f139c7b2b977c78ef939c749d4ecc712a95cc6ac745fc6961c3bc665ab70c5abd254c57678aac5535e2bc550af1cc50d2899c50159e2c4fea445c4852277c401c7bcc3c94e1ec397ce49c35c2706c31a71ffc25b793ec1c961a3c1c7c6d9c1b2fdc6c1a17268c188a4c0c11ea7c2c01f313fbf604b5fbed389eebeaa9bedbea0b357be46a967bda79e73bd29a123bc61b383bc493651bbe65413baf6b536bac7e909bac266c8ba5dd02cba193071b94a71c2b917cd8fb91526ddb8fca74cb8a6039ab89cf869b78bf1b0b7304f88b6d8d75bb6b9fdb8b5f3d32ab55cf615b4ca53c9b4125d4eb36f1e86
  | 8, 10 => 0xdf7e4a35df632782df333469ded08536dd4e61d9dcdb46dbdcae7700dbadbba2dba22175db8f2f5ddb22e5a3da3e4308da3bba91d980a4dad962ace9d94d664ed909a4cbd8bf007fd8a058a1d85dc771d7cb2525d7a55292d714b7dfd6069045d5a17579d56e1b5dd56a2110d553ab03d544fd3ed4faffb6d4a2d4acd4a1fb70d49761c3d4555e61d4029aa7d3c2bc15d3770f2dd303e22ad2ef3c3dd289d360d2353266d22a196ad220727dd2093797d1d1994cd1866965d170931fd0a04b2ccfa4eee7cfa4cb5dcf2bfc21cf2a06eacd8669b3cd75390ecd087d4bccf611f9ccb1442eccaea0ebcb4cccc0cb4a5d35cb1b126ccb0bf4d2cb078035caada87d
  | 8, 11 => 0xf6318ff3f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f4873ac1f39a63bcf383df66f3481209f2d2750bf2becd6af16dda4df110d2ecf0fa02bdf0ca0198f0c94cbff07ed1b1f06af465f02010b5efa22a00ef56e089ed560f72ed4cb68ced407379ec87022dec49cb77ec02065ceb9a0147eb6e52dfea7dd9e1ea35130de9ece1f0e9b0e5b2e98d012ee90c618ae8518078e7b46f4be7919837e6593239e646e807e6004226e5b9d19ce5b3348ae591dc4ae5443967e4f1973be48b24f7e45009ede4491768e39c45fae2b31bb3e2699555e1f7d916e1daa23be1b418c1e11b01c6e052c65fe02ff8c6e0197569dff6d8e6dfdc66f4dfdbee33
  | 8, 12 => 0xffa59132ff87ae4aff27f417ff11ddb5fea82cddfdcbb131fdae81a5fc9a46a4fc5f5fe7fc481500fbfa4a8afbb7c077fbb254fcfb8c9ad2fb7f6cb6fab63cc8fa8ae9a3fa15893bf9ebca26f98187cef9305a69f8213c27f7e6f7f4f7a2ccccf6ba45b7f6b1a46cf68942f1f65a6128
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47ebbf6fd7dec9a6b6d292fa8ecd087d4bcbc2a3a1c2f82f95be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e5c19f364586cdc5d475dbbe83f2081f13dd5d1c13d421e44343d60ba31caa44b2eaf1240227957f715d5932113753dcd12859ef011f2fca40542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2c60901000000384040000020202003040a2020000028083800c1410808000000001000000121030019209101000c9050808000001420600060122020000000002800d9204808000000000200000121010000020883800000000000000102207d9410143020000001080801183148180000000004000000a1010000000001a04c5324c08000010a20200000c01030000062081800c1048808000b1924040000080100
  | 1 => 0x21a091010000002841c0000000012000590420200000070850000005841800010244040061115202002300310100016028808000002820c00000c11070000020885000000384180040a1a40400000c910a0018a091010000003841c006ca084040002814202000000000380000018424000002420c00000000060019201101000c1018808000001c20600604c52020018a649010000000001000c620240c0000006103
  | 2 => 0x2a091010000040441800ca00440400601152020002c0a101000813148080062a2a404000010110a0002c011010008103880800c422a4040000054109001020a90100115450808000002c20400314142020001c0910100000314418000001420c000000000a0001c0a10100000104424000001c21200455042020002c09101000c50588080003024404000001010300014091010000041041800030284040000101109
  | 3 => 0x4088100000008408000000c20e00254142020018a051010000004841c00ca1024040005915202001aa0310100181058808008c98a40400000121020012a07101001801548080001014404000001610a001020910100118314808002c824404000001210a000000b08480012050808000000420600000061060018a0110100115028808000010220c00068c52020022a011010010400880800000a82140005881202
  | 4 => 0x32a4090100115038808000b0aa40400000141020022a0310100000008418000b01c4040005806202002080910100000324408004c82840400204c9202002080a10100055008808006a824404000080e2020018a2a90100000404408000000c2140000012109003008690100002018808000020820e00058c5202001026a901000d5050808008201c40400600d52020012a0910100000450408000d102404000280e202
  | 5 => 0x3286290100055050808006aa0840400001441090012a0110100000410408006292a4040036412202000008488100019048808002a81c404000581520200000608810000603880800ca98a404006110d2020002c869010001502880800ca0244040000100103001824090100115048808006282a4040000041103001028a90100104054808008681440400454142020021a01101000810588080086a0840400624c5202
  | 6 => 0x508500000420428000020a2040000015102000008a88100000254408000010221200000411020000062881000001544080000014204000010d102000004288480000354408000001c204000000610200000050848010d05080800c012a404000540e2020031a0b1010018c454808000b1aa40400054062020032a0910100099048808000b12a4040043406202001aa05101000d5008808002a824404000014410a
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x5170713161514030d05131203110a100f0a0e0d0c0b0a090807060504030201
  | 6, 1 => 0x2423070622210c03201311031f1e0d1d041c070909001b1b1a19031306180c07
  | 6, 2 => 0x728070d07270607260725
  | 7, 0 => 0x3b3a393837093635343311191809322819310f2830072f2e192d0e2c2b2a0929
  | 7, 1 => 0x70d483a0f47463e050d094544434242413007400e11120f323f3e070e3d3c07
  | 7, 2 => 0x18072957564a55540b2b531b5233512b094c500f3209234f4e4d4c084b4a4940
  | 7, 3 => 0x446362614d4f491945133e28605f5e5d3d360d1a3d2b03255c5b0e5a5945583e
  | 7, 4 => 0x693d09292b30686703324d47341b090d4f660933653d642b28421907292f1b34
  | 7, 5 => 0x331007712e194a4a0f3b68700e6f6e1b19322e1c2509153b6d6c3d6b136a281d
  | 7, 6 => 0x7877766a75232e626f203b15356d28613a07320e29704f0e1e6a546974077372
  | 7, 7 => 0x161b52131f7b1849076c03091d687a494064674a2e793b4c6f09072b13491365
  | 7, 8 => 0x287e0709681e077d6c3d07202509652b0971336d13280d0757407c0e292b0313
  | 7, 9 => 0xe612986077d54451107583c8584073261832d348261818017547d5e6c6d047f
  | 7, 10 => 0xe8f8e2511136730078d8c418c8c5e8b4f8a5d4a2b898807874a4e286d0d5e30
  | 7, 11 => 0x7a0968950f07940993457a1949922c5236803481094a0e09283a6d9157908c76
  | 7, 12 => 0x5e4498071928976f0729075a285e344207437a6a112a3d2850072819964d0e2b
  | 7, 13 => 0x329b0f9a6e033d8c3099194974541908032f3e072c2b284c42688807703b2a19
  | 7, 14 => 0x3d626f2b3d078c07269f65205851436d4d9e6a4c4c19253d399d9c196d4e6537
  | 7, 15 => 0x905b4d5e091d67947d157909283d65341807198a6b4d07a169073ea007762828
  | 7, 16 => 0x70e713a096da46c3403a30e1e133d0f0e0f42a2090709342b09236b7b5e5820
  | 7, 17 => 0xa95e7d09440f282b282942a80758a78547094e51421ea63aa58c0981406e6434
  | 7, 18 => 0x2e90887a7615094c0f075e33032b3a4d070dab030d4a184e69aa428a5d3c6509
  | 7, 19 => 0xe3909934c0d571b093e4d7b11300e808d070f0225ae44286728584eadac1928
  | 7, 20 => 0x3e2f3b052550b140407d23690707618d4d3bb03e2b3695075e2b4e94978daf4c
  | 7, 21 => 0x7d4cb42b282cb397073b0d183961090b98b23a970707075a7d15071b4c2b5858
  | 7, 22 => 0x35424e392ab519741b2d2f2b37114a0a70613a9a8813099909071b4a4c432f09
  | 7, 23 => 0x4c517a187e113d0e054e2e394ab7303d346d5e5e4309281bb6118d093a401361
  | 7, 24 => 0x4d09273a47104e5b0e4b2e19342b0b65bab97a50612e5eb83028430f49414229
  | 7, 25 => 0x5ebf30640707032f07406c65092b45be7abd68606856bc19bb07522b23032b11
  | 7, 26 => 0xe073ac22a47c1324c81098d4c54706b3420302a0e111107c0476b4f334d7a68
  | 7, 27 => 0x7b112bc4188c89306e6c588a103a5d193e3d7042543224c3280930293a8c1115
  | 7, 28 => 0x2f623d6f2b4c65c72bc671078c033a07096a28075897c5762d4e11010d091370
  | 7, 29 => 0xd1b13c9323d6bc819391919672b342979701809952044946b6b052b0f689376
  | 7, 30 => 0x9833cd091900612569cc977d3e281119335a2b4c290943687b6ccb090eb2ca50
  | 7, 31 => 0x3e510e6571ce6d32680719
  | 8, 0 => 0x9cd73dd709d64cd1d5033d42092828d02833d47fd34c0ed28ed107ba29d07fcf
  | 8, 1 => 0x4c13428e2809d1bad93dd8d33d514a072b282907742807d151d16c545e282828
  | 8, 2 => 0x7e3db39c07dcd12b3d51492807154e6bba19d7288c07db3a2bd069da078228d5
  | 8, 3 => 0x40d574094cd0282828963d7e7f037f4d3d74d54cb35e7f9c3d9c4c2b65515ed7
  | 8, 4 => 0x7fd3bab7dd693d0728289c189654d274dc07d1073d74744c07280758285107dc
  | 8, 5 => 0x7f7f0e3d7425110374098c3a6b0909d75851744c3d3451d2182819db152b4c07
  | 8, 6 => 0x40960969ba074e1907287f07282b3d112bd128d507093d07099c3d28d542517e
  | 8, 7 => 0xb3304e098e4d2849d8d62bd065077fd065de1528741828d2286828d6d73d2b4e
  | 8, 8 => 0x3dba7f827e5e07ba28ded4518d4cd5589c074c4c68134c3d073d4028d74a4dd1
  | 8, 9 => 0x9117e3a9c192b8d4c5e7d4cd12b58d774d4182b09dad74c302b07d02b494c4c
  | 8, 10 => 0x2b3d2b4c1907d1dc3d2040113b3d7f093d28963dd57fd0090e07b34c7e3a9c28
  | 8, 11 => 0x3d424cdd2928cfda68de28d03dd407b73d744cd32ad907284c74283d28705474
  | 8, 12 => 0x7451282a4cd809d92b4e284c512819707a3032d03d1111282b4cb7dd8c4c7f3a
  | 8, 13 => 0x7051dbd72820302b4c4409097f653d282842078d28114cba32d128de0e7f0974
  | 8, 14 => 0xd24c7fd53d7e51256507289c7e093d8d4c0940076b4c0774d74c11d73d3d0d4e
  | 8, 15 => 0x8c20d52b072828ba704ccf4c283d29747f6b07582ad94cd665289cd028284d4c
  | 8, 16 => 0x517e333d323d51077009d7d70d302bdb073d68d7822b4428743dba2828283d3a
  | 8, 17 => 0x4cba3d28967f3d6b3dd5d50d0728badf9c4ad013077ed57e25964c4c0732073a
  | 8, 18 => 0x283e28ba09b7d08ecf4c3dd0df4c0d7ed62ad44cd907742b3ddc44d0330fd73b
  | 8, 19 => 0x2b07113d2928283d0761d809295151074a11d72811d13d6cb3d80751254cd128
  | 8, 20 => 0x2b61511b282b6bd72b2b6c2b284a073d9c3dd540da517e095e3d7e114c827f51
  | 8, 21 => 0x76c2b2e2849687f19d74dd0df2b7e7f2b07cf4c4c9c28b32829d72b9c090733
  | 8, 22 => 0x4add074cd5d3db68bad028d5df0707513dba544c7432287e4c28744c333b4c2b
  | 8, 23 => 0xba3d4928d109d5d3614e287e28da09d7287e544c745e8c423228d774d12b3bd7
  | 8, 24 => 0x9c3d3d616c284d4cd72ad9073d8c512b28283d654c07744c4cd52b4c
  | 9, 0 => 0x70928090709093d2809090909093d090909093d28094c284c3d3d09094c2b4c
  | 9, 1 => 0x28280709
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 4 => checkCutEntry dom_122 roots_122 6 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 6 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 7 => checkCutEntry dom_115 roots_115 7 s ws hint
  | 8 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 9 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 10 => checkCutEntry dom_119 roots_119 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 76 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 76 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_576 : ∀ i, 576 ≤ i → i < 586 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 576 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 586 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))))))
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
private theorem z8_352 : ∀ i, 352 ≤ i → i < 360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 352 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 360 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 (range_split z8_192 z8_208)) (range_split z8_224 (range_split z8_240 z8_256))) (range_split (range_split z8_272 (range_split z8_288 z8_304)) (range_split z8_320 (range_split z8_336 z8_352)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 30 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 14 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 30 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282366683233419477728389567044648960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105330__k11_aux

theorem PEqualNP.Outside.V_meta_105330__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683233419477728389567044648960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366683233419477728389567044648960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105330__k11_aux.upper, PEqualNP.Outside.V_meta_105330__k11_aux.lower⟩
