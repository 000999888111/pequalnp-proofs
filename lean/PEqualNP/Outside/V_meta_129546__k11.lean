import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129546__k11_aux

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

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x202a202a202a202a202a202a202a202a202a202a202a202a202a202a202a202a
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x7f7f2a2a7f7f2a2a7f7f2a2a7f7f2a2a7f7f2a2a7f7f2a2a7f7f2a2a7f7f2a2a
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x44ff00aa44ff00aa44ff00aa44ff00aa44ff00aa44ff00aa44ff00aa44ff00aa
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x7a7a7a7a2a2a2a2a7a7a7a7a2a2a2a2a7a7a7a7a2a2a2a2a7a7a7a7a2a2a2a2a
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x44aa44aa00aa00aa44aa44aa00aa00aa44aa44aa00aa00aa44aa44aa00aa00aa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xf0faf0faa0aaa0aaf0faf0faa0aaa0aaf0faf0faa0aaa0aaf0faf0faa0aaa0aa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccffcc00ccff0000ccffcc00ccff0000ccffcc00ccff0000ccffcc00ccff0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0fff0f0f0ff0000f0fff0f0f0ff0000f0fff0f0f0ff0000f0fff0f0f0ff0000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x747f202a747f202a747f202a747f202a747f202a747f202a747f202a747f202a
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x747a747a202a202a747a747a202a202a747a747a202a202a747a747a202a202a
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x7f7f7a7a7f7f2a2a7f7f7a7a7f7f2a2a7f7f7a7a7f7f2a2a7f7f7a7a7f7f2a2a
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x44ff44aa44ff00aa44ff44aa44ff00aa44ff44aa44ff00aa44ff44aa44ff00aa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf0fff0faf0ffa0aaf0fff0faf0ffa0aaf0fff0faf0ffa0aaf0fff0faf0ffa0aa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcfffcf0fcff0000fcfffcf0fcff0000fcfffcf0fcff0000fcfffcf0fcff0000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x747f747a747f202a747f747a747f202a747f747a747f202a747f747a747f202a
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (7, 3), (11, 3), (4, 5), (7, 5), (9, 13), (12, 13), (15, 13)]
def r1sG : List Nat := [0, 9, 2, 7, 11, 4, 7, 9, 12, 15]
def r2sG : List Nat := [1, 1, 3, 3, 3, 5, 5, 13, 13, 13]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772db2daeb8d5ebc126cebe4779927dd4de57e3d3b0508a7f9140dedb7b39f0172516bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0fff0ff00c0c0f0f0ccccaaaa00ff
  | 0, 1 => 0x33330f0f5555aa008888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x531c4521b4532a432194531845321452174632145341432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x923fae4a48da25cb686d
  | 0, 1 => 0x1a325d25a4a58
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83e0e0000f801cffc7f
  | 0, 1 => 0x3e307c00e001c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 6 := by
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

theorem low_15 : Lower dom_15 roots_15 goal_15 6 := S_15.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (7, 3), (4, 5), (4, 20), (7, 5), (6, 22), (23, 19), (23, 21), (23, 22)]
def r1sG : List Nat := [0, 0, 2, 2, 7, 4, 4, 7, 6, 23, 23, 23]
def r2sG : List Nat := [1, 16, 3, 18, 3, 5, 20, 5, 22, 19, 21, 22]
def mpG : Nat := 0xfff
def pool6G : List Nat := [25387937628417]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12e4818f
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f0cc00ccff0000c000c0aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f9ce00f90e90
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xde0b1cf4a9006b5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (9, 1), (2, 3), (2, 18), (11, 3), (10, 26), (24, 16), (25, 17), (27, 19), (24, 26), (27, 26)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 10, 24, 25, 27, 24, 27]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 26, 16, 17, 19, 26, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe59022bae4ac3c69d277db16a5fbd6e3e65793b3aa712f839a061352668f2b22543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0a0a0000f0fe0e0e0ea0a0a0af0f0000f000f00c0c0c0c5050505
  | 0, 1 => 0x3030303c000c0000f000fc0c0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x324b432a4432144314943284472144214643254432104
  | 5, 0, 0 => 0x32144
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfa407fb7cb24f80fe4a784db
  | 0, 1 => 0x587a6001ba00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff02df7d32dfd2c40e78cd2
  | 0, 1 => 0x187c403bfe50
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (2, 3), (7, 3), (4, 5), (4, 36), (7, 5), (6, 38), (32, 33), (32, 36), (34, 35), (34, 38), (39, 35), (39, 37), (39, 38)]
def r1sG : List Nat := [0, 2, 7, 4, 4, 7, 6, 32, 32, 34, 34, 39, 39, 39]
def r2sG : List Nat := [1, 3, 3, 5, 36, 5, 38, 33, 36, 35, 38, 35, 37, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8343d33f6db469c3
  | 4, 0 => 0xbac9b47cb6f5a4a5a71197399b5b931976e5fe7b5a501a913ebe612c3e9727f5059a1708
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000f0000000f0f0000000a0cc000000ccf000000000c0000000c0aa000000aa
  | 0, 1 => 0xf0000000f330000003355000000558800000088ff000000aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x43032103
  | 4, 0, 0 => 0x52304630c4650b4653a46530465094853045307465104
  | 5, 0, 0 => 0x65304
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fff80e1f3824f99b800e193824
  | 0, 1 => 0x78306647dbe093fa4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbffd0d5e3578b91b5509101aaf
  | 0, 1 => 0xa8746e6550281bfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (11, 3), (10, 42), (32, 33), (41, 33), (34, 35), (34, 42), (43, 35), (40, 42), (43, 42)]
def r1sG : List Nat := [0, 9, 2, 11, 10, 32, 41, 34, 34, 43, 40, 43]
def r2sG : List Nat := [1, 1, 3, 3, 42, 33, 33, 35, 42, 35, 42, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa8d9583a
  | 3, 0 => 0xfad0a7b0617c352a5f002c9c3c9f29d127c2dae925dca5392334329216a46d74
  | 4, 0 => 0xbc0e117b8d81998757fc14c64d45e4873869959f36835fef27c2dae91f1843b4
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000505c0c0000000000f0000000fe0e00000a0af0000000f00c0000000000e0000000a00a0a00000a0a
  | 0, 1 => 0xf0ff0000000000e0e00000e0ec0c00000c0c30300000f0fc0c00000808f0f00000000e0000000e00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x30b33a03980336733603605334033203
  | 4, 0, 0 => 0x3c0f43ec0493d0493c7493c049c054036033c604
  | 5, 0, 0 => 0x93c04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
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
  | 0, 0 => 0x5b5b801a5bcae5aa00a4aa4a
  | 0, 1 => 0x1fe40bdeb9c47fb88fe0a5a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd10f902effffd10d10d102ef
  | 0, 1 => 0xfd10ffff9c06ff9cff0d10
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (4, 5), (4, 36), (9, 13), (12, 13), (12, 44), (32, 33), (32, 36), (41, 33), (40, 44), (41, 45)]
def r1sG : List Nat := [0, 9, 4, 4, 9, 12, 12, 32, 32, 41, 40, 41]
def r2sG : List Nat := [1, 1, 5, 36, 13, 13, 44, 33, 36, 33, 44, 45]
def mpG : Nat := 0xfff
def pool6G : List Nat := [13370772422925]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000000330000003300c0c00000c0c222200002222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80e7206ca12
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc8c70d7cab7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 5 := S_45.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (10, 26), (10, 42), (24, 16), (24, 26), (32, 48), (34, 42), (34, 50), (40, 42), (56, 48), (56, 58)]
def r1sG : List Nat := [0, 2, 10, 10, 24, 24, 32, 34, 34, 40, 56, 56]
def r2sG : List Nat := [16, 18, 26, 42, 16, 26, 48, 42, 50, 42, 48, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [61814109900816]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0000000141400001414000280028002800280404040404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc0c30e3c18e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc8d77aacbae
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 5 := S_58.noCircuit

def isoMv_60 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (9, 1), (2, 3), (2, 18), (7, 3), (11, 3), (4, 5), (4, 20), (7, 5), (6, 22), (9, 13), (10, 26), (12, 13), (12, 28), (15, 13), (14, 30), (24, 16), (25, 17), (23, 19), (27, 19), (23, 21), (23, 22), (24, 26), (24, 28), (25, 29), (27, 26), (31, 29), (31, 30)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 7, 11, 4, 4, 7, 6, 9, 10, 12, 12, 15, 14, 24, 25, 23, 27, 23, 23, 24, 24, 25, 27, 31, 31]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 3, 5, 20, 5, 22, 13, 26, 13, 28, 13, 30, 16, 17, 19, 19, 21, 22, 26, 28, 29, 26, 29, 30]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 7
  | 5 => 270
  | 6 => 241
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfdbc4819dd5f0dcec2b0033463ec75bd567b1d0e09f41626063fd312
  | 5, 0 => 0x364724a536348a503536b93234c54bdd347452d93416635032d8ed683248e3cb2fb772442edc11562e9e43aa2da2906d2d6a81ad2d57fd142d5201642c07b63a2b4eb69228d0d800266f74b7262b15d1254918ad253ca26b23f19c4123a1d14b21e42c8b21bab69620d08b5f1e5ef0821d85073f1c3abc151c14325c1b8521741b1ad9351ae126f516ebbe7816c05c3414d97ee7144dd23713cef1da13b7fc1e138beb48120c7c9d11df79ba10b2e77d10031d4d0fd2868e0dc07dda0c921cbc0c3ac9150bdfbb5a09d43ae408beeedb0722295a0616c8d405d4ddd505bc3f2405587d8404c5aa0f04648b7b03bef12302932d9c025d641a022a06d2007e8751
  | 5, 1 => 0x759f1eaf75611ce6741c678f72cb48ca6ee3977b6ea210096d9adabe6d155f576b70df376b2a32c16ae53287694b55f868fd7e78684073cb661e1d4c6606478c65dc324d6366221c633f9436623f718660f5265c6085dbc95f5f5b205e2e0e305e0fe7df5befddd45b7ac67b5a56832558b2673d5877a65c5828c7b057771f1b5732a80456579c515640c0b155c5755f552c60f554e68fc35493a54353f9558e531f795751a34f7250060b024e42edba4af7a8534ac2208649cb161649ac97fc48fdad4348795b6a47900023475518144717ce6143ac9d0441f7bea041d7ccde3d308d213cf1e8733b0438f639c95c8b39b31a3138dedaf237e1254e378c1b0b
  | 5, 2 => 0xb9cddc46b99426cfb8d6d1d6b70fbc61b6a02512b66365d3b637cec5b5c0b1dcb4a0b177b0cbaacab08e7ce4af7f6884af3d7d85ae8e567cae865694ad08769cac2ead31abd2c887aaae09fca69d6b52a63a8704a3d1079da3555282a2ec10eba2d3bdfaa1eaf22ea164670aa106df139ff625819efbf0759dd04cce99b3e28598b3bfd5970c960a95fc58fa95ba6dfb9492f5149443772c943d43b293bbfa4892fd58018ea5022f8e17a12c8dd5b62d8cd1af488bce19828a98f85b887f5fa987653b3585e5703e856c18d484e06c248439f0bd83e961b4825e80c8823715b181529e24802ffcfa7ffc9fb27f482aa17e51203178025d0f77d0af8676a966e3
  | 5, 3 => 0xf371b78ff333b5c6f1e96a9cf159470aef5bf909ef42c677ee303582ee0ada44ebe9c80aebd56dfaeb6e8fc4eac4a729e9718060e854f0d1e726c23ae6f363c8e63d2c77e551d935e490b4b8e46cd8a6e12f547ee05b7550dfdf917adcf20998dce93636dadfce5dda5c3dc9d9a4863bd96d9faad968ef29d86ff49fd85d5ec4d7d8b559d62d35d8d5433b41d3f1f8b7d34f66c9d3229a7cd1107532cfaaf9becf221018ce4495c4cdab7666cc15869acbf87d36cb7833afcb031d2ccaef5cd6caa75e71c9061393c831c481c81334e3c50aa790c4f174fec40533fec305114ec15454a7beec6eafbed7d41bbb751c4dbabf17feba427b5dba1b872db9d6f486
  | 5, 4 => 0xffc03c01ff2d688cff28f32efb6f8e74fb58cf43fb565be2faf7c734f9b4d14ff990b1abf7fbc75af4f8afeaf4d4b03af41825bdf3d7663b
  | 6, 0 => 0x340a509432d3405c30b117c62f7dd14f2eb518e42d2c60c42c4f21532b562dd92b2489912b00d0ed2a7c12ed29d57b0527b9bfe1266f74b725c800d925bdec56258c480e251e67732515df972200a8ef21c99be520f514d6204dd375202fbf561fe940211e69702e1e3bac671e2551cb1c27b8bd1b578f6c1b2ce8521a79c0ee1a37d5ef1949af151826968b17d2697715fb06b414e17f6b1463a74f13195c2512f23d8d129dfe45116b7904113bf86711294ff41070a54c104b81760f7afd400df3a9c50d59fc0a0c921cbc0bccc73c0ae759fb0ab33ff30a03e2b509e2bbbd0974d4bb0752e6ef042f0c96042f0bce0325436800dfd255007e87510046efd5
  | 6, 1 => 0x82dce69480f7dc488033d1dc7fd3d7517f95d5887f5dffb97f482aa17f162ddf7e5120317d809bfb7cab4ef27c8480f57a04c1c179db3959778f0ba9770f4e3f76c2cee8764585d575ff193a75d43412752947177308fdf9712a8d657052d5ee6f92c96d6f367d346d5a53076bf2120f6afb079f6aba946b694b55f8656abff2648bc13a63f4caac62c36fa261b03f6d6011f9b35e2e0e305cfcbd5c5c56672d5ab570fb5877a65c57647bd9573d806456c7e66c55e50f0854b1cb1253b9c9234f6731104c6898454ad7f59e47dfadaf47bdfd5c472103684538f19844686d62428d03544188c1e53f56d1093e4f75373e49a4933b1e5a1b3a490d123414ebf1
  | 6, 2 => 0xcf3ca80ccd39c9f0c9b67325c4ba6a74c13b0927bfe4b3a3bf26c209bcfb3232bb6d5d4fbb00636cbaa62ab4ba91efa4ba8c2afcb9e3b15eb9b42126b7f6a156b762f0afb53566ecb23d38a1b1ed5575b066581eb063d173af59c7e4af19960bae08a91fabb91998ab95585aaabbcf99a9e72701a86bf23ea84eabcda643329aa365da49a2fff895a2ce3168a25fa3a0a252f922a1454acba096d74ea031119c9fd341cf9ee863539e13164a9d5a4f72992a284c989ce8d7984c59ce966897d693efc79293cd9f949398e024932c0ffa92b47f7092b4184b8d14c11b8ce78f53896aa0ac887f5fa98765ed6c8508766b84f6413c849006c0840e858a82e681a3
  | 6, 3 => 0xffae031bff2d688cfed8b612fe96cb13fd9f3052fa9d9133f990b1abf8f703f0f7af5776f72b4324f57fc3a3f53d8cc4f51082ecf4aa769af414f67ff414322bf2efeed5f1e8a254f1063df3f0f111e0efcc13b4eea19148ee3af611ec4ef7f4eba9b53beb58bc37ea902df2e937e1a9e6a1530fe63a9919e5c07ab4e5514195e51486ffe4063d6fe3d93edde05b7550de17f42adc6c9a6dd96ae784d8d3f1efd8534a6bd759c815d62d35d8d55cb1a2d4affca1d4876499d4201d1ed36f260fd33acc35
  | 7, 0 => 0xea902df2e39fa026ceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b7f5dffb9599be9b234b0cb8f2c356191258c480e24ae7990202fbf561f16380d14e17f6b0d59fc0a0ab33ff309e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc33cc33f0fff0ffccc0ccc0aaaaaaaaffff0000ff00ff00f0f0f0f066666666
  | 0, 1 => 0xfff0fff0fcfcfcfcffffaaaafcf0fcf088888888ccccccccaa55aa5599999999
  | 0, 2 => 0xffff8888ff00ff5500005555cccc8888fff0faf0ff00aa00f0a0f0a055555555
  | 0, 3 => 0xeeeeeeee77777777aa00aa0000550055ccccdddd000f000f333377770000ffff
  | 0, 4 => 0x5555000000ff00ffffccffcccc00cc000f0f0f0fffaaffaa3333333333333f3f
  | 0, 5 => 0xffffccccccccc8c8ffff00aa33333030ffffaa00ccccc0c033332222cc88cc88
  | 0, 6 => 0xf0f0a0a0ffff2222aaa0aaa0cccfcccfffffa8a803030303ff00fa00030f030f
  | 0, 7 => 0x5500550033303330f0c0f0c0aa88aa88f8f8f8f8ffffaa8833773377cccccfcf
  | 0, 8 => 0xf4f4f4f4ffffffaa00ff55ffbbbbbbbb22222222aaaa88880f0f0a0aff55ff55
  | 0, 9 => 0xccc8ccc8f0f0f5f5fffafffaff44ff44dddddddd44444444000055ffff550000
  | 0, 10 => 0xaaaaaa00c4c4c4c40f0a0f0accccccc0ff88ff88f0f5f0f511111111ffffeeee
  | 0, 11 => 0xf0f3f0f300ff00aafff0aaa0bb00bb00f0f0e0e033223322ccddccdd00330033
  | 0, 12 => 0xb0b0b0b0fffcfffc333f333feeaaeeaaff33ff3333003300aaaaa0a0ffffaaa0
  | 0, 13 => 0xff00ee00a8a8a8a8f0f0f0a0cccccc88dddd0000f5f50000000077770f0c0f0c
  | 0, 14 => 0xffffffccffffcc00fffffff0ffffff00fffff0f0f3f3f3f3fafafafa00cc00cc
  | 0, 15 => 0xeecceecc00aa00aafaf0faf0fefefefeffff555500000f0fffeeffeeffff3333
  | 1, 0 => 0x3333cccccc0005050505f5f5f5f5000000fffffffcfcfffffafac8c8c8c8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xd0f0e0b40d020c0b403010a094030201084030107044030605044030201004
  | 5, 0, 0 => 0x322011d215030201042050302011f1e503010a1d1c50d02011b0450d0f010a1050d010a041a5030201041950f010504185170f010a04516010a04155030201141050313010a0450d12010a1050302110a1050d02010a105
  | 5, 0, 1 => 0xd02012a045030a10232650d0201042950312010a105020c0a0418502011f0b185030f0e0421503021128045030f01140450d020128045020a10272350d0a042326503010a101a503120114045032524042350d12010a045
  | 5, 0, 2 => 0x3020104295030f0a04325030201280450d31010a0450302012a10503020a04305010a04261552f0201140450d02012e0452d010a04265030201042c52b020a042350201102118503020128105020a04272350302011b045
  | 5, 0, 3 => 0x302012e045030105042650f0e0a041850d010a0b2650d0f010a3550d02140423502370a04155030201340453602010a0450d02010a3550306010421522010a1d185030134041a53302010a0450f010421185030f0128045
  | 5, 0, 4 => 0x340010a3f503021404235030f01043e5020114041550d120a042350d02370a0b5030201043e503023d042150d02010a3c5030f3b0a0450d020a102353a02010a04517020a0423503020104395030f013404503020138045
  | 5, 0, 5 => 0x4612010a0450d0201050452d02010a0450d010a044550201042721502011b0415503020144435030110212650d02010a4250d020a0441506010a0418502010a101550201102721503011f0b2650d0104212650322010a355
  | 5, 0, 6 => 0x30105041a50302470a105023d0a041850204212318503022804235030201051051702011f0b5030104212650f010a041550d0f010504503120a0423512010a041550d02370421502010a041550d0201140b52b020104215
  | 5, 0, 7 => 0x3020c0a105010a10261850d020110215170201042150d0f010a0b502010a044950302470a045030237042150d020c0a0450d12010a0b50d02011f0b50d02010a0b54802010a10525012404185030f010510503020a04415
  | 5, 0, 8 => 0xd02010a4a50322110a1d5030f0c0a045030f011f0b50d22010a1d50d0f010421503253d24045034c010a045034d010a3550d120104215030211042150302011f0b50d020104215034c010a1050d02010a4450302014b4a5
  | 5, 0, 9 => 0x30421232650302010b515030f0e0a105030e0a041a50312010421503020c040b5030f014f04550020114045020a04231550302014f045030f0110215030104211a5032501050450d0f0e0a0450d024e0a04503020110215
  | 5, 0, 10 => 0x3020156105030f015404503020a045550d06010a045030201540450d020a0b2353602010421503530124045010a102726503250c0a04502110a041850302520a045032201281d503024e0a04503060a041a5033d0a04265
  | 5, 0, 11 => 0x3021f0b2350d025b0a0450d02042123502010a0b1550d16010a04503020156045030201045a503020159045030f0e040b50306010a1050d370a042650f010a10185010a041a185030124045850d02010a575010a0427265
  | 5, 0, 12 => 0x17010a04265032501241050d02010a6156002010a0450d01140426503370a0426503023d0a1050302102123503025f0a0450d010a045e50d250124045020128041850d5d010a04503015c042150a0423261850d023d0a045
  | 5, 0, 13 => 0x3110a042650d010a04265030f01046550d02371404503010a045e503220a1d235030f0c0504503020104655035d010a045030201640b5600f010a045020104211550d010a1026503020c050450316010a04503630104625
  | 5, 0, 14 => 0x3020e050450d02016c04502016b0a105020a1023185026a010a10503010a1026502010a046950f010a102750d02010b2150d02370a10503020a046852b02010a105030114042650302670421503660105045024e0a04155
  | 5, 0, 15 => 0x3020c0421501042126185030128042650d0201041950d0201141050302370a1050d13010a045170201140450d02010a6e5030f0e050450d0201442150d026d0a0452b0f010a045030237140450f010a042750d12370a045
  | 5, 1, 0 => 0x20105041851702010a0450d0f01140450d1201140450d0201240b50312370a04503012a042650302016c0450d0201140450d02110a0451702010a1050d020e010b50d6f010a0450d02010a1e5
  | 6, 0, 0 => 0x30201140450302011f0a046000d12010a0450d02010a040b603020e0104216000d02010a0450302010a04426032202010a04603020a04232660302010a04156030f010a041a6460302010a0460302011f0a1060302010a04586000d02010a1051702010a040b6
  | 6, 0, 1 => 0x3010a041a5030272010a0460d0302010a0b60d0271010a0460302010a0b106000302010a10502010a04211860302010a28046030f011f0a0460302010a04706030201240421603220201280460d2502010a046036302010a046000d0f010a045030f22010a046
  | 6, 0, 2 => 0x32502010a0460302010a0451600030a0423265030271010a1060302011f040b6000312010a0450d02010a041d60302010a040b60302010a04326740302010421603020104216262f03020a042360302010a2a046032502010a106730302010421600030f010a105
  | 6, 0, 3 => 0x3023b010a04602010a2404186770302010a046000302012a0450302010a440460d03020104216020e010a0418675030f010a046030f25010a04603020104102160302010a1d106760302010a04600020104211850003020128045030f010a040b6750302010a046
  | 6, 0, 4 => 0x3020a1023502010a041018603010a042126603021f0a042360302010421436034d0f010a046000d020a042350322020a042360302010421266034d02010a046500d02010a046780302010a0460302010a044a60322010a041d6030f010a041d60302010a104a6
  | 6, 0, 5 => 0x302010a103f602010a0426186030e010a042660302010a047a60325020a042360003010421265030f010a05046030201640a04603020a040b2360002010a041550302010a050462f030201042160325010a041d6037902010a046030f020105046500302010a046
  | 6, 0, 6 => 0x3660f010a0467403010a04266034002010a10603027d010a0460302010a102167303010a04266036602010a04600030f010504503027c010a04603020a041d2367b0302010a1060302011f0a0b60d02010a042160003020105045000d02010a0b50302010a04576
  | 6, 0, 7 => 0x3010a04102660302011f04216034002010a0460003020c0a04500010a04261850302010a04216000302011f0b50302010a04616000d0201042150322020104216030f02010421603020c010a0460302010a041c602010a04102767b0302010a04603010a04267e6
  | 6, 0, 8 => 0xd0302370a046030201040b2160302010a24106730d02010a0462b0302010a046000302010421503020e010a10603027201042160d02010a2404600030201102150302017f0a0460d03010a04266030f010a04216030f020e0a04603630201042160d020e010a046
  | 6, 0, 9 => 0x30f010a240460d02010a041060302010a046e602011f0a0418603020144042160302010a80046740302010a10600030f0e0a04503027101042162202010a041860f02010a04186730302010a1060325020104216000322010a1d500030f0104215740d02010a046
  | 6, 0, 10 => 0x302010a0410602010a040b18603020124040b67803020104216820302010a04674030f010a0460d0302010a1062f03010a04266170302010a04603020e01040b60302010a047e60302010a041e60002010a101850d03020114046030201041d216810d02010a046
  | 6, 0, 11 => 0x2f0d02010a046000302042123502010a041d1860302010a102660271010a041860325010a240460d030f010a046030f010a041060d0312010a046000306010a045810302010a0462502010a041860d02010a0426603020a0421236000f010a04185730302012a046
  | 6, 0, 12 => 0x30284010a106002b02010a0450003010a1026503010a04267060302014b0a1062f0302010a10603011f0a0426603020a24042360002010a10275000d010a042650322010a042660325023d0a046030f010a042660302010a044360302010a048360003250124045
  | 6, 0, 13 => 0x3020a04102360325010a042660d0212010a046460d02010a04600020a0423185030284010a0460302010a0485603010a040b266030f010a043560003010a042652f030f010a0460302014b0a0460d02010a140460302010a043567403020a04236000d02370a045
  | 6, 0, 14 => 0x1702010a045030f02010a1060302010a041a60302010a048760302010a14046000d0201140450d02011f0a0460371010a04266032202110a0460d2202010a046035302010a0460302010a860460d0f02010a0460302010a043c60d03020a042360d02010a04156
  | 6, 0, 15 => 0x32202010a106
  | 7, 0, 0 => 0x302010a2404603020e010a04600030201042150302010a042160003020a042350302010a041d6030271010a046032502010a04600030f010a0450302010a040b6000302010a045000302010a1050302011f0a046000d02010a045032202010a046030f02010a046
  | 7, 0, 1 => 0x3010a042652f0302010a0460302010a042660d0302010a0460302010a041060002010a04185740302010a046730302010a046
  | 8, 0, 0 => 0x302010a045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe08c8e1e1a79eef8f32cc1e7c8a64fff00007e5fe1130d3cf402051c1c
  | 0, 1 => 0xffffff271e7dfe3ffd14c9c79f7e0e3c413071e659e3c291bbfdfae3e3
  | 0, 2 => 0xfff41307e5ff77c002eb37c788260ffff7f27e5a21130d3c440183759b
  | 0, 3 => 0xf3ecf3e0e1df67fc291088000059be3cfbfd8000006c70efb3e001ffff
  | 0, 4 => 0xc1000001a01eefffffcf9c1190403cb0c2fffffe99070cd30e38679df
  | 0, 5 => 0xfffcb3c71e61983ffc04403866180fff442271e6188070c1009c799260
  | 0, 6 => 0xc3441107ff82013cf914c9c79967bfff41300e18201ff2fd088386081f
  | 0, 7 => 0xc1b8000e19a6130d3cc41e7c8a64e3cf3f07ffa299070cdb3fc799e7f
  | 0, 8 => 0xc34fbdc7fffe9900d2ef77ffeebe7102040279f20980f2c1089f97fddf
  | 0, 9 => 0xe3ccb3061a7deeffffffc9f97fc5cefdfbfd80045060002ef77f960000
  | 0, 10 => 0xf3e442261a658e0f2c3089c799660ffffd3261a79eec304c307fff9e7c
  | 0, 11 => 0xc34f3d181a00883ffd14c9f96e844c34c3100e19a0138f32ff60000183
  | 0, 12 => 0xc3471d07ffffff070cd33fe7d9a64fcbfce38e19a013cf90441ffe8a64
  | 0, 13 => 0xfcbcc2271e209830d3c441c799260efd000067a80000002fb3e796185c
  | 0, 14 => 0xfffff3e7ffe4103fffffc9ffff844ffff3d06fbfbe9fcfbdfc80680638
  | 0, 15 => 0xf3ecf3e01a00883cfbdfc9e7dfffcfffbacd8000617fffffcf9ffe6987
  | 1, 0 => 0x34c3f1e6410030420379ebf7bb00003ddffffdfe3fffdfc9c798660
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa5389c3edffbffe9822800a3caaedfffaa897e07e0036c3df01ee5be95
  | 0, 1 => 0xff0ffc07fe7ffe3ffffffffe1ff8000c0034536451e14855a2411a416a
  | 0, 2 => 0xfffaabd7e07e00000000014d91478ff0ffc07e07e003643d5015c35512
  | 0, 3 => 0xf7edf7eff9ffe5d40150000420512a6c8a3c007801fd64dd70e000aaed
  | 0, 4 => 0xae1aa8901f81ffffb3f8f1481100024f083ffef7ebb564dd70eb26ebef
  | 0, 5 => 0xfffaabd536451e3ffeaffeb26eb82ffffe895364504164dd70f4991068
  | 0, 6 => 0xdb0f7c07ffffe5d44155014df147fffffffd0018001ff03f00001e007f
  | 0, 7 => 0xac0a8002c83ae03683d800a18a868dbcf7f47ffff5e96cddf2f4d9147d
  | 0, 8 => 0xff0ffc87ffffffc0fc0ffeb3eebef5125542a8f001a093c20fffc3fd12
  | 0, 9 => 0xa6c8a346d87be03ffbffdbfc1fc10aedaabd5304504000005dbfc35512
  | 0, 10 => 0x51e54005304504093820db4d91410fccfc346d8fbe482048205fffffff
  | 0, 11 => 0xdb3f7c381f81ffffc3ff00b00e800db0f7c02c93aa169b62af40260387
  | 0, 12 => 0x59075c07fe7ffe167dd7ffebdbaedfd3fdc3ac03a0014795501fffff92
  | 0, 13 => 0xfc0fc0028e2aba36c3df014d91478aedaa897f8d5448001550a4981078
  | 0, 14 => 0xffffebd7ffd544bfffff25ffffd12fffffc96d9fbe1f6fbdfda0580478
  | 0, 15 => 0xf6cde3c00f00bb76c3df01ffdfffdfffaa89000001b7ffbfdfbfffff97
  | 1, 0 => 0x5542d36450409042025fe3ff920000176ffffffebfffffff0590468
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 136 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 136 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 136 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 136 then wireAt i else 0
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
  | 5 => 157
  | 6 => 190
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6875372265cb0eeb631acc81612db6236083e90b5d5fefa75c9b4d865c3d6f005b0f668c599be9b258a222a7554f6acd550d7fce54ff729354bd87945051f0284faf070a4f6731104cff96324cc6677a4c8ec1674b4dcd364b212b554ad1331b488542c246a49b1f4538f19841f0a5383e57034a3cf96d553a8e0deb37f5029c37c56023351612d233f86b7932f3ca582eb8aae627b9bfe126b547922515df9724ae7990249b183d23831eed20f514d61f8c67e91f16380d1e33f1491c8aef6d1b37285f1a79c0ee14e17f6b137692ce12a81bdc11f700f711972ef0104b81760df3a9c50c5ebf740ab33ff309b3068008d8769f087b1dd707b7eebd033350e5
  | 5, 1 => 0xd759c815d421c949d3d22e23d33acc35d32203add3150e8dd2d20b73cfbd835cce39eca0cdf71ee9cd39c9f0c80e0e6cc7ce52e1c6d98ae9c48378e5c41e0c58c0e1e3c6bb00636cb63bb47ab5fabc6cb5213178b477632db41bdfa3b3522835b2b7bc89b00ac050af5334c2ab287fcdaad88793a9e72701a846f06fa7a7eaf9a6338bdea5903e4aa5404610a46ad70ea2f9515b989ce8d7984c59ce9835a0319785e30f94d2f48c92e545db92b4184b922dcfdc8c4efcb68acfdfff8815307981b3d79c7fd3d7517f95d5887d508f357bb51c5c7b3a363b7b352e8b7b32788d7977217376f70c647332371a73224fbd7052d5ee6aba946b6a286d796a0382f4
  | 5, 2 => 0xff279f43ff0fc09cfdcf2c26fb232815f6f65b19f695db5af5861511f489cb05f439d2cbf085f5ebef0f7ad1eec56d5aee95aecbeb640d20eaacc882ea902df2e8fd6d48e7bfa2fae62c312de5b81ba6e51486ffe3d93edde18e80b7e0f4447ddec8b4a6de8922acdb59c1c8dacfbdf2d98557ec
  | 6, 0 => 0x5606e48855eec41152b9fb64522a38b650ce08e54f6aa5084e94281c4c67d2ee4c17dab44bb75dea49a52f424975830c472e25f744e27f7a43e3189343932059431deb014239937641e99b3c3fd137863f63e2d23f4a3df73c94afaa377f2b043623390134b0cb8f34868e8733d80d65329985ba3216e1eb31cda3142e71161b2e0794482cde55712c56ab272c35619129bbdef92740a38e24ae799023c227622216817521c6893b21a8620b205f4d0c1f16380d1e50a10f1e29e5df1773a969162a946a151f252713f52d3d105d54730d4569f10c5ebf7409c6edc5090f6918090d6eb40728aace0713412c055409fa03732ac5019d2ee6002ac174001d64ce
  | 6, 1 => 0xa8c42078a78f0814a18c6593a15198b3a0d53b089ff48b659f9ebb499f5f58909eb86ca49dcd98c69d7cd1db9d4bf3ff9d2afa179ce1bb40992ad461974979bd956d8c0a9546424991c7c61d90b3b74b9069c14a8fd54a878f9570a78f5b40ab8c461a4b8bf7695e87cc21bc878547d786b042d186981ddb863508a885a091e5839f2b3c80abcf997f2d989a7d2e058d7cfbddfb7b72526d78a547bc736c0bfb6f89a1c16ec079dc6e312aad6be43cfb6ad94e7569478eab688f61b966bb133662f7203662446dd56029e0ea5f84236f5f342b355cc09c6d5c34cd135be4d4d95b4f406c599be9b258e6f25c58c2679458af9784579c512c569c8b90564c9356
  | 6, 2 => 0xffbd0d8efe8b380af9818a2df9777f19f973d25ff93d6d4cf85151b8f62828bdf609668af16c2f4cee22fab7ed2257f0ecfb3426eba23326eb523aece9a3dbc4e8fd6d48e80145cde39fa026e269044ae214b9b9e20eb7c4e1c530a3e18e80b7db6fe451d8f0e129d8344ba8d6950074d5d7a2ced1cf2b62ceef2316ce52c4face39eca0ce060c30cba2ea2ccb3a316acaea9644ca5afc2cca3a6bcec9ea7394c9798c49c57b2755c522e6d0c459b9f3c3e14ac6c174aab4bf55ea1abce62531bc0693beb9ac9224b98e8086b799c159b6ae09a1b41bdfa3b331484eb2b1ba1eaf7e52acade2fa2fad274997aacb8ff0aa9dcc29a99b710c
  | 7, 0 => 0xe269044ad5d7a2cec3e14ac68fd54a8762f72036569c8b90564c935621a8620b1e29e5df
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x41101841000c1000810004100c910084101c410106100c01000a1010e10102101021000e100c110140100000000a100000020000106101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x238404350b0a86c0856a32503384a62848118820
  | 5, 1 => 0x56d089a2584495a5694a430688c6488cd3204f
  | 5, 2 => 0xbde7888044102d10962188e929026504867bc4e
  | 5, 3 => 0x400220040e084018be885ad9349c928344f7a041
  | 5, 4 => 0x1088070ad4a21890218e4518461108880264
  | 6, 0 => 0x9081084305ac210908949d03304810918268844
  | 6, 1 => 0x3c22104894908d24021098c4090801082428427
  | 6, 2 => 0x204441108a1082110a0120481088213854818421
  | 6, 3 => 0x204870b4820886108421801a12102b0848110908
  | 6, 4 => 0x110264002300035108240882920944210cb09044
  | 6, 5 => 0x22584411048222c8a51c8120424312044b481
  | 7, 0 => 0x12048408424
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
private theorem z5_256 : ∀ i, 256 ≤ i → i < 270 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 256 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 270 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256)))))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 241 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 241 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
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

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (9, 1), (2, 3), (7, 3), (11, 3), (4, 5), (4, 36), (7, 5), (6, 38), (9, 13), (10, 42), (12, 13), (12, 44), (15, 13), (14, 46), (32, 33), (32, 36), (41, 33), (34, 35), (34, 38), (34, 42), (39, 35), (43, 35), (39, 37), (39, 38), (40, 42), (40, 44), (41, 45), (43, 42), (47, 45), (47, 46)]
def r1sG : List Nat := [0, 9, 2, 7, 11, 4, 4, 7, 6, 9, 10, 12, 12, 15, 14, 32, 32, 41, 34, 34, 34, 39, 43, 39, 39, 40, 40, 41, 43, 47, 47]
def r2sG : List Nat := [1, 1, 3, 3, 3, 5, 36, 5, 38, 13, 42, 13, 44, 13, 46, 33, 36, 33, 35, 38, 42, 35, 35, 37, 38, 42, 44, 45, 42, 45, 46]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 19
  | 5 => 205
  | 6 => 173
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf60f398fdca40b33ca5a0b78ca14db30b57d6a74b071b0dda510721d91402ed890fafe9089d2dc3f6a682f34540b522b53c621e3504e2b0a4c47c7e928bba98425a467a32486ac4d1049e681
  | 5, 0 => 0x51c117624fe477fc4f9fc4684e8cd18b4daa0a844adae0e14979c3f84809ea2947d22c0247b6044a474ac5fe465417d64617139e44b15d90400ea1c03e21db033ba1a01e3ba04c273764ef8c371896cc36e4258f36ad77513563a481353bd36b34e4229132e5f0243247577a3171177c2f95855d2f5055152e61774d2c0d31552bd85e3c2ba18ed32b8dcb5d2616aa1b24d7809223aa6f1a207768a31f14a76d1df1c12d181fa3ab14b710e01449b93d13f7efef1173fe7d113be79910752dd70ff3439d0f8615460f11f9f70cfd36fe0cefb4670b25f81a0a484e51083ca911082fb95b0793494b068eb50b0576dc4805395f5b0291f4ec026d11250215b14e
  | 5, 1 => 0x9229a02f903ffbbe8f2822fb8dd36f468c433b9f8c1e57d88a300a0e89d2dc3f898dabf788b6bdaf887c717c86d3249186c3e7248641fcea8615b51e853ec6d6850708af845acd9684545b9f8443c37883c5a1627f9836f87f9700537f5a0d1a7ea3af097dd1743d7d37833d795398e878b5aef6748c0c62744342ea74329700740f5e8f72b48e73701accd16f3a97ee6ed965846e2ac81f6e01e3476d45504e6a51b02966e5116766bf97ca6547874464f23adc64b0ba19645742a0638bcb0a630dec1a60df4bc75f9de47a5f40a30b5dc852955c6bcf815bddbd625b4053b4585a206b57a8023e56e3887755cbafb454d320295393c7d6537cc9725309da0c
  | 5, 2 => 0xedd5f5a6e9932b91e8bd0804e6504001e56ab578e48a8095e43552a9e3d90cbce040bb46db129cc0d9a72b47d98186fad85a21ddd82db564d62f346ed48c2794d466531dd2661ba3d18f0d01d0c72af7d06ae50acdf6bb8bcd944929cd74d86bccc89d52cc6e24ebcbdbe981c804d00fc7110009bf5d6e27be58a376be20e54fbe108a12bcf9dc1ebca2d123bc6487bfbaee0381ba459cb6ba006c6eb6887595b6544563b371c3aab1ef0574b0c6c174aef84b53adb36b10ad675019aa8f13cfa934a971a87c1887a601c7a3a4cfe5d79e9b53f69e105a449cab48e59c0dc3009bea992e9bd4b8309b25453099f9286799c9208897ad4e5796c64699938fdca9
  | 5, 3 => 0xfda943e2fc17ed94fbb5518cfba98d68fa56f156f7d0d42af5ebc96ef4c1ebbdf45cf358f0045689efa25235eef71fd0eea3818f
  | 6, 0 => 0x626ee82d5b816f0f5ac8c95f5971f92e573077e956070c5f54ddcc1a532edde4520a4c404f36a8fa4d81105f4b8a6aaa475aa1ad4617139e45e89c5645bacdb1443a21c242c4c112414f33eb3d6e2c573adc66a738e425023654b14c3602a4dc35ad773a3370cdf6315a125c30e710b82d532f8b2a8e380129ce8d8626e19bf923f7e92423941d5b235c5f3422e6899a1f7033c91eb3ccb41e84921819fcdcbd19e066be14bc681a115886ef0f7bb9480f49110e0ec2a82d0e7023560d8a78630c020c170bde243f0aea335409dfeacd09bd6021097b227806a6168f068eb50b06619de20641460f058fe465053fdb7b0514ee4f035bd33d0352024a03015179
  | 6, 1 => 0xbc9aaea5bb225e2fba9381bdb98a0a69b83c4765b7e37ecfb784616ab56b9880b55e8a67b4931f91b37fd439b2fcac0faf1b22fcae4434b4ac515e29a91e7c5ba848e060a835d8cba8076183a7a8cba9a3ae2370a0d98e919f8e845d9c70c63f98fa57c19774e46f958f6af29107ddc890d8e745903ffbbe901184768fc505a88d6f8c528ba6cd8389bd03a7886387fa86e3004086a4ad498663d1808151f4be7fa40e6c7f1f75fe7df55b907df175d97dd1743d7d99b6167cf4cfdc7cb1d1a97c8fff5c7c1ba1ea7bde9db278c2994176af786273f775a673774c1c733781897167d63b6eef96c16dfce96c6ce020e06975341168ad7a38676cd714643bcb12
  | 6, 2 => 0xff34a24cfdcc5a23fd31b98dfb6b3818fb1f86a4fa8c0fccf71d06d6f6d4dcd0f3ffd0e7f39b0067f1d1b3c9efb05c7bee03d179ed3fa77ee4de95fbe412e5d9e1e8a0f2e179e4b7df16e2f0df139509dd60eb97dcbcbfbbdb97fcc7da976febda270f2ed8bda17ad7c2ee4fd2ad1fe8d0eccf44d0d157b6d08351f3cfd813ffcf99e309cf73437fcd74d86bcc709d48cc33711ec9f2c3e5c71db7fcc6b8e77cc60785d2c1e5e1ecc1d923f7bfeb6912bd2214a9
  | 7, 0 => 0xf2e99ebde9475e4dddfd62dfd975ad84d0d157b6cec1e1d5cb56f506c60785d2bcaa8a54983672418151f4be7bde9db26bca2ef067219c703f42ac8c3c6da0a33c08d0233b576e7914de6d04058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaa00000aaa0cccc0000ccccaaaa0000aaaa000f0000555fffff00000000ff000000ff00f0f00000f0f0999900009999
  | 0, 1 => 0xff000000aa00555500005555fff00000aaa0ccc00000ccc0f0f00000a0a0cccc0000888800ff000000fffffa0000aaaa
  | 0, 2 => 0xfcfc0000fcfc333300003333fefe0000aaaa888800008888333300007777ccc000008880fff00000fff0fcfc0000a8a8
  | 0, 3 => 0xff000000ee00ffff0000aaaaee000000ee00000000007777fcfc00000000fff000000000ff110000ff11f0f00000e0e0
  | 0, 4 => 0xcccc0000cfcf0000000055550f0f00000f0f00000000ffffffff0000000f000f0000000faaaa0000aa00333300002222
  | 0, 5 => 0x555500000000fffc0000fffccccc0000dddd00000000fff000ff000000aacccf0000cccfcccc0000ccc0ffff0000aaa0
  | 0, 6 => 0xf0f00000f5f5fff00000faf0333000003330ccdd0000ccdd00ee000000ee333f0000333fffff00002222030300000303
  | 0, 7 => 0xdddd0000dddd444400004444eeee0000eeeefcf00000fcf0332200003322ff000000ff55cccc0000c0c000000000fcfc
  | 0, 8 => 0xaaaa0000a0a0f5f500000000ff5500000000fffa000000000f0f00000a0aeee00000eee0ffff0000eeeecc880000cc88
  | 0, 9 => 0x111100001111cccc0000cc88ffff0000aa88fffc00000000ffaa0000ffaaffff00008888ccc80000ccc8f8f80000f8f8
  | 0, 10 => 0xaaaa00008888ff000000fa00ffff00000303fffa0000fffadddd00000000c4c40000c4c4cccc0000c8c8333300003030
  | 0, 11 => 0xfafa0000fafa000000003333ff550000ff55ffff0000ccccffcc0000ffccfefe0000fefef0f00000f0a0ffff0000a8a8
  | 0, 12 => 0x5500000055ffff0000f0f0ffff0000ffaa222200002222f5f50000f5f5ffff0000fcfc003300000033ffff0000ff00
  | 0, 13 => 0xa8a80000a8a8ff880000ff88ffee0000ffee050500000505ffff0000fff0ffff00005555000000000f0fffff0000fafa
  | 0, 14 => 0xaa880000aa88ffff0000ffcc0000000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1e2c296404540944042c29341a0490541a0450541e2c50541a043054224030541a0430e41e2c30e4042c50e41a04605416282894100430740218284406080804
  | 4, 0, 1 => 0x46050541a5c30541a042964
  | 5, 0, 0 => 0x644b861ca182a5129151810c151283040450e53c0808642a446810c154f020215029a021828750644b8c0aa78f810c154f020214b28302742965040430538a08d810a59489a0214b28332043055
  | 5, 0, 1 => 0x60858a0aa440860ab140860a89228302182ab506440aa0aa781061c9540860a25329e0460305506440a90aa780860a89489a2e182aa80404305506080a70aa787810a5941060a9532831e0430e5
  | 5, 0, 2 => 0x3cd80860aa0c30e4a2541820215aa820c392a4506080b40aa0c0860acd48810c15328322042b2562080852ca780861c2541910c1582820215796506340860aa0c78b0c1541ae02302a8202b42a65
  | 5, 0, 3 => 0x3c2c30512a0c08c0a894f013a182a820c397a55063c08a0aa681010a59410b0c282a82021872653c440861ca0dd010c154f0202e42a810c384a45060808e2ca080860ae14f1102302a9e04dc3055
  | 5, 0, 4 => 0x27430548a7810a0a9541827a512a8302e42895021872f12a680860a8941912e14a2910218724506743054aa0c0861c894f0202f4a28302f4e9450645e0c0aa341010c1548811815228304042bb5
  | 5, 0, 5 => 0x40430558a440861cbd4f0114144a9e04182c350605e9412a0c0c20c15418280152a83040550550405e9448a085860a99608202282a9e0406005506085852ca6c0860a254f0f0c152a830405fbe5
  | 5, 0, 6 => 0x3c4408a0aa44d01181541060abd2a832320305506440bd28a0c1010a8141910230729e0404347505180861ca080860a9962820218729e042c30e5040600548a8c8810c154f0202b42ac422043055
  | 5, 0, 7 => 0x6440c00aa781010c3941813a18728322064855046c0861ca44d010c395d010c1532801a043054003c5860a83c0860a994f0202302a830405c8e5063c0852ca0c8970a59400216282a0202282a65
  | 5, 0, 8 => 0x3c0429612a440860abd65010c144a83040600e50608085a0a0c101293d4f0203382acd04043055040460548b308810c154f0f0218729e0414b255072c0860ea78101143965020c152a810c157895
  | 5, 0, 9 => 0xaa080860aa8c1010c1540852c252283a804307594440860aa786810c154f0f16182a9e042c505504069861ca0c1370c1541852c944a9e02182ab506080d21ca78101a21541052c95228822043055
  | 5, 0, 10 => 0x3d580860aa79d010c1548810a59229e040471653c44b860aa0c0852c8965020218729e04045055340808c0aa44b9b0c15541102182a83040460e5062c30512a0c0aa0a8941010a59329e22042965
  | 5, 0, 11 => 0xb0080860aa0c1015a1541811c584a9e04043575060450512a0c1060b0d41011c5922912e182a45065c30544a0c09d0a51418f0c152a830438b2553c3c08a0aa08d810a51418214152a9a040430e5
  | 5, 0, 12 => 0x3220471653c182a512a0c08c0a1d41011cbcb283220450553c0808526a09b860a994f02b2182ab10404305504400860aa7810b0a5941910215aa83042c30e5
  | 6, 0, 0 => 0x3c080bd0c1581822e0429660605e9d0c1581829004305606080861cf9818202187166b80c1010c39801e04042965072c101801581db040430e6000c1010c39658202182a46820c1010c15804a04043055060ad010c15818202182876
  | 6, 0, 1 => 0x605e860a25818202182a663c0c8810c158f02be0430560405e860a91819196043056000c0852c2540020214b24506080860b7981827a182a5606080851c598191045c3056000c1052c95419102182a263c0c0860a2581dd04043056
  | 6, 0, 2 => 0xca781010c1580030404505507508810c15818202182e46077c0860a25819102f43056057c0860a918f03040430e606b81010c15800322042965072c1010c398182c6043056c40c1010c15818202182e16c00c1010a59818202182d76
  | 6, 0, 3 => 0x60af810c398f02021828e622080860a91801e04182a5506080860a898f022e0430563c0c10b0c15818202182cf6045cd810c15818202182e7606080860a85818202f430e63c441010c15800304047165cc0c1010a598003225c3055
  | 6, 0, 4 => 0x76c1010a5980010c144a45000c1010a594191021860563c0c7810c15b01e0404305606043051c258f0304045056000c3054a2541010c147246065c0860a2580020c152a45045c0860a91801e02182895d0781010c1581820c147256
  | 6, 0, 5 => 0xc0860a89489a0404305607501010c158191021828e606441010c39b3030405c85604043051cbd818202f43056d40c1010c3981910404605606080852d91818202182e9600080860a99401e22043055b80c1010a59b00304182a56
  | 6, 0, 6 => 0x6083052895800302187095cc0c0860a2581cb0404296600080861c917003220430563c080860a51b58322043056000c1061c95418202f429460608b810c39801102182a453c080861415801e040430e5cc781010c15a09e04043056
  | 6, 0, 7 => 0xc10172154002021872f506440860a1db2830404305606080bf0c39818202182b0606043052825b50304043056000c8811815418202182ec6c00c1010c3981010c14a246007810b0c154f0202182a663c0c1010a59a50304043056
  | 6, 0, 8 => 0x6080860a3981ed04043056b80c1060a95b303040430e6076c1060a95801e0404505506440860a5180030405e9453c080860a59ae1e040430563d6c1010c15801e040430550044d010c15418202f4296606080860b1d8003220430e5
  | 6, 0, 9 => 0x6b88810c15b5830404305606080860bbd81810c14b0960608b810a5181820218a0e6b80c0860a2581010c14b246d00c1010c1581ee04043056000c10180156d8202182a46060af810a5981dd040430e606083052c95801e1e043055
  | 6, 0, 10 => 0xf0304182a56000c101181541910404296606080860bc98182c60430e6072c1060a95b8830404305606440860a59ae03220430560646d810c158f4b0404305606080860bc1818202fc3056
  | 7, 0, 0 => 0xc1060a9541822e04305600781010c15419104043056060af810c15818202f43056000c1010a594f0304043056072c1010c15818202182966b80c1010c1581db04043056000c1010c15418202182946000c1010c39730304043056
  | 7, 0, 1 => 0x322043055c00c1010c1580030218289500080860a914182021828e6
  | 8, 0, 0 => 0x304043055
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf3c44535c7f19673cf1114d001ddd65ffff0001f909f84b0d03cf477e1b8f9
  | 0, 1 => 0xfc84442418777597ff1114d71e06598c3404111c7f082600dec0f6ffe2229a
  | 0, 2 => 0xe3f8fbf8380e698fcff114d71e020981c07becfc7808263ff13ffd71fc2098
  | 0, 3 => 0xfc84cc25fffe8a6bc21330900005f67e3f80001ff880003f21ff39e1a06188
  | 0, 4 => 0xe3f8cf3e00017594f2fc30b80007fffffff000a00760017cf111090e038202
  | 0, 5 => 0xc3b0001fff9fffb8fe3efe80007ffa037b0111c7f796778fe32cc7fffa29a
  | 0, 6 => 0xc340fbdbff89efe87010d3171fde5fd03780318387e699ffffc1010e038203
  | 0, 7 => 0xeffbfbfa00711413cff33cf71e07df81c043405f909fddf8fe30c400007dfc
  | 0, 8 => 0xf3c441119ef60003f2fc0007fe200003cbf0425e7899e6bffff3cf71e06498
  | 0, 9 => 0xc0330c3c7f19263fffd14d7ffe0000ffc4fd35fffe82638f032cc71e079f8
  | 0, 10 => 0xf3c44131f909e84bfffc101ffe27ffaeffb000186f196338fe30cc0e039860
  | 0, 11 => 0xf3c4f7f40000698ff2fffbbffffe59cfffcff3de7f9fffb0d03c447fffa098
  | 0, 12 => 0x3b02cbffffe7a3fffff4d08020202cf7bfbdbfffff7f0000c030fffffe12
  | 0, 13 => 0xe3c04131ff89fa6bfff3fcf061d8405fffffff5ffff7594000030bfffffbfa
  | 0, 14 => 0x1e7888a6bfffffcf000001ed
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x510055414df11471473555f8066801fffffaa81f841f8036c4bdf00465105c
  | 0, 1 => 0xfc20fc015c655503fccbff053184500db12f7c14df114700f7c0ffffffffff
  | 0, 2 => 0xfffafff8b20eeb8ffffffff8064001c590775c74c611403fccbff07ffd7ffc
  | 0, 3 => 0xfc20fc01ffffffffd08370000002aa3fffaaa81fe655503f08bf206d897be0
  | 0, 4 => 0xa6f88a3e0000000093b420f80002abfffffaabe019a007d47355002c83bae3
  | 0, 5 => 0xae32aa81fff5fff29be228e00002aa003df03ff4dfb147e9be22807fffffe0
  | 0, 6 => 0xdb12f7c1fe65ff816409d70537d455c03dd037eb39eebffffffff180028003
  | 0, 7 => 0xaefaaab94c611403dff77dfff997fe059057547f841f8029be228000002abc
  | 0, 8 => 0x51cd5541fe655503f8caaa07fffd54024ed083fee61be83fffffffd274441c
  | 0, 9 => 0x80220814df11473fffffae7ffd5540fdedfd7fffff55729be228e6ded7bfc
  | 0, 10 => 0x51cd0039f841f803fffeaa1ffffffffaefaaa814c6114029be228e2c83bae0
  | 0, 11 => 0xdbdff7fe0000aa8ff8cbfa07fffd55cfef8fe39ffffffff6c4bdf07ffffffc
  | 0, 12 => 0x2120281ffffff83fffffffa882aaa3ff32ffc1fffffff0041c071ffffff40
  | 0, 13 => 0x51c85579f9d1f873fff7fdf92100400ffffffc1ffff5500000000fffffffff
  | 0, 14 => 0xa190a873fffffae000000bf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 115 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 115 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 115 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 115 then wireAt i else 0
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
  | 4 => 15
  | 5 => 184
  | 6 => 227
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffeba2b1f51cf422f4427cd1f1a4fd49cf3474b8a0342e398d072fd08615b51e72e67969665447c363695d4f3da7e5623d9eb2dd1d3d4f9b16d55df9
  | 5, 0 => 0x55b52d285550554854070b67534e978e509d8917508c8805500522014ee863a64e69fea14bfc22cd4a24966349b63bc448dd25c248c8fdc348b2612945bf42a24422852443e3027642c4c11242610c213b576e79379e655b35a2d59334bcd0363370cdf6317c3f7c2de775952800360324725124230353b722fc8feb21cebffc20d9ffae200db3c71eacaabd1e8492181e2cc11c1e0a5f821dc192ce1c90039e1b8af34b1aaa6b271a720e0c19fcdcbd19a50bc1183d1b92171b592b165fe77314ef6d5d11fb318c110429720f49110e0e10540d0d5482940c678d7c0ac925d60a9c37d007e7754f0636e40f058fe4650489093203ad3179035bd33d023a23f0
  | 5, 1 => 0xb46b391db4505e97b2ff0d51af1b22fcad704cb7ab8006afa871aa27a835d8cba3ae2370a0724e899fbc9ef99e184a1e9d40efe598fa57c196e54ac996a6f38c963c5c61954fc74a94c31c5a946490149437d5e2925e347f9185cfda9136cd7f904696a98e1187bc8c6ecb2d8c322c8f8c0fe4ea8bfa6e688a79b95384fdd62a7da9a3277d99b6167d3d64517ce331f27bde9db27aca8d3c79ea0f38770e328a74b2041f742cdee97026a4b66d20bcd16aa67e026a11d4646935906968ad7a386813567f67d2b18066ad5340665f90e9639e2a3d6347649761e65710611226aa60df8e6f5e81c4ba5e48c2075daa2d795ab8edb05971f92e561b356955c768b7
  | 5, 2 => 0xfed4d303fc6c44a5f4051e9bf2e99ebdf0e9e843ee82b5e5ecf8ab4aec1bcf77eb8d48c3ea19ed93e7fa08bae7b08ef1e6574a84e4bfd567e44287ece0e3001ddf4d8796df1b5c5eddfd62dfddb8521adbfd3be7dbd590bddae94b24dacc043bda976febd975ad84d81b3b5fd6413f02d24569e3d0eccf44cec1e1d5ce46f87ecdbdb488cc33711ec6db4152c6bc0390c640d33dc60785d2c4efad0fc444ff07c3440cb7c0de7469c0734fb0bd7bdb4ebd2214a9bca066bcbbdfd1d9bb225e2fba713e71ba4f8cd6b99cb93cb9844959b855a192b7b460ecb625d094b55e8a67
  | 6, 0 => 0x53e31fd350d3c35450ae33c75014fdb04fc8a2854c7768a749ad0c0e4970cc8e463cb7eb460f770545dc8d81443e8d7143aa6ef042be05b73f84ea353f42ac8c3eeadb903c6da0a33c08d0233b576e793b28c1d23aad94143752c90a37397a4e36ca86e63645a90033ec86d533214405326e65cf2f9f757d2ece6e812d8b4cfd2ca0dbd52c66de412ba0e59d2ac37c4c26cd203e246b0ba322c0355e22bc7a4a21de4b0821c360111dc192ce1db20a241bd883b61bb76bd814f99a1c14de6d04140214ae137fdc2e12a2c9fe12550207117b9b0a112d08c50ffda3820f1d1a690bf0396e0a53b1a809e86dfb09c790d60628cfec058847cc05616d1d05427a1e
  | 6, 1 => 0x92c26ce3915af28d90385f258f977ff88f6d2d8d8ebfa1028eb098a68e7b60388db76d598d9cd6c78bed52b38b0d15b98a37eba78a2872cb8a25308787659d58870a39e186541219855cdd6b82e9254a80538a1c7ffebd7f7fec20777f3856a27dd631057b86ccb67b34c34d7a2ae74279ea0f38794e7baa78fd1a207855a13876c9c3f57620d9db759fbe6d71f6c4626eb024076dadd9d66d13ab906cee0d7a6ce5626a6ccdcd166bf371d96bca2ef06b6a5fa76b4aab856a6fe81767cd6ed167a88b0a67219c7066e558d165e053f86199633c60e5074d5f507eba5ec168625e850c2e5e2afcce5a6d65e85929e4ca578aea2555d9e0475580c95555659c3d
  | 6, 2 => 0xdb51547ddb303c9fda8bdfaed975ad84d628af5ad4683e24d3ae3228d37ae575cfc0bdb8cf0cd2a7cef53eedcec1e1d5cd6708c2cc8bca60cb56f506cb17515ecaa52767c8a5e75ac6174aa0c4efad0fc38269b2c20ac5b3c13068fdbfbf85dbbdcaf761bd1a7810bcf39d61bcaa8a54b9c6c625b942854cb8b5244fb79f8e82b751b9acb716f59ab6522288b0b497b9b0165ac6ae962dd4ac6dc0fdab087c5aaa0e7879a892be35a8640d78a7be4e76a568b28ba3abdce0a3a686d7a37fac28a2db35a4a145a79a9fa9b1759dfb7ec59db35b619d0893a99aadbadb99c77b5598cbe07998c5d9dc983672419812195e96ac916196a050c794d83cf5934b6f31
  | 6, 3 => 0xfe6d716efd811e5cfcfb5a7dfae0e8cef69f542df5a92930f3adac55f365579cf34f8eabf2e99ebdf1ebed43f0e9e843ec8120f5ec497a95ec224d2aec19ac9ceaf55d81e99dd526e9475e4de8457dafe645f105e3f90e85e36264dde35cd0e7e34654cee23b017ee2354b11e1ccd6d3e14790c3df321008deaec489de5a4849ddfd62dfdce2d1c8dbed0874
  | 7, 0 => 0xec19ac9ce2354b11db303c9fd37ae575a7be4e76a2db35a47f3856a2578aea252c66de4114f99a1c0bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x102040021040400200808008410200190200000084000020081000841000000000400324408000308080002101000142000003840000020808000e101000000020001840800030800000e102000142040002840400608800000210200000000003044040000001800c410060988401043048021060900c20c1200
  | 1 => 0x104400000608100004102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3000081080080082081000
  | 5, 0 => 0x4c91954d24cc5094ce49140f38524d30b2852442481c6144
  | 5, 1 => 0x1db34115a11b3da68f3981da2056581d7205356157485595
  | 5, 2 => 0x14944f3985cc28434574740634b24514d3d41ca5477095c6
  | 5, 3 => 0x5c55c925419421e20579a20f35410714f1d8582248496746
  | 5, 4 => 0x7506454c61c74853401d73c509235f6974083895551d14d8
  | 5, 5 => 0x2ca1c75d76976965103c55e08573da1e078f
  | 6, 0 => 0x3471d71471d53143cf34d5c53872d75d73cf1d75cf1471d7
  | 6, 1 => 0x1c51c71cd1c83cd40f5cf1451d73c728f1c758a1471875c6
  | 6, 2 => 0x24c29489d50d1873d75ce1d758f2c91c83c75d73d73c7385
  | 6, 3 => 0x1c52453d33cf1c73d648f1d73c73c74051d74c75575d23cf
  | 6, 4 => 0x3c96975d350f4942cf6874973c55c520f18f1d21d55c93c5
  | 6, 5 => 0x1c75d76975d76934073d61cf3da1cf1d714e5c71c74c71cc
  | 6, 6 => 0x1da4071451cf5c724f1ca64f5451d51c718f14f20f3cf157
  | 6, 7 => 0x75c5
  | 7, 0 => 0x1cf1d73cf5cf1d71c7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 3 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_192 : ∀ i, 192 ≤ i → i < 205 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 192 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 205 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 173 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 173 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 21 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 21 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 0, 16)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (9, 1), (2, 3), (2, 18), (11, 3), (10, 26), (10, 42), (24, 16), (25, 17), (27, 19), (24, 26), (27, 26), (32, 33), (32, 48), (41, 33), (34, 35), (34, 42), (34, 50), (43, 35), (40, 42), (43, 42), (56, 48), (57, 49), (59, 51), (56, 58), (59, 58)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 10, 10, 24, 25, 27, 24, 27, 32, 32, 41, 34, 34, 34, 43, 40, 43, 56, 57, 59, 56, 59]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 26, 42, 16, 17, 19, 26, 26, 33, 48, 33, 35, 42, 50, 35, 42, 42, 48, 49, 51, 58, 58]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 5
  | 5 => 31
  | 6 => 13
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc93a5ec1928eba193580e7301bf857691a0c7874
  | 5, 0 => 0xf6a2fa9dde970eb3ddc13115d0fd7416cf7a8456c9e93b37c465150fb0e3cd33ae96ff96add9cbf98d9da83e87103efd7d3bef65774fc68e58f87f21518fca974581d4053e191f7b3de31ac032f551bc327ba01b308138b11ce6d9fe1c2b91e01aead1d11a8e1e560c4771970921c38608b4e6c404debd0d04ce12e1
  | 6, 0 => 0xff8168a2ff13f26acf7e460ebc079af2b5f0be62987c99cd9113e54382cd38847a230fa45bafac8c3d5622632bc847700d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xb0b0b0b0b0b0b0bf0f0f0f00000000f0f00000f0f0000b0a0b0a0b0a0b0af0f0a0a0f0f0a0af000f000f000f00c0c0c0c0c0c0808a0a0a0a0a0a0a0a
  | 0, 1 => 0xc0f0c0f0c0f0c0ff0f0f0f0a0a0a0a30303030303030300f000f000f000f000000005050505f0f0f000f0f0a00f000f000f000a00c0c0c0c0c0c0c0c
  | 0, 2 => 0xc0c0c0c08080808f0f0f0f000f000ff0f0f0f0f0f0a0ac080c080c080c08e0a0e0a0e0a0e0a505050505050505e000e000e000e00c000c000c000c00
  | 0, 3 => 0xf000f000a000a0030f030f030f030ff0c0f0c0f0c0f0c101010101010101e0e0e0e0e0e0e0e000050500000505f0f0f0f03030303300030003000300
  | 0, 4 => 0xf0a0f0a0f0a0f0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x28220040c92004183087418508440c20404
  | 5, 0, 0 => 0x185212314e142400538520031450885c0558520031550c2200518509401461424c051850923546142440518540031460c240051853c0314e14200d5183200314508800b5
  | 5, 0, 1 => 0x509f2005185080794614034c518575001460c200d5645080354614201c558508801461421c051856c0314608801a518508f0159142200518508061461424125
  | 6, 0, 0 => 0x18508800c61858022006006142212500e14220051857422006006142400500614800c50060c22005185088400600614200d518508800d60061426c0518509b2006
  | 7, 0, 0 => 0x61422005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff1fe4ffff8003e00f807f89f24fd13e49fe27f92978a105a89624
  | 0, 1 => 0xa5ee9f7fffd891687583807601b00013b7fe27c93fc4f9252f14f8
  | 0, 2 => 0xa5e2841fff806fffff9252814e0b512dc895da76ed44b7252814e0
  | 0, 3 => 0xff12c48b5fac7fffcffe2506903b5f2df805d836ffff583ad08b04
  | 0, 4 => 0x7f89fe4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x393ce5ffff8203e22fa9189a62df9bfeff8c863039f8e7c189a62d
  | 0, 1 => 0xffffffffff9ab46071839cde73f00032a5fd97f4b190c6073f1cf8
  | 0, 2 => 0xe7e0951fff9efffffffff3b1ce8f777ddb9d9674b190c6063218c0
  | 0, 3 => 0xc6401007379cff9f8e7c0404102f7f7dfa0c80203fff1c38000000
  | 0, 4 => 0x7bbbeed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 50
  | 6 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffe94be8f9565e14f845e756f0dd32ccec490353ec442cc4e5ece2a2e3bde09ae296860de1f31a5ad8cd81a8d8cbbff0d88f1b14cfdefb5dcab5e48dc254b1d3beb0c851bb78fa15baebfd49b20bb53ea8e45ad4a576a76f9f931f3a91fffc538b9194f98587c4927c8380467c70f5d174bf188e6e74fb2e6d3819ad6a16636e670c46a455c1b3dc55a05f764d507cb84c9a5972434df46743491dd831a80ded2fd272bc2f4793971ec0079b175753111598ad311390a3970f0260ba0e2ff8a70910a65201c0a8d1
  | 6, 0 => 0xebb17d13e4fac21bdf9b2bafdd329d31bc640ccdbc5f363ebb341e12a967b5099d544d899545ce889374a8b28c1e741e89a9dbc07d6da21878f12a1a771306257407ca1a6ecbae436cb2dc48638b81de4638bc0343cbfcf338da78c0104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100c110184101411000a101000000610100002021008410002101000010a100c110041101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xabb47db8769c5ba60967787652543210
  | 5, 1 => 0x145277991e7e777cde
  | 6, 0 => 0x9333773399999333399997333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 31 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 31 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 13 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 0 = true)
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 8 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 8 := S_59.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_60

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (4, 20), (4, 36), (6, 22), (6, 38), (10, 26), (10, 42), (12, 28), (12, 44), (14, 30), (14, 46), (24, 16), (24, 26), (24, 28), (32, 36), (32, 48), (34, 38), (34, 42), (34, 50), (40, 42), (40, 44), (56, 48), (56, 58), (56, 60)]
def r1sG : List Nat := [0, 2, 4, 4, 6, 6, 10, 10, 12, 12, 14, 14, 24, 24, 24, 32, 32, 34, 34, 34, 40, 40, 56, 56, 56]
def r2sG : List Nat := [16, 18, 20, 36, 22, 38, 26, 42, 28, 44, 30, 46, 16, 26, 28, 36, 48, 38, 42, 50, 42, 44, 48, 58, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [61633353486364]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb88e7d9f90cbb5b285d3f3cd1a3d9d91
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaa000154015401540154000002aaa80002aaad555555500000000aaaa0000aaaa000141414141414141422222222222222220055005500550055
  | 0, 1 => 0x55555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x362185736215462155432105
  | 6, 0, 0 => 0x436215
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff8007c1ff007f1fffff8000e038000003cf01c19e40f803f
  | 0, 1 => 0x7fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffed1bf006d1551ff8aa8e4baabc8b3cf13c59e44b903f
  | 0, 1 => 0x7557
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
  | 5 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa92b75249e7b792b92d509b3482da8f118057e220c99170a
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x15
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (9, 1), (2, 3), (2, 18), (7, 3), (11, 3), (4, 5), (4, 20), (4, 36), (7, 5), (6, 22), (6, 38), (9, 13), (10, 26), (10, 42), (12, 13), (12, 28), (12, 44), (15, 13), (14, 30), (14, 46), (24, 16), (25, 17), (23, 19), (27, 19), (23, 21), (23, 22), (24, 26), (24, 28), (25, 29), (27, 26), (31, 29), (31, 30), (32, 33), (32, 36), (32, 48), (41, 33), (34, 35), (34, 38), (34, 42), (34, 50), (39, 35), (43, 35), (39, 37), (39, 38), (40, 42), (40, 44), (41, 45), (43, 42), (47, 45), (47, 46), (56, 48), (57, 49), (55, 51), (59, 51), (55, 53), (55, 54), (56, 58), (56, 60), (57, 61), (59, 58), (63, 61), (63, 62)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 7, 11, 4, 4, 4, 7, 6, 6, 9, 10, 10, 12, 12, 12, 15, 14, 14, 24, 25, 23, 27, 23, 23, 24, 24, 25, 27, 31, 31, 32, 32, 32, 41, 34, 34, 34, 34, 39, 43, 39, 39, 40, 40, 41, 43, 47, 47, 56, 57, 55, 59, 55, 55, 56, 56, 57, 59, 63, 63]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 3, 5, 20, 36, 5, 22, 38, 13, 26, 42, 13, 28, 44, 13, 30, 46, 16, 17, 19, 19, 21, 22, 26, 28, 29, 26, 29, 30, 33, 36, 48, 33, 35, 38, 42, 50, 35, 35, 37, 38, 42, 44, 45, 42, 45, 46, 48, 49, 51, 51, 53, 54, 58, 60, 61, 58, 61, 62]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 102
  | 6 => 748
  | 7 => 875
  | 8 => 213
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2757097406b885f3153d879197b6d6a
  | 5, 0 => 0x85a85e3b850db8c184308ff882dd905a81d11e967df05a8f7d5efd807c2526787893437676c80f5f7577cba26e784c6c6c5575ee67148a6366a01efa653d4305627beccb5f2c72295ad948b2590e5e755765150a5711d43257047efc56320efb5015d0a64d8c2aba4d698303484c917047287f36458d3c124562c2a043f6adf740ba5b3537c67fe33798ef1f364ed47634d9255233761718321499363200612d308de4252f5014272be24d792aeb06162a17196227b3bef623ceefd422c5b9881ede97f31b428f8b195e22e1182783af115c1e1811347a5810d2aa1b105e44790e6428700c3dfa730a30264908b887c7072d7fa805b1fb9d0338ef7001aaa4ed
  | 5, 1 => 0xfbc284d5f7e7a549f133eb27ec08fa79ebe67257e6dcc485e6948e97e41b6e4be2b83ed9dccf65b6dccec271d71df9d7d028060dcf2bac3accf0d5f5c9ec12f0c16530fec0ef31f7bdb4210ab9993e85b7960d56b2d46f37b1d69598af9a6291ab313338aab4ee83a4da2448a30ef031a22682d7a03c0f959e2e42b89a17e84d91fdc5f98ee2457d8eb4f0cd8e240a168bd2d15a87190647
  | 6, 0 => 0x1516a7241510404e14961f4b145b9e90143c9b2513e1735813836b861356364c128f745b12881a8e1263013512293be810c7aa0d10a4f0d21097cd1e10391b980f90d46e0f6b3e1a0f0a27cb0ec17f380de1bbc50d325d420cbedc930c8ef4fd0c7160a70b8961a60b5ef9fd0ac0f7120a624e410a2aa9f50891c0c107dcf84707523a7907425b64073dd90307198c070714498e068523ec065a7c41065432aa064c1777064a3658061c21f305fcea2e05d4608f05bb55e40592d5d504f6cbdc04a07c490480ac8b047424a0044b9f5b041ee46203b2984c0356b2b30354b11302d08e51025c4a6501cb73d401b9a7e101920f540186aede00fd5b0d00c328a9
  | 6, 1 => 0x2ec8bccf2e8f69122e8424de2e72f1972deacdfe2d4875a32d1476652ca14f1b2c0575312be333822b6da0042b537dd028f54f4928d9e7782895e7c1284fab9227e724c627a618b326af08762669714b264b52d5260e5de825f666b725364fd325307455252cbe382485c12523620fd722df515a2264068622309f71221ea15221b2ab7a2198ee8321549f96209f0f8820765c631f28aa0c1eeef14e1ed500d91df55dfe1db29e951d823a411c2d9b141b60af931b1ee1621ab22b401aa60d031a97ec0a1a7034d519f3366419e5349f1960f408195c32831909367c18f04f9318ad573f183800c117e9ba9a172553cc16d4854416b7a14316b0a9e515635e1a
  | 6, 2 => 0x4266b5fe414ed75240ff1b9840dd001d40cab49040bfacd340aa35a53eea3f7a3eb5b9593eac28133e58abd83e46f7dd3e1831d83d8865b33cfdf5db3c20b6c83a185d583a151ed139bbb86639793e1438dc259538d5538d38d251cd38c088fd387b52bb38703183385787043838086937f6baf537be5c9137a4fb223793922a377f1290377c4b013742e02a372b775d366c7a7936479454358f01c6358890f43574ba8835694cf234457b4334431618342eceee33d2e1483399f6ea33783c74335b2a6032e7554d32a275493296b018327ae4c032530d6132367b113218196131f0b7b331ae91a8312d4cba3035213e2fe5e29a2fab79f02f9ad2e52f84be3a
  | 6, 3 => 0x54af0e26549e58dd53b3fed55399d207531093985310890252ff6e0452da749952b4fe7152a372b3523d4789518492725176962751477922512a565f51181bf3511038f450f60d2f5090aed15088ef9950661b2b505b861c5037d5504f5fc6874efbee5a4ef039a74e345ab44e2921dd4e1d92c44df8ac9f4d5459134d40d2d54d25d2d34cab99e64c5a92624c567dd44c2e25b74bf6938e4bce92bd4b6f8ade4b2681e14b0c42ab4aadcc0f4a03747749c91b13491065fc48d3e5174802432547e2f60f47772a6b468d86324673aa3246717ba4465d31f0463ede2545fe515444961f534464a0f94447569344095bfa437548f14374377242e0d88d429d2d7d
  | 6, 4 => 0x6e1800ed6e0864456dd256d06d9f2c8e6ce805ed6c0f873a6bdf75a96b6529886b3527e86b31204c6b0e9ca46a5f12aa6a2a395d6a1764a469ee5fd469d4a2dd69a65d936817337666ad06a5665c1d5e65fd309065b3379165a4a355658e70df655c20c06543eb24646f3b916452eee46401622163282b2a630f5ac562b75d286205b40d617a335e611ba7c460dadb505fbf1d465f5100715ef85b555ec94edf5e7d5be35dc4a6cc5dbb66255d4bf4a85c8f905e5c0372ae5bf62e6c5bf0e2135b154c895afa0feb5a91f0d85a4b5a045a030bc759b8c20b592256a458ac01c6588b8e4057ec3f1e57362fa757209e075704759856d119275687184b555569f0
  | 6, 5 => 0x84d8e24684d838f8844caf0383b9ab618355f6a0833bb76a828e4d33822522c982102af581f177ee8183f78b811e3cd280f629dc80be1f9880b895cb80acee217f8b41727f57746a7e8aaca47e893c277e73e21c7e6af5f77d3628a07cf1dfbe7ce931207c85c9b07c6db41a7c3a4d767be4b2147bce5d287b99d6aa7b5b7eb27b4fd7087a68757379c1fd5e780473cd77f48d5277f3f71977df3a8e77bf86987784f4797720ead276a973a0764faa81763e88fb762e742e761078db753858c6750c777673982f13734088df730619a172b85c7672ae08b571ce206471afb7b5717ef87a70c7dd2b70c73975700feece6ff956066fd46fe16fa203726f2772f9
  | 6, 6 => 0x9bc7d7f19b7473ee9b44c4569b1678219ab3b8499a5e5f7d9a2cc2f19a1437a999d68c8999d63b1499b8cdae9956517b993e06db988536e2986e02d1980a377097a5c55397585c8c973c59bd95ce8733958244889501486494f6d46094916d8e946415e892d0317092694dcb92199728920c584d9132d326906008bd8ff6cb368f346e288f247c9e8ef20bf78e4602348c4a8d688c41776d8c34c73d8c17b9038bca23168bc4df168ac192d28a7c6ced8a6974c189f2f6b889d8b782890668ea88959353888a45368888c9e78878f57688626c7d882dea37880d348287fdd8a687bda2ef871aeaf286bf5bc385b79f3c8574044b856937768527acbc84f73d88
  | 6, 7 => 0xaf226316af0b6a2aaeef4df7aedfb14faec6a7f5ae746121ae247543ae03373dadb731a7ad99deb4ad7f9f7ead471b42ad37562dad26a5bdac251fbdac152e33ab9a4c18ab47d87faae854b7aade2cb5aa9a0276aa54b8b8a953d7f9a8cca4e4a8bad4aba8a72469a83f638da827425ca81fa70da7a25f84a796b7daa6de02c3a61666b6a5f71a7fa5d39424a58b3d9ea44b549fa3ebee37a3820f24a3558638a3505cf0a335c445a2699332a1cb0f30a0e47a61a056116ba046a8359fa621f09f9cae309f9bec229f4029f29f261e759f0e15a69ea98b7c9ea470569e6efa3d9e16c1129db8a1379d4a01b59cfc94029c8951439c7ebe1d9c4438b59c1a15d6
  | 6, 8 => 0xc178edcfc1482936c1378da0c10cd7c1c0dc9fccc04d5d12c03f98f2c0260e03bfd047a1bf855d01bf47d025be651485bd9a1637bd5b5e23bd57217bbd3387afbcf58462bc7dfd5ebc110840bbb1fe56bb390de7bb390764bafa8cfcbacc42f9ba694f48ba393db7b995d572b96dfa1fb96833b7b9181cffb90ee01ab8a03c6cb8908ce4b8629bb2b8586234b81f1412b810243bb80f60fab80729b6b7d0b27ab7c7d787b7bef3c8b78ff7f0b74d046db73d4a6fb6fa81acb612a53db610b652b545d37cb5112515b4fae905b4c49e28b43e0a61b434601db4289a6db3c5e0e1b2ae268db219bac1b1e7e448b1aba841b070e369b010175aafe39693af94e33e
  | 6, 9 => 0xdb8364c1daf6f831d9e2ecf8d98d7fbdd928c7afd9017645d8bdf00cd895b518d8679330d84cbec6d826e930d75a3a02d6e371dfd67b5753d665f00ed4ee053bd4ba9f6bd47bd6e4d42f15a9d37051c0d32ea8eed234e1e1d1d21e70d1a3d895d1825bb2d1196959d1194c02d10788add0ed351fd0dc5009d06aa15ecff05d03cf5b62c0ce5b800bce57f5c8ce033d02cdf0f175ccc23d60cc9c2c20cc91a8d6cba49ca0cb488dfccaed16a4cab245f2ca891ab6ca7c6941ca52e1a4ca0ff2c2ca077193c8a93082c821fbb4c7e5294ec7d2ddc1c7d21250c7c12fa5c666f5d9c5b44f88c5aa742bc5a72840c5139bfac3090e59c2f72d50c2b8294ac1bfe01e
  | 6, 10 => 0xeed27a2cee9e00a2ee948a2aedacd7d4eca12b2dec943de4ec66766dec4a9ec2ec2cef2febf31a94ebf11fefebbe954aebb30888eba398c8ea9e00c3ea28da72ea175907e9fdbef6e9e0f709e99cf2e7e98336bbe80c12f6e7dc9449e79012cae70f557ae700a457e6c74677e663ff7ee5d99f92e5920777e5562cf5e5047a42e43f4e1de37a83dee36f4ae3e34e74c9e340e03ce2db15eee2d45de4e2cc79ace25f7bf2e233c16be1eb2b82e1d3d406e199eadde1501be9e1239367e0b96b56e0a750b3e08a74bae0540f4ae01117b0dff989ccdf7c5aefdf1ef9d6def5075fdebb27d4de8f65bdde531a01dde3c923ddb72328dce0cb8fdc760e96db8b0553
  | 6, 11 => 0xffbd2b41ffbb1f3affb73292fef5d706fee91198fe6d518cfe1444fcfded5b0efcfbd507fcb18230fcae1f15fbc2e8b8fbb6a742fba043f4fb2061e7f9fc2b49f984ec51f8ae80c6f75c6263f713a7f8f672e939f5a8f427f5589908f5480d37f538ee97f516b287f4a14e5df3ec97d4f3347d0cf3075ad1f2f50f44f2a3692ef2906d12f239497df210c617f1c38d86f14e3708f140691af132628ef10df6bbf07b17e7efbe6d32ef6873bcef259376
  | 7, 0 => 0x1788ef501765f31f161b607615e3d4b9152b3c71151f94c714e96c3f14d1b9a313d7171313cc75ff13c0ad1d138eec7e12f5696812b894e51282c5d2126f0f311227f09d1205970511d4318c11b2f34311acec851174cb24115b2e1710c3d5a2109959ad0fbe3d9d0f230ea80eb8d46c0e75a5650d2f75e70d24a1b80c771a730c76b2fc0c26e5a30c1b94cd0bff3bca0b843c580b1cb3f40abe3b480a0eeb570a08b6a309f845db095b18e80868b13b07e56cd405dc277905dba0bf0593145d04cbd04b0483c1480370d01e0331cac602a290ac027dd2a40267060401d6166d019ba605015efc950129179e01271ba700a0b27c009978f5002f67f0001528ba
  | 7, 1 => 0x26bc23382679978f26654ab125c5372925c47209256a2da72565128125613c15254c9360251bf2aa24fed63524d5ba03246a0b8a23b559a22304dae022516e3e22460764220099e721a95e26217c89ee2149232d204119be1ff0e4ee1fbf3ceb1fa9b9161f2e7fac1ecad99b1ec8714f1ec6fb471e66677e1e3667071dcebda01d7f29a81d779a0b1d7005111d62fcac1d0839f91cf457251ca58c691c80d4d11c70b31c1c34d9931bc135ad1bb968751ba9074c1b8f4bc21b67bfdb1b13bb7c1acb72991aa686331a41e87a1a415eef1a2448241a1152ed1a07459319ea89b319dbde1c19d2c36c19872eb81948027b1929eff618917f94183ffe5a178e4e9e
  | 7, 2 => 0x38b3f817389f37ce3887ec9c386dc6753820348c37f723b837c82cde37b77bff37afb1353798cfaf373185943722863a370a73e836dc39d8359c705f35823129352f04e9350e8d4334cef71b3456a4b434107d4b3403b3df33fc13df33f7f85833e91023338eb68532d4864e32ae932832681bf432529a1c31df196d31c5019c319dee29319b7248319ab20e316ea18b3112b11d30d126633086291c2fd90f922f828b1b2f2c033e2ed106232eb366322e3d16c72e1d7b042c9221e72c73341a2b87e7692b2189222a3a66b22a20277c29f4eb2e298caa2529676491290c466228da63042874eded28641b1828198a0627ff675027e4949d271793b926f8a197
  | 7, 3 => 0x4ee29ddf4ec7e2194eac70544ea5cb794e68e09d4e64a8444e5aaf8b4d6838e74d5cf1e04d51a8794ca2cc974c42aaa44bfbeabe4ba992f14ae809a44ad05e494a6b23fb4a5726ec4a50b12f49d03e87493b37f748f220d548b14f3c46b17d45465d31f04638de1a462698db462496f045d63c9844b51c68445f21a643ec44e643c35a3743a70ae543852168433e9f8942d567a84222f01b417ae7e7416af65d4136cd1a4128248d408b7b4f3fd9664c3f899b613f73be233f5afb5d3eeea7823e6d3b833e109cd53d6a91643d5625a33d51cce33cafee803c992b2f3c83af333bc972183bbb8b303b6671ed3b62f1fa3b4ce2a93a99cd023a721d8538bdfb45
  | 7, 4 => 0x6048fec56018ea435fc4a3aa5fc218705fa384655f9ac98d5f6d1f7c5f20052e5f13a1b05e997aee5e7bfcba5e1f89135e1c8e225de0c5d75d915def5d77c3de5d16f8cf5d16f7cf5c4850ef5b8d2b325b7b41965b7034a45b0a17b25afa47045aefb7d45a9e49cd5a8e578f5a757c235a4191ed5a2b544f5a1d1ad15a0c64f759e8d94359dd319959d8d2e55949efae58a852f3578a7e975743c5bf573ab3ac56d3c255569515865691ce5e563267f65522f61055073dee549d984f5498b4a9548a60165368b9a953449f54532198d352446afd520b52db51da19ef5134b74550fece0850e4827550c813be509f8ca3507d8f714fd8380f4fad19824f87c10a
  | 7, 5 => 0x7327189872ab5f4f72800926727f3775724ad6d2724243a371cbd6c071c01ad2718e49e47146c87370e0f81a70be61217098f8c17067e71f70596b3e70499e696fd553446efa600f6ed14cea6eba55386eb288006e592ce96e13b8366e0cdb076e0026636dbbc4c96ca5bfe46c6ba2ae6c4122066b9e63df6ada9cdf6ac987926a0f594769cae70769bc6b266984ddd3696e78c46967df8c6894763168930505687c2b7f68761636685cc74068245bfc67f8e75667cad92e666f142c65df9c0164a6aa8e647d1c4764545b1d6438a620635f225d6287a97662673e916218058a620d34bc6202cc7461d9161e61c5d6cb61a3397a6197471c615be73e60ad7d8d
  | 7, 6 => 0x8758335f87347efa86db047f8636342c856cdd14847b5ba0841cbaf984189cf18418982f83ea525482d22f1d8277496d820f69b581e87e9381ca25ae81a296648182b759811d3afb80fcaa6180ef51e580df13398079644580458e7c803589637ff6c0dc7fe457a97fa9ffa17ed8fee57ed822957d7b98177d4a419d7cc2e3007c8a058f7c85c9b07c566c817c4f3aef7bca6adf7b99d6aa7b81fc207b2a79de7b103aa87aa4be5f79c7fcfc7998894b7976ef16796641d979485f67791676ee790cff8978e7d6ea78842fb17860e63977b386e2778a701c7775d73b76e30130764a9339760c05d67597602774c6b5f07439f959741ed0f2738ea2f5735d3d7c
  | 7, 7 => 0x9b2422a99b1c40bb9abebe1d9aa5603b9a4707359956517b98aa793d982a7c909826567b97e544b197a7d92797956ff496e7d77e968194de967db02696517699957a9ecf957001b39534d9eb952cb062952c1b279512f36b94872291947e4326946478b4940ecf1b936a0d26933202d29323bdfe9320dc589289a99a9203e61891dee97691bf6adb913b811e911ab41a90eb9e8f90d761b1905404da8ff0a8ab8f4a04488f3b88678edab47b8ead3fb68e8f7bad8e2a20bb8dfb48c08de86bf08dd4ebb98cc44cce8c864a1c8c833b648beb11a48be51f988bd60d088b66e6008b414eb68b1a23268adb25dc8a636ef489d5596388b6d63c888a453688080379
  | 7, 8 => 0xb0443e12b02a9b38b010185aafedb434af6de679aeb1faadae7a07f8ae65dd0aae53917dadc6d4e6acf3eaaeac4dcb4baba669f7aad1f4a3aa01b232a9b4fe63a8d0e661a884b31fa8812645a7f63e43a7c8dcf2a7778458a748a056a7021b01a6ec9c62a659ddeaa636d769a5f87e3ba5cc6a95a54213c6a4f612fca4c5f972a398ac2ea3731f65a317fe4ba22ec675a22151bea2161e2aa214873fa2096dfaa11a44a0a0f73e1fa0e4074da0a58af5a04ac804a01086a99f7703d79f6df96a9f17a68c9ee7a4ec9edab7a39e8c1cca9e6a3a109e5912e49e0d81059cf414049cebfdea9c6f54319c2770c89beb40609bd7494f9bc9b07a9b52b2589b3dde33
  | 7, 9 => 0xc10cd7c1c0bcfb74c06ea933c03f98f2c00e3379bfc62476bf1c6dbfbec1af2dbe620e8cbe543455be36b069be0af635bde7efb4bda573bcbda425e0bc7123b4bc29ef1dbbe6eea8bb7c85dabb594181bb49c479bac6d6c8bac311dfba1ffb5cba1bcc8bba179f59ba063fd2b9b1924db98452c2b9713336b9631774b95bf854b8f867cbb8f71d3cb8d8bb8cb8a2641cb83f5890b81ada4eb7c51bbdb751f800b74285a6b70873a4b57ac8adb5784485b57154edb56d2f73b5627960b5500b3db5170810b444b978b3d88913b390eac6b360604fb2e9c169b2e307eeb2bdc335b2436a0fb23383f8b2069b61b1fdac51b1d2b0c0b177d426b0e60341b0b0c1ea
  | 7, 10 => 0xd1cce4d6d1c60fa3d1356b0dd10eeb0ed0cf33b9d0436128d01d5adecf83251acf6ae6fbcf118c2ccea7a6dcce7b1babce7414d3ce5003a2ce37cc96cdf3bacfcda55937cd47fa33ccadb7e5cc0638d0cbf621bacb99d273cb90c1a5cb3c41cccaf3d0fecaaca66dca7e7a80c9fb379ac9e49c43c9a4ef39c96c3146c92d888dc8971b8cc861da35c849e1cdc80eca78c7804efec7703efcc71fc81ac7183362c6d9a3e1c69961e1c68314e4c6765b60c6478a4cc59cb00bc4f3c18dc4f09b0fc44907dec3f04a81c3d83025c38bd864c3670353c344c7bec3409628c33be1ccc2e7ba3dc2e577f9c2cf312ec26a3e8fc241f8b1c23b429cc1de7afec1a1f633
  | 7, 11 => 0xe35f8c6fe34e74c9e3487461e2f3f944e2d121b1e27b9afde2785dd5e2664f93e21dfef5e2027035e1e47322e1d5d790e1560784e14c5bb8e08ef68ee0620ad5e02e78d6dfe6b977dfbfe2c3df7c5aefdf78f11cdf597a91df04a407de90e7f2de4beef0de29ad41ddc536e5ddb45ffaddb16509dd580b4fdd2587bbdd1a26dadcae849bdc717c0adc56f92cdaf5e009da70e2dada2d9e85da0a530ad98f9349d9137c0cd8cbd40dd8bdf00cd8b9fd39d8785702d809fe43d7e7ef97d74d948cd71464f1d5be448dd4e03c33d4adf14cd429d2d6d420b052d3f92539d3f88ffed3d832c4d3d3e2c2d36d52f2d3591e27d338bdb8d30a59ccd2ca2b1fd1d941e4
  | 7, 12 => 0xf76e78d0f6cffb88f6b5bc52f642186cf628b607f6028940f5ed84a4f5e5e62cf5dbf51af5a26864f563e839f4c241aef42bd9dcf4081177f3a8a818f32379dcf3112e4ff2f21463f2d02965f1c09147f1bbfcddf1350785f0ded38df0d31038f0c49457f0296f4defe7b902efdf8af1ef8454b0ef8445f2ef37a9a1eed61d02ed94fd4aed8e5ccaed2ee0bfece05157ece046c1ec8679c4ec55144bec4ffe10ec3a96cbebdaeb21ebbfb7d3ea72deceea3d9d77ea04d650e97deab7e977ff53e976cfb1e9034fabe8e13f4fe86fe8c2e864106fe7af24a2e79d5b38e6801e89e669c3c7e5a1a41fe53dfe0ee49b8b00e48548f7e3e4be1ae3866ba8e3735aee
  | 7, 13 => 0xff4427fefee3a639fea6267efe770e46fe6a482bfe3b97bafde8e296fdb6049dfdb13b06fd6cfba0fd52bc6afcef1659fcdf1884fcd1a34bfcd05c09fccb8fe9fcc3aa8ffc967d23fc938232fc0f94d2fc051c74fc02cecffbe215f3fbca05ecfba0aebcfb5bab6cfac1fc7dfaa5118ffa99b34efa76d852fa2bdd19fa120456fa01daf8f9cdc7b6f9b38880f9592829f9530003f9008fb6f8ec7033f8cf430bf8c0b716f85eeccef84bdb13
  | 8, 0 => 0x4488eff643cfd02240f62fdf4027bccd3f0ac68d3dad5fbf3b6b92a33a1aa6c2386dc675382614fb376a4f693661bf2534bca48e33e1e4f4311f78a42fc211d62d8044ba2d2b64b72cfda1512ceb381e2bdf030a2b5379482a82788c29ac839628ca102528910cf827a4a9782781934224f1d90e2491509122b3913a21f40ce02140d9ce1c1160c61c02e4e51ac2a53e1a4426601972832318bc18ae16ed244d169ad4dc159b56a614ffc7cb141f8fdd13a260fd12a036a610dff4ad10af5719106602d20eccb7400e9e27910e62c7b30db6ae630d40c0c30cf6d6570ba05b630a42f495098a3f7e0801277906e4120e05af33680451cc9a02c40930020fff7e
  | 8, 1 => 0x8e9d72eb8c5ba5cf8c53b6888c0b847c8b02f438895dd9a1895adeb088a3b6dc868acfaf861a5c8185b3ccb1857f377784135e958130b34b811277057e67abc27d82bb8b7a51c304773a3b4c76abcfae7596bf2d7515aaed7162e77e70e422b0704ba8336ee55b736e13b8366e04382c6c66751b6c62464a6952e2d9694eed63686021f6684ad96a6722ad00668b333764d6e24c644d1520619f6a456131850560c081b75f3a646d5dece3b65db7a25f5b1760205a0f56b1555e780a5360be5f533db7de52c6dafb51b47329509f8ca35046c4424d8457f24c8d80f44a6cd03a49e5240849dfd619492e513d47732a21477294e646e757da46cd9c50449d41de
  | 8, 2 => 0xdd44ebefdb2c04c2d753c3f4d5fbd361d5e14379d428db12d3c303add205b6aad1c37e0ed111535ad0bc3a17cdef810bcd52d7cdcc2257dbcb41d630cad7f953c9ac6cdec88323f1c82a4e78c5af49adc58557c3bf75efa6bebd2cbbbe620e8cbdcab617bcc844cbba2b822db6ff2650b6c414e4b5a1bf82b18aa1bdaf359018aedcf6e2ae107fabad08763cab7128a0aa70fe3da9167547a906a98fa8fc3611a888922ba77db8c7a708bb6da64e8b36a5ef21d7a3bd12ada156df129eccf3839e9b8e0a9a8d182a993e76f198c6984897e41072978477cd967edfc8956af0e494acc95292a884949244de8392427637914b1dc6907613238ffad9b98f0950aa
  | 8, 3 => 0xff123350fb81b1b6f8efc2edf46969daf24622c7f0457ffeef2e9b0fedacebacece046c1ec907bd6eb8687baeb047504ea5d0618e76e1fb8e6a45857e4386609e3e1ec07e3cc9162e3592adce042b81dddfc13c3
  | 9, 0 => 0xf92dd199f61649e1eab44034dcc8f24bd43a869fc0a94172bde6d522bc896e54ba47a138b749d50ab158ad0f8f8b65ae8302b3d677cbd18262a89ff7448b58423e51fe3b3ba45360196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00fcf0fcf0fcf0a8a0fcfcfcfcfcfca8a88888888888888888ffffffff00000000ffffaaaaffffaaaafff0fff0fff0fff08b8b8b8b8b8b8b8b
  | 0, 1 => 0xf0000555fffff0000ffff0000fff0fff0aaa0aaa0f0fff0fff0fff0ffccccccccccccccccaaaaaaaaaaaaaaaafff0fff0fff0aaa0fcfcfcfcfcfcfcfc
  | 0, 2 => 0xcc33cc33cc33cc335555555555555555333c333c333c333caaaaaaaaaaaaffff00ff00ff00ff00ff9999999999999999ccc0ccc0ccc08880f0f0f0f0f0f0f0f0
  | 0, 3 => 0x3333333333333333fffffff0ffffaaa0ffffffaaffffffaaaaa0aaa0aaa0aaa0f0f0f0f0f0f0a0a0ff00ff00ff00aa005555555555550000cccccccccccc8888
  | 0, 4 => 0x5555000055550303030303030303ccc0ccc0ccc0ccc0fcf0fcf0fcf0fcf033303330333033300f0f0f0f0f0f0f0f00ff00ff00ff55ffaa55aa55aa55aa55
  | 0, 5 => 0xcccfcccfcccfcccfff00ff00ff00ff55ccddccddccddccddffffaaa0ffffaaa0fffffcf0ffffa8a0000f000f000f000fffffffffffffaaaaccccccc0cccc8880
  | 0, 6 => 0x3333333333337777000f000f000f555ffc00fc00fc00fc00ff00aa55ff00aa55fffffff0ffff8880030f030f030f030faaa5aaa5aaa5aaa5cccccccc99999999
  | 0, 7 => 0xcccc9999cccc9999cc88cc88cc88cc88f0f0f0f0f0f0f0a0f0f0f0f0f0f0f5f5f0f0f0f0f0f0e0e0ffffffffaaaaaaaaccc3ccc3ccc3ccc3ff00ff00aa55aa55
  | 0, 8 => 0xffffffffaa00aa00ffffffff88808880ffffffff000f000ffffafffafffafffa888888888888ddddfffffffafffffffa8880888088808880ccccccccccccdddd
  | 0, 9 => 0x5555fff0aaa0fff0aaa0ffffffffffff2222ffff2222ffff22220000dddd0000ddddffffffff333322223333333333332222f4f4f4f4f4f4f4f4
  | 0, 10 => 0x77777777fcf0fcf0a8a0a8a0333f333f333f333f00ff00aa00ff00aabbbbbbbbbbbbbbbbeeeeeeeeeeeeeeeecccccc88cccccc88fcfcfcfca8a8a8a8
  | 0, 11 => 0x3332333233323332ffffffffcccc8888f0f0f5f5f0f0f5f5fff0fff088808880ffccffccffccffcccc00cc00cc00cc00a8a8a8a8a8a8a8a8ffffaa00ffffaa00
  | 0, 12 => 0xf8f8f8f8f8f8f8f8ffffffff00ff00aaffffffffa8a8a8a8fffcfffcfffcfffcbbaabbaabbaabbaaffffa8a8ffffa8a8f0f0f0f0f0a0f0a0cccccccccc88cc88
  | 0, 13 => 0x7777000077773337333733373337eeeaeeeaeeeaeeeafffffafafffffafa54545454545454543322332233223322aaafaaafaaafaaafff00aa00ff00aa00
  | 0, 14 => 0x4444444444444444000f000f555f555fff00ee00ff00ee00ccc8ccc8ccc8ccc8cccccccccccccc88ff33ff33ff33ff3333003300330033000000000055555555
  | 0, 15 => 0xffffffff00aa00aaffffffff000a000aaaaaaaaabbbbbbbb00000000dddddddd000005050000050522222222222222220055005500550055fff8fff8fff8fff8
  | 1, 0 => 0xffffffff030f030f0033003300330033ffffffffff00aa00ccccccccccddccddffaaffaaffaaffaaaa00aa00aa00aa00ff00ff00ff55ff550000000055005500
  | 1, 1 => 0xff00ff55ff00ff5500005500000055005550555055505550ff00ff00aa00aa000000000000550055ffffffffffffffaaffffffff00030003ffffffff03030303
  | 1, 2 => 0xffffffff88888888ffff8880ffff8880ffffffffffccaa88000000003333777733332222333322220000000055ff55ffffffeeeeffffeeeecccc8888cccc8888
  | 1, 3 => 0xaaaaaaaaffaaffaaf0faf0faf0faf0faf0f3f0f3f0f3f0f3fffffffffcfca8a8cccccccc888888880000000055505550ffffffff000c000cffff8888ffff8888
  | 1, 4 => 0xff00ff00ff44ff441111111111111111000a000a000a000af8f0f8f0f8f0f8f0fffffffffff0aaa0ffffff00ffff8800fca8fca8fca8fca8ffffffffeeeeeeee
  | 1, 5 => 0xff00ff00ff00aa0000ff550000ff55ccccccc8ccccccc8fcfffcfffcfffcffffffffffffaaffaa0077007700770077ff00ff00ff00ee00ffffff00ffffaa00
  | 1, 6 => 0xffffffffffff8888fffff8f8fffff8f8cccdcccdcccdcccdccccccccccccc8c8aa88aa88aa88aa88ccccccccdddddddd0000000044444444aaaaeeeeaaaaeeee
  | 1, 7 => 0xcc80cc80cc80cc80fcf8fcf8fcf8fcf8ffffff88ffffff8800000000555f555ffffcfffcaaa8aaa83333333333223322ccccddddccccdddd0000444400004444
  | 1, 8 => 0xff88ff88ff88ff8800ff00ee00ff00ee0f0f0f0f0f0f0a0affffffffaaa0aaa08888dddd8888dddd0f0f0f0f0f0a0f0a3377337733773377ffffffffaaafaaaf
  | 1, 9 => 0xffff00aaffff00aaf0fcf0fcf0fcf0fcccccccddccccccddffccaa88ffccaa880000000000ff55ffababababababababfcfcfcfcf8f8f8f8fff0fef0fff0fef0
  | 1, 10 => 0xf0f5f0f5f0f5f0f5fefefefefefefefeffffffffffffaaa05544554455445544aabbaabbaabbaabb0000111100001111ffffffff01010101ffffffffffff00aa
  | 1, 11 => 0x3000300030003f0f0f0f0f0f5f0f5ffffffffffffeeeeff00ff00ff00fa00ff00ff11ff00ff11ffffffff00050005f0f0f0f0f4f4f4f4ffffffff22222222
  | 1, 12 => 0xaaaaaaaaeeeeeeeeffffaa88ffffaa88ffffeeaaffffeeaaffff000affff000a00000055000000550000000054545454fcfcf8f8fcfcf8f8aaaaffaaaaaaffaa
  | 1, 13 => 0x303030357575757ffffffffaa88aa88ccccccccccc8ccc8eeaaeeaaeeaaeeaafff0fff0fff0faf0ffffffffff88ff88ff00ff0088008800fff3fff3fff3fff3
  | 1, 14 => 0x5555555544444444000c000c000c000c3333332233333322fff0eee0fff0eee0fffffffffffafffaff22ff22ff22ff2200050005000500050000000000007777
  | 1, 15 => 0xff03ff03ff03ff03fafafafafafafafa0101010101010101000000001111111100000000ff55ff55ffffffffabababab0000555f0000555fccceccceccceccce
  | 2, 0 => 0xff00ff00aa00aaffeeffeeffeeffee00fc00fc00fc00fc5500550055005500fffefffefffefffeeeeceeeceeeceeecf3f3f3f3f3f3f3f3fffffffffafafafa
  | 2, 1 => 0xffffffeeffffffeef0f0f0f0f5f5f5f500aa00aa00aa00aaffccff88ffccff88faf0faf0faf0faf0fefafefafefafefa3232323232323232fffffffffaf0faf0
  | 2, 2 => 0xffcceeccffcceecc050505050505050500cc00cc00cc00ccfffffffffefefefef2f2f2f2f2f2f2f2f3f0f3f0f3f0f3f0ff00ff00ee00ee00ee00ee00ee00ee00
  | 2, 3 => 0xffffffffffeeffeefff0faf0fff0faf0aaeeaaeeaaeeaaeefcfca8a8fcfca8a8fffffffff8f8f8f8ffccffcceecceeccffccffccff88ff88ffffffffeeaaeeaa
  | 2, 4 => 0xf300f300f300f3000000000005050505fffffefefffffefefefcfefcfefcfefcc8c8c8c8c8c8c8c8fffffffffffffafa3333333322222222ffffffffeecceecc
  | 2, 5 => 0xddccddccddccddccff44ff44ff44ff44ffccffccaa88aa88ff00ff00fa00fa00ffc8ffc8ffc8ffc8cceecceecceecceeeecceecceecceeccbb00bb00bb00bb00
  | 2, 6 => 0xeee0eee0eee0eee0fa00fa00fa00fa00fff0fff0faf0faf00011001100110011f5f0f5f0f5f0f5f000ee00ee00ee00ee00fa00fa00fa00fa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1024100440101c0c044010040a0440180802004
  | 5, 0, 0 => 0x18380e12112808360b050854060e080803ea1e0d040160a50e868360b0528081210058714041b0c02826a020d0401619501024201805280c1c100b8594060e080282aa020802c2813501838021009280812100882940e10058281ea0e06830160a5
  | 5, 0, 1 => 0x1838201209a8ac0e240582943c100582854a030702c402251480802080228080e100c05143c07080a014a090802c1427501068360a0fa80c040708001404090802c2ca0301004082650f004200b0b280c04011201143c070809414a030709014235
  | 5, 0, 2 => 0x101c360b0ca81c36180509d406020381064a020386c3016501838200b18a8380e1018029404090802c08a010802c140f50f01c200a0fa8080210058654060e120bc14a0203840321f50101c0a100228085c10058514060e080b440a2c04840160a5
  | 5, 0, 3 => 0xe824200b052878021014029404070d86008a020802c14365018080235022808120805829452020389008a1e00820160a5010242025052878021012829456070802c14a0301020082a5018d0200b05280c02080209d466070802c14a020382c32225
  | 5, 0, 4 => 0x101c20180ca80c0e240209d404071d86014a3a070402e0a501024200a0fa87802100507d4060e0b82844a030700414005018382039052808341b0c0294041a0802c28a1e0802c14135070e0200b0528080e1b050dd406020805c14a020802c32135
  | 5, 0, 5 => 0x101c20400a28080e1b058514041a0d82c08a03038407e0a5010040a0b0528780e10058594060e080f840a020084016145010687a0b0528080e100a07d41c0d0802846a02038f0161450d06c160a13a8cc0210058294041a0d82c2ca1d0386c300a5
  | 5, 0, 6 => 0x4070802c86a4204840160a501808022420a8381a1017829404070302c14a020382c28225
  | 6, 0, 0 => 0x101c20180513d806020802c381361d038180b050a98064227040160a6269300e100507d80607080283e4b6250080e100582980607058104427601808141f1104d8001e03840160a5148080e10051258060e00920160a6238380e0a0f88988c0e008404a0a62283802080582981c4406840160a6
  | 6, 0, 1 => 0x149080e1005829806580802c142a61480802100507d81c070582844576018080210128598520206040160a60701cac1005829806020382c1432601838020805155852070802c14546148080e102987d8060e29010441360183802080b07d8520203840a20a60701ca010058598060e0082c14326
  | 6, 0, 2 => 0x18080e103187d806620802c141360f0041a10058298740e03984c00a6018380e100517d8060108094142762f01c200b0509d8740e008405e0a601808020805859852072e840160a61d008200a0f84d81c012e040160a60196c205a0509d88a0e080283e2a601838023505011852020384016596
  | 6, 0, 3 => 0x18080e10059ad8060e08028d4136018082025050a9806020802cd22a601874d0100507d8060e3382c142a61d0380224128298060e040283e2a601804100b0509d8cc0203840160a6010240e10058298520203840b404622808200b050a98ca0e00820160a60f0040e10058298060e3204014556
  | 6, 0, 4 => 0x1838b65a0b089852023a840160a601808100b050a98060e22040e81c6148080e10398298060e39028e222601838200a2a84d81c0708180147060180802100e07d81c0d03840141f601804200b051bd8060e00840146e6018380210369058042e0802c144f6149b00e100c02980602008407c0a6
  | 6, 0, 5 => 0x1d038141f1104d8521d0802c141361d0780210058298520203840161c601838200b101e58062c008404a0a6148080e0a0f8898040d03840160a601838f01012829852020384030046070042025051c1852020386c141f601808200b3b84d8060e038405e1660716c205a051c181c070802c14766
  | 6, 0, 6 => 0x2283802100507d8520203840143760183802350507d8060e00894143261d0380e10059f581c07080283e7c61d0380210128598740e0382c143260184016040989d852070802c147b6018b00208058298ca0e0802c1413607004100b051c18060e00840a67a61d038020c05829804070802c2c4f6
  | 6, 0, 7 => 0x1838200a2a88d806020404008136228080210058298740e03840c61f601839063e410898060e0809414236018080e3e0508981c810802c148060183818100b07d8fe0e080283e1361d038c20b0504d8740e008201616607040160a0995d8520203890160a63f038200b050a9874020582844136
  | 6, 0, 8 => 0x180802100b07d81c8c0802c148b601808181005859914020d040160a6448380e10058299100e038401616601808021012811806020084016696438380e240582980602081681486601874d00b0508990a0203840141f6148085c1005829804070d82c300a60181c160a111bd8740e03841080a6
  | 6, 0, 9 => 0x148080e10059dd80003070402e0a5018b0200b0504d8060234040a20a601a440210480298060e008405a0a601a3c200b052398060e320204a0a6428080210058298060203840168d61d03802101f0298521d03840a20a6149b00e10058598060200840145561480834100c0298740e08094142a6
  | 6, 0, 10 => 0x181c200b2c89d8060e0394cf42261d074d0100582980601080283e27601a580210128298740e0402c142a64a8080e10058298060c0802c1427601839061016a09804070802c149460181c20530f89d8060203840a69360181c20510509d81c07080283e926018080e1016829806020082016046
  | 6, 0, 11 => 0x18393c0b050a9852070802c0827601838029d0582980602080283e2a614808200a0f84d8060203840082664e0080e100582981c01068404a0a61d03802084d82981c010802c149a60183810250504d9320e0802c142a601a6002101282980602038902004607004200b0524992e0e0802c142a6
  | 6, 0, 12 => 0x4ba880e1005829806020081c1004601808ea10058598060e00a84160a6019600210128298060e038405e0a63601c200b0513d8060e080f90479601838202d0b04d806070816808276070041a08058298060e08148082a601a600208058298060e008402c2365003802104d82981c070802d3e706
  | 6, 0, 13 => 0x428080e0b05089806750802c142760183802a4128298521d03840300a61d0380235058298740e038f814226019600208058298062c00840141f60101c200a0f9c180602038583e226148080e08080119460203840160a607004200a0f9c181c0c0802c147063f838160a1104d8060e2d02844866
  | 6, 0, 14 => 0x250080e100507d8060e08028462a61d038205a052198060e038941426601004200b051c18060e080bc2c2a65401c200b051c181ca70802c147060183802100229980602080f814136071901a10058298060e0802cd2a5601a440e90050898060e038b41422601838021036811804070802c084f6
  | 6, 0, 15 => 0x701c160a112498060e3904014236558381a10058298060e0089016166018380267128298060e080941486601838205a052a9806070802c382761d0380210051558520254840160a61d03802100b07d8740e060401616601840160a099bd8060e00840e81660181c141f1109d852020d04016166
  | 6, 1, 0 => 0x181c480b0509d852020d82c14136500380e9b050898524200840160a601839582f050a987407080283e27601808020812829874a80384016166148081210058298060e080bc4a0a614868200b0509d8000204840160a507034200b0504d8060e0082c2c2661d0380e10168298001e00840160a5
  | 6, 1, 1 => 0x1840160a09ab981c070507c4470601838480b050a98060e00840145f61d038200a0f8a98526c03840160461d004200b0509d8060e081d0142a60180802100207d80602060401604614808160a1104d8060e038402c6a6018080210568299320e00840160a6228380e10058598060e0814cf4136
  | 6, 1, 2 => 0x1a60181005829804070582844706018380e0453089874020802c142a601838180b0b0a98061d34040a20a60181c200b5809d852020802c14af6010041210058298060e1f028441360101c200b0a13d8060e058284c2a6228380e10178298041a0802c144f601808c81012829806020084016536
  | 6, 1, 3 => 0x18380210178598060e060bc142a61d038203e0504d81c010802c147660180820160f84d806020802d661360180820250504d81c071202c147060701cc20b051c181c0106840141f6148080e101f0298069800840141f65583918100507d81c07082c814b161d0380e160f8898521d0384016166
  | 6, 1, 4 => 0x18380224128598520200840161c65bad80e1005829806100507c262760196002100507d8060e038416a0a6010041a1005829806023a84016046148080e105a0298520200840300a65580918100582980602038401423601a4420900504d8060e080b414136438380e10058298521d34040160a6
  | 6, 1, 5 => 0x4b838021012829806020382ca622607004200b052f18740e008204a0a60183802240510581cbb03840160a601838b60b050c98060e00ab05e0a61d0380e10052e98060e41a083e2261d01c160a1109d8740e03840169f60181c20b9052e180602038103e22644038020b050998526c0d040160a6
  | 6, 1, 6 => 0x18380210053058060e0099c141f60701ca0100507d9800e03840160a60183802105f82988e0e0802c142a601839580b050a98060e00af8e80a60181c10100209d8060e00840e80a650038209b0504d852020d040160460e81c200b0513d96ebd03840160a601838202f050a98060e220404a1c6
  | 6, 1, 7 => 0x148080e0b053158bc0200840160a6000080e1b0c0294060e008301616607040141f099c18060e0b07c44136018384825050a996e9800840160a601a600e0a0f8898740e320404a0a6018380e10319e99880e0802c142a60181c200b6189d8740e0382c14c260183888080587192e0e00820160a6
  | 6, 1, 8 => 0x18380208290118060e03840146a60183820045304d85202038601422601808021005a35852020384016b36018398e5a0508985202038404a0a601808200b053199560e4602c14226018380e0b0b0c9852020386c300a6448380210058298060200820141f60101ca0100582980602270404a0a6
  | 6, 1, 9 => 0x183820820f9e585207080283e2761d0380e100508d852020084016166558391810300298740e00b24160a60000c0401040114529103841200a61d03820160f84d8060e008305e0a61d03820250504d8060264040160a6019600e0a0f8898041005828267060180816161104d85202038402c1f6
  | 6, 1, 10 => 0x18080e3508011806913a841200a6018380e0a608898060e008407c1660183802080508d8060e080942c2a6148740e1005811804070802c14cb614804200b0509d852100582826546018080e1005b29804071e02c144f6018749c100582988a0e0802c2c2a607034b610058298060b0508826276
  | 6, 1, 11 => 0x14808200b050a99a0cf0802c1413601874d0100585980407080283e4f6018080e10178298060e0402c2c2a601808b65a050898060e6702c142a601930200b0504d96e980382c14226018080e10668298060e008405e0a622838202f050a98741005828262760180998102d02980602080103e136
  | 6, 1, 12 => 0x183802d6059658740e00840c00a6070340e10058599aa2c00840160a633008200b0504d806020384016d46018080e1005b4d806070824014d260101c341b058298060e41840162060181c203e0509d9460200840160a62f0080e0b0508980602340407c0a601808200b2984d9a20e03840160a6
  | 6, 1, 13 => 0x18080e1005b0d852020382c2c22601804200b0e09d87402008404a0a61d03802080507d80698080283e136018380225050998060e00820e80a601838203e050a9852020386c1616601838102f050a98060e00890145566c038200b0504d804010802c144f60702c1422099c18060e00b5c160a6
  | 6, 1, 14 => 0x180818100507d85202038f0160a61d0080208058298521d0d040160a6070041050058298520208060141361481c360b0509d806026d840160a61d03816161104d88a0e038404a0a601838200a1184d9b40e03840160a60701db20b051c18060e22040381f64b83802100507d92e0e06040160a6
  | 6, 1, 15 => 0x183820250537d8740e03b78160a62283802100585988a0e0602c142a6018381810290118060e00890140466e8080e100c0298064c00840141f60183802350585981c07080f814706018380e3e0b089852026e040160a601808200b0e0a98526c03840141f6018381682111e5852070582844276
  | 6, 2, 0 => 0x101c360b0513d9b00e00840141f60180816041104d852020802c142160183802100b155800030701c20125148080e100207d9800e0802c142a6018381825050a98060e081682c866440080e10058298060e00828082660180802102987d8060200840a20a60181c200b7009d8060e32090160a6
  | 6, 2, 1 => 0x148080e3d058298520203840165360701c200b053898060200b84160a6018380e101685990e0e0382c143260101c160a1113d8060e00b38160a6071700e10058298040708100144f601838205a0508d8740e0398014226428080e100585988a0e008405e0a60183820740504d8060e0384014006
  | 6, 2, 2 => 0x183802be058298060200840b40460f0340e100582996e980802c1413601838202d411e58060e1a82c142a6018080208480298060e0805c148660181c200b5989d8060708094142761d0380e101782980602340404a0a6148080210058118060e08029821361d038b65a050898060e2d8402e0a6
  | 6, 2, 3 => 0x183802be1f0298060e080583e2a601b90200b050a98060e008407c0a601a60160a1104d9880e008404a0a6018382025050a98060e008205e0a61481c200b0538d806023a840141f64b8380e0a0f8898bc020802c141362383802101282990a070802c1427607140200b0504d8060e0802c38796
  | 6, 2, 4 => 0x18080e10021c581c0712158160a6018080e530f889806020802c2c2a614808200b0b04d81c070802dce706018080e51050898061d3404016046019300e0a0f8899880e00820160a60183802105a829806e60802c141360180802100508d88e0e00820160a614b940e10058298060e08028aa2a6
  | 6, 2, 5 => 0x1838203e0b04d8741e03840160a6148080e1b0581180610058285427614840160a0989d9b00e038283e22622838020c058298060e00890141f60000c1c10058814520275840160a6072ec0210058299d40e74840160a60701c2025051c18740e06040141f601839d0100508d852020d040141f6
  | 6, 2, 6 => 0xc0407120114060e00841d8046018080e5a020898060e038941432601808022405829806cf080283e1361d00802100507d874a803840141f6600380210058298740206040160a6148080e0b020898060e320904a0a6148080e10200298060200840e80a601838020c1282980602080bc142a6
  | 6, 2, 7 => 0x18380210051a985202008404a0a601040160a0993d8060e008204a1661d03820600504d806020082016596018380e3e050898740e00841da0a662038200b0504d80e10058284e70614808b6102d0299100e00820160a61d2a00210058298060e009201616601808020b0509988a0e03840141f6
  | 6, 2, 8 => 0x1838200b0e3c5930070802c14f061480802080582981c070802c14ef6018b0200b050a98060e0084014556018080e10059a58060e060283e2a677038200b0504d9560e46184160a607040160a151c188a0e08094142a6018390610411a98060203840146a601808ea0b0508988a0203840160a6
  | 6, 2, 9 => 0x14808341b058298060e320404a16601839e410051c58060e038405a0a622838100b050a98060e0802c2e0a600008341b058294521d03840141f6428080e10058118060e080bcb40a61d03802100508d806020084016776018380e0a020c981c0d41840160a64b838200a0f84d8740e0384016636
  | 6, 2, 10 => 0x44038200b0504d806020814c3e1362383802100507d8060208144141361d0080e0a0f8898521d00840160a60183802081f0298064c080283e136018381025050a9852020d02c142261d038200b0b0a980607080103e27601809e81005829806020602c142a6798381a1005829874023a840160a6
  | 6, 2, 11 => 0x1d038202f050a99b00e080283e1361d2a00e0b0508980602008405e0a61d0380e610507d9880e00840141f6018080210128718060e080942c136018380eec020898526c0802c14136070340e1012829806020802cb21360701c200b05269806010802c082760181c200b2989d81c07080283e576
  | 6, 2, 12 => 0x18380e0a35089806020802c082a614808200b0204d8040702840160a6148080e100c05981c0106840161661d0380224058298060200820161c6070340e0805829806680802c14e3655839181005859806020384014f56018380e100b08d8740e00840e80a607004200b0515d806cf0582844136
  | 6, 2, 13 => 0x180802101290588a0e008404a0a66d038021005829806010802c14f96018080e0b3b8898520708060142760183820f8050a98740e0384016f7614a3c0e10058298060e080bc14f66148080e3b058298740e0082c1426601838100a020a9806023a841200a6018080224128298060e1202c14866
  | 6, 2, 14 => 0x148740e0b0508981c0d0802c142a6018380e0a0f8c981c070826c14fc601a60200b050a981c100582826fb64b838160a1104d9f40e03840160a6148740e1b058298060e00830141f6019880208058298740e03840146a6
  | 7, 0, 0 => 0xc1c010409414c001d038021005859800030382c142213b00c1c100507cf4137018381810058283ee0307278200b0504dc060222004200b0538e81c0141840160a71d038200b0504ce0e0301004200b050a9c060e0382ca60a11380c1c5b7f040b40a70000c1c071202c2cc030701c200b053f5c1c070802cb40a38380c1c07059682c227
  | 7, 0, 1 => 0xc1c83082083ec030716c0e1012829c060e03840141f3cb80074070802c142760000c0407080103ec3a0701c200b05099c060e3c004200b05380c1c078082c14267800e81c100582826e0301004200b0507dc060e0802c142a7b380c048f03840160a71d0380e240802c14ef31d038021005829c060e7f81c200b05380c04070802c08137
  | 7, 0, 2 => 0x18380e0b0529844e001d038200b050a98740e0081c100b05380c3a020382c14227018380208058284ce034c01c200b0504dc060e00840160a3cb8000602008401604601838160a0b08826e00018080e100594d8060e00840160a46b800060e320404a0a60183802081202c14e030716c0e100b07dc060e00840a40b0238e81c01038404a0a7
  | 7, 0, 3 => 0xc1c101282826c0001a600e100507d8060e3901c141f11380c1c83080283e1370183888070802c38e97070040e1005829c060e4181c203e0b380c1c07080283e2370183802108102c14e030116c0e1005859c000e0382c142238300c1c830802d047970000c1c010402808c030101c200b051e5c066203820200b05380c1c012d84016167
  | 7, 0, 4 => 0x18380e100582864e03488080e1005811c060e00840da250538e83a0203840160a701838c85b0816814e0307004200b0508dc526c0101c200b05380cb6070802c14277018080207080283ee030740c021005829c740e4181c160a11380c840203840160a7018380e1005b2814e000183820160f84d8060203840160a2a380c1c0724040160a7
  | 7, 0, 5 => 0x18080e5d0802c14e00070041a10058298060e0802c142a52b800060e63840b40a60183802070814808e0307190021012829c00034c004200b05300c04830802c14137002ac1c8c0802c14c001d0380e0b0b0898740e3201c200b053800060e0384014236018380e08080583ee0307040a40b0b04dc060e0382c150411380c1c4403840e80a7
  | 7, 0, 6 => 0x18080e080802c2ce0307040160a09c15c06020382c141f113a80740e03840141f71d03888010802c14e3a07004200b050a9c060e2d840160a153800065803840141f601838200b0b04cf2e0001808200b0b04d8060e08028081f09b80c1d01080283e137018089c070802c14e030701c6a1005011d14290101c200b053800520203840300a6
  | 7, 0, 7 => 0x500e81c010802c14e650701c101005829c060e74004200b05380c1c720802c148670183802101282826e030701c200b05351c060e0384016d305380c1d0603840161670000c200b0504c4ec3a0716d181005829c00032c004200b05300c1c072902c0822701838200b0509826e0307004200a4107dc060e0802ca60a09b80c1c6400820160a7
  | 7, 0, 8 => 0x701d181005828e0e0307004100b0504dc1c5b03840160a38380c1c5b0382c2c2270183802070802846e00018380e103a029800030720c168211300c1c0705828447971d0380210058283ee00018080e0b020898060704040160a13ba80740203840160a7018080e680802c2ce0307004200b3a029c060e00840160a7b380c1c101782c142a7
  | 7, 0, 9 => 0xc1c013382c14c030101dfc100507dc740e03840160a3cb80c1cc7038407c0a70000c1c01040283ec000701ca0100582981c8103840160a38380c1c4403840161670000c045b0816814c005ba600e10058298060e03840161615380c1c01081484a0a71d0380e100582a0ee03039a0200b0509dc00030701c200a60b0e81c070802c14807
  | 7, 0, 10 => 0x18380e10051c4f4e0307190200b0504dc060e00840160a78b80006980382c142260183802082902c14e0307040160a5304dc740e03a30200b0b380c1c1005828382a7018380e1005828d4e030e808200b0504dc060e4182c142209b8e81c5b0384016167018380e100507e12e00018080210128298005e0101c200b0534208e0e03840160a7
  | 7, 0, 11 => 0x701c101005828e0e290120c0e1005829d2e0e03ba4200b05380c1c5b03840141f7018380e1016828f2e03071c8200a0f84dc060e0081c20740538e81c070802c148b70000c04010402c14c290101c341005829c060e00840a60a0fb80c04070802c147b7018380f0a0802c14e030701c202f050a9c000e0802c1413383000060e0585844136
  | 7, 0, 12 => 0x500e81c070582844e001d038200b0b04d8060e03822160b05380c1c010802c2c777018380207058284ce00019600e0b0508981c070802d360a38380c1c071a840141f70181c200b0509d1ce030702c14041104dc060e03829041f1138e81c830802c14137000a404070802c2cc030701c200a0fa19c060e00820165a0538e81c0103840141f7
  | 7, 0, 13 => 0x701e1c1005828e0e030701c20160f9c5c06020802c141f09b80c1c0108168140470000c1c07080f82cc0307040141f09c35c00030704016823cb00052070802c14276018080e10058290ce3a0701c101005859c740e0382c141f11380c1c010802c1486701808021005a4014e03014300e1005829c74020081c200b05380c045b0384016047
  | 7, 0, 14 => 0x7525c1c070802c14e3a0701e221005829c000301040160409b4001c070802c1470701838c801080283ee030701c200b0537dc060e00a0c200b0e380c1c102902c081370000c1c07080bc14c030e8080e1028829c060e03c40160a11380cd80203840161670000c1c5b2d02844c0307004202f05829c060e32040165a05380e1e0203840160a7
  | 7, 0, 15 => 0x18380e530507c44e290101c200b0513dd2e0e03840160a09b80c1c10058282c2a7018380f12080283ee001d038b6102d0298060e41820200b41380c04070404016047000080e10058289ec00018380e24128298003a0701c206005300cd8070802c1427701838b6100585826e0307004480b12829c060e0802c14133cb80d305b03840160a7
  | 7, 1, 0 => 0x1d0380e080826c14e030101c200a0f84dc060203840160413b80c04073404016047800e81c070802c2ce0307004200a0f84dc060e03891fc0b053800740e008404a0a6018380f13080283ee0001838b610128298060e03840140438b80c1d0603840160a71d0380efe080283ee0301190021005829c521d0101c200b05380c1c077f040e80a7
  | 7, 1, 1 => 0xc1c440802c38c004b8380210058298060e058283e2209b80d300704040160a70180802100582826e030701c160a11219c000307030200a0fb00c040705a4014227018380e9d0802c14e030701c20520204dc003a07004100b05300006980802c141360183a0c07080f814e030701c16163b889c00970701c200a0fb00c1c01038405e0a7
  | 7, 1, 2 => 0x183906070809414e00018080e10288298060e03a84200b05380c1c01038904a0a70000c1c071202808c0307040141f09c55c00032601c200a0fb00c1c0108148141f7018380e5a0501044e030720c0e10051a9c060e2d890200b05380c1c080802c2c1370183818102902c14e0307338200b0504dd880e0081c200b053c50740e03840160a7
  | 7, 1, 3 => 0x500e81c100582826e3a0701c200b05219c00030701c20250b300c1c010402c14597148080e10058283ee03071100e101f029c00293601c200b05300c1c012d8404a0a701838160a1104e1ae000180802100507d8060e2d840b40a43380c1c83038402c1f7018380210058942ce0001808181005829800880701c200b053000060203840a61f6
  | 7, 1, 4 => 0x18380e100507e2ce0307004b60805829c060e03c2c200a0fb8e81c8103840160a70183802830802c2ce030701c200b052a9c740e0802c141f09b801b00e03840141f601808200b0504e2ae3a0701c6a1005829c060e03b58200a0fb800060e00840a4046019600e080802c14e0301004205205829c060e00840b40a0fb80c045b0384016b37
  | 7, 1, 5 => 0x180906680802c14e03073f8200a0f84dc060e038283e2209b800060203840b4046018380e240802c2cf181d0380e1005829c060e00840160a3bb80c1c01040d4160a701a440407080283ee030101dac1005829c06028b81c200b05380c1c4400840161c70180802100596814e0307004200a0f88dc00290101c200b02300c1c070802cd20a7
  | 7, 1, 6 => 0x8da5c1c070802c14eab1d0380e100507dc740e8d01c200b0538e81c6400840160a70000c1c010802846c3a074640e1005829c00030701c203e05300c1c4400840e80a7018380207080942ce0348808021005829c060e03840161613380c1c010802c7c0a70190804010802c14e03070401625050a9c068303840160a13b80c1c5b04040b40a7
  | 7, 1, 7 => 0x183802101282838e030701ca40a0f889c060e320d4200b05380c1c1005828b21371d0380e100507c26e03074180e1005acdc0003011d4200b05300c040127040160a70025c1c070582844c03360080e1005811c060e41840160a15380c1c10298283e137018380e1005858d6e03013f8200b0504dc06020382c142209b80c04078e040160a7
  | 7, 1, 8 => 0x18380e5a0507c44e3a0101c200b0504dc060e00820160a0e380c1c0b0508827157228380e100582854e3a07004200b0504dc740e03c38200b05380c1c1005858ee1370000c04070507c44c3a0720d181005829d563a0101c200b0538a4040103840160a7558e81c010802c14e03073a002100507dc000307040161615300c1c010382016167
  | 7, 1, 9 => 0x183888070809414e000183802103a0298002901068200b05300c1c01038407c0a70187404070802c2ce0001838202f050a98060e038404a0a15383906070802c147070183906070585844e030731c0e100507dc060e0802c1404153800060e03890141f60000c1c072901044c0307040160a09a19c060203948160a11380c041005a4014137
  | 7, 1, 10 => 0xc1c07083b008c030e808d01005829c060e0802e3a0a09b8e81c100582827157018380e080582854e3a07004205205829c060e0382c1477113800060203890160a60183802107602c14e03070058e1005829c06020382cb40a113800740203840141f60000c1c011202c14c001d03802100507d8060e3201c200b0b3800740e06040160a6
  | 7, 1, 11 => 0x1d0380ed60802c14e00228380e10058298740e00840165a05380c040103840161c701a4404070582844e0001b3c200b0504d8060e0382c7c0a11380c051e03840160a7000e804010802c14c001d2a00e10058298060e22004200b0b380c1c0108094144170000c1c01058284cc030e81c200b0509dc060e00840161615380c1c07080283e6a7
  | 7, 1, 12 => 0x18380210128282ce030116c0e100507dc520203bf8200b053800060e0384014556558e81c070582844e880701c200b05099c060e0382c147111380c1c012d840141f701838200b0507026f1f1d0380e1005829c060e00840160a2ab80c1c010802c2c1f70183802101782854e0307040165a05219c00030701c200a35325c1c5b03840160a7
  | 7, 1, 13 => 0x181c200b0507c4ee030101c200b0524dc000307030160a1532ac740e03840c00a7018380e10058591ae3a0701c200b05485c060e22040160a15380c1c5b03840a40471d039fc100582826e3a0701c160a1104dc00030101c200b3bb00c1c07080b4160a70701c20b205828e0f20238380e1005829c74910101c200b05380c1c016b020160a7
  | 7, 1, 14 => 0x18380e100582a0ae45070040e1005829c5202038401690053800740e038283e226018380e67080283ee00148740e10058298060e08148141f09b80c0483038407c0a71d0380e1005828e2e030701dfc101f029c009707040160a09b00c1c010402c14167018380e1005858f2e030700506101f029d2e0e03840160a2bb80c04012d840160a7
  | 7, 1, 15 => 0x180820520582826e03070401669050a9c060e0081c200a2abc88520203840160a7018380207080583ee00018380210178298000303840160413b0e81c072902c142270000c04100507c26c0307040160a0f8a9c060e03bb0160a11380c1cc70382c142270011c1c07080283ec970701c101005829c740e0681c200b05380c1c070818c141f7
  | 7, 2, 0 => 0xe81c071202c14c001d0380e6105829800c407004200b0530e81c070596814227018380e080814808e03074180e100507dc06910101c209005380c0e10058284eb870183906100585826e000701c200b0515d8004707004200b05300c1c010802c14df7018380e1005828d6e001d0080e0b050898000307040a40409b00c040704040141f7
  | 7, 2, 1 => 0x183803060802c14e0307040160a8b04dc060e2d81c141f1138380e10058283e70701838200b051dc26e3a0701d921005829c060e0382c2c1f11380006020382020046018080e100507c4ee030101cd0100507dc06020081c200b0b380c1cd60802c141370000c1c011209414ca00701c200b051c1c060e00830160a15380c1c0108028381f7
  | 7, 2, 2 => 0x18388807080283eea01d0380e1005859c07250101c200b05380c04cc03840160a7018380e100507c54e030701e481005829c069101040160a09b80c02070802c142770187404070802c08e0301004200b0509dc0602009a0200b05380c1c10058f8141370183a0c830802d04e030704017230504dc06028301c200b05380c04100582826547
  | 7, 2, 3 => 0x183888830802d04e0307004100b12829c060e00a0c2025053800060e2d840b41660180888070802c14e0001838e410051c580003070283e2209b00c04070802c142a7148080e100582826eab1d038200b0504dc740e03a30200a0fb80c1c0108094145571d038b607080283ee030720c0e3e05089c740e03840160a93380c045b0382c14227
  | 7, 2, 4 => 0xc040b0508826c00148080e100507d800470701c160a1130e8040746040160a71d0390607080f814e0303841720b0509dde63a0701c200b053800060e008404a1661d008b6070802c14e3a07005181005829c060e03bf820160fb800060e0382c143260000c1c070409414c0307148160a1104dc740e0096c200b05380c1c0139040160a7
  | 7, 2, 5 => 0x18b002070802c14e0307004202505011c060e00840166905380c1c0793840141f701838200b0520854e00018380208058598060e3c01c200b05383802070802c14707148080e102902c14e001d038200a0f84d8060e03b5c200b05380c1c1005828f4137018380ed60802cb2e0307005060805829c060e4181c202d05380c1c080802808137
  | 7, 2, 6 => 0x18380e10058291aea01d0380e104d829c060e03820480b05380c1c01084a4160a70183a0c070582844e030701c21280507dc740e0802c141383b8e81c0704040141f7018380210050583ee0307190200b12829c740e08148160a09b80dcc5b03840160a7000a404010802c14c030731c200b0504dc060e06040160a0b380c1c076b040a4047
  | 7, 2, 7 => 0xc1c01080f814c3a0101c101005829c1c0704140200b053800060e08094142a60183802070409414e3a070040e1005859c066c0101c200a0fb80c0efe0802c14277018380e1005828f2e0307004100b05011c060e084a8160a09b80c04070582844277018080e680582844e001d008200b0504d8520203840165a0538008a0e0802c142a6
  | 7, 2, 8 => 0x18380e240802808e030704016160f84dc740e8301c200b05380c1c071a8401616714a4404070802c14e3a07004200b4d829c00030720c203e41300c0407080283e71701838200b1282826e030701c203e051e5c740e03840141f3838000602038407c0a61d0380e105902c14e0307418b6102d029c060e00840141f38b80c1c070802c2c867
  | 7, 2, 9 => 0x1d038b6070582844e03071c80e0b05089c1c070802c147058b8e81c010802c14707018380e10050104ce030384016900509dc060e080283e1343380c1c070802c142370183a06070802c14e3a0101c200b0509dc00030e9a0200b0530e8040734040160a70183a56070802c14e0001838100b050a98060e2d840141f09b80006070802c146f6
  | 7, 2, 10 => 0x18380ece0802c14e3a0701c200b050a9c060e418407c0a09b80c040103840160471d03a5a070802c14e3a0701e581005829c06022d840160a09bc00740e03840141f70000c04010802c38c4507004200b050a9c000e0681c200b05300c1c64038404a0a71d0380e8c0582844e0307004200a0f9e9c740203840160a3838a404070802c300a7
  | 7, 2, 11 => 0x18380e0a0b07c44e030101c200b0538dc00290101c160a11300c1d010802c14137018080e080824014e0307190021005859c060e9701c200b0b380c1c44008404a0a70000c1c070814cf4c0e03bf8200b051c1c0691011d4200b05380c1c0108094142a7000a404070d82c14c3a071100e1005829c060e0081c100a02380c040770840160a7
  | 7, 2, 12 => 0x18380210128283ee030101c200b05349c060e22004100b05380dca0203840160a70183802100582a2ae035b2600e1005829c003a0702c142209b00c1c670802c141370183802080582854e030701c20160f84dc060e04040141f09bbb81c5b03840160a7018380e100b4103ee030701e520b05089c060e03af8200b053c00740203840160a7
  | 7, 2, 13 => 0x1af530070802c14e0307004100b0507dc060e00a0c200a0fb8e81c0705a6c14227018080e100585826e00228380210058298060204040160a09b80c1c070507ce22270183802100585826e470701c101005829c00030701c7c0a113038020d03840160a70183802100585a08e030101c20b905829c06980081c200b05380c1c075f0407c0a7
  | 7, 2, 14 => 0x1839e407080283ee0301040160a0989dc740e0382c1422383800060e0084014556018080e100507d26e00018080e1012829800030700420160fb0e81c07080283f2170000c1c0c0802c2cc003f838200b0504d8060e32040160a15380c048303840141f70180802100589414e0001838205a052198060e83040160a09b80c1c071202c14327
  | 7, 2, 15 => 0x558e81c073082c14e00018380e10168298068f03840160a13b80c040141840160a71d0380e1005829f8e00428080e10058298060e0802c2c138ab80c1c0712040141f71d0380e100507ce2e0307004205205859c060e2d82c142209b80c1c070802c14f17018380e0a0f9e844e001d0380e101f029806070802c141313b8000602038402c1f6
  | 7, 3, 0 => 0x1d038020d0802c14e030101c481005829c060e03b58200b0b3aac740e46040160a7018380210059682ce290116c0e1005829c060e22040160a09b8000607080283e27601838200b0504e60e00018080210058598060e0084014040fb8e8d80203840160a70183818100582808e0307004200b0b235c060e038425e0b0b3800069103841200a6
  | 7, 3, 1 => 0x180802070809414eab0701c200b051c1d100e03820200b05380c1c010399c160a7018380e10058290ce0001838200a0f8a98060e0081c100a0fb80c1c072404016167018080e10058284ce030701c160a11455c000300840160a13b0e81c5b0802c1413701838e4100582826e000701c200b052498060708148160a13b80c1c010802ca60a7
  | 7, 3, 2 => 0xa404100582826c03010040e0805829c060e0802c14b309b800060e2d890160a6018380e101782c14e030716c165a05089c1c070802c141338380c1cfe0802c2c137018380e0b0b08826e030701c161682089c00a00701c209b05300c0e10059681427701a4404070802c2ce0307040a40b050a9c060e2d81c203e05380c04070404016597
  | 7, 3, 3 => 0x183802101282904e000701c200a0f9c1800030701c2c1f11300c1c6403840141f7148080e080802c14eab1d0380e1005859c060e03840161638b80c1c1005968142a70183a0c070814808e034881c200b0509dc060e03cc8200b0b380c3a0203840141f701838200b0504e62e030720c0e0a0f889c060e080282c1f09b80006020802c142a6
  | 7, 3, 4 => 0x180906070582844e0001838203e0504d8060e00840160a53380c1c070802c2cd471d03a68070802c14e030e808021005829c1c0708148160a38380c1c072902c2c227018380f0a1202c14e3a0701c200b0b04dc060e03840160a99b8e81c080802c141370183802103682c14e0e03840160a38201c06072e840160a13bb74520203840160a7
  | 7, 3, 5 => 0x18380e0a0207c44e03011900e1005829c740e0802d360a09b8e81c0728040160a70183802080582904e030701e6a100507dc740e4181c200a0fb8e81c010802c4a0a700038021005828e0c290101c200b0509dc00030701c20045330a4040734040160a7018388801080283ee030720c0e103a029c060e9701c200b05380c1c01080283e2a7
  | 7, 3, 6 => 0x1d0380e100b07d8060e008426c0b05380c1c830384014c17018380e10054103ee0307004e4100507dc003a0701c202505300cd8020802c141370000c58010802c14c030701c10101f029c000203840160a38300006020382c2c226
  | 8, 0, 0 => 0xc1c83038401616700000060e03840a40460000c040708148160a70000c1c0708168141f70000c1c1005828271570000c1c0108148160a70183802070802c141c800000060203840141f600000060e00840141f600000060e06040160a60000c1c0708148141f7000012e0e03840160a60000c04070802c141370000c1c010802c14137000e81c077f040160a7018380e102902c14138
  | 8, 0, 1 => 0x2ac740e03840160a70000c1cfe0802c141370000c1c0705828441370000d220203840160a7018380e10058283e7180000c1c070802c7c0a70000c1c070802e460a70000c1c070802c151670000c1c0785840160a70000c1c070802c147770000c04070802cb40a70000c1c076b040160a70000c1c010802cb40a7018380e080802c1482800000060200840160a601838b6077f040160a8
  | 8, 0, 2 => 0xe81c0708148160a701838888303840160a80000c1c07083b0160a70000c1cc703840160a700000060e03890160a60000c1c07059681422700000740e03840141f601838c85b03840160a80000c1c0704040140470000006020382c142260183802070802c14168018380e080802c142680000c1c072902c14227000e81c070802c141370183a0c8303840160a800000060e038283e226
  | 8, 0, 3 => 0xc1c0780840160a700000060e080283e136018380e080802c141380000c1c83038407c0a70000c045b03840160a70000c1c012d840160a701838b60708148160a8018380ed67f040160a80000c1c5b03840141f701838c80704040160a80000c1c070802c2c1f70000c1c070802c4a0a70183906070802c141f8000e81c070802cb40a700000740203840160a600000740e00840160a6
  | 8, 0, 4 => 0xc040734040160a70183802070802c140480000c1c010802c141c70000c1d0603840160a7018380e080802cb40a80000c040704040160a70000c1c0103840161670000006020802c14136018380e0808148160a801838028303840160a8000008e0e03840160a600000740e0382c142260000c1c0733840160a70000c1c0704040141f70000c1c102902c141370183802070802c4a0a8
  | 8, 0, 5 => 0xc1c07084a4160a70183802070802c142a80000c1c07080282c1f700000520203840160a6018380ed608148160a80000c1c077f040161670183906077f040160a8018380e10058282c13800000060e0582844136000e81c0746040160a7000e81c5b03840160a70000c1c7203840160a70000c1c4403840160a70000c1c070802c142a70000c1c5b0382c142270000c04070802c14277
  | 8, 0, 6 => 0x400740e03840160a701838b60704040160a80000c1c5b0802c141370000c1c07080283e7a7018380e080802c14598000e81c070802c147070000cd80203840160a70183802070802c141f8000e81c070802d360a70000c1c07080283e71700000060e038407c0a601838b6070802c14868000e81c0704040160a70000c1c010802c1416701838880103840160a800000740e0802c14136
  | 8, 0, 7 => 0xc1c0141840160a701839060708148160a8018380e10058280813800000060e038402c1f600000060e038404a0a60000c1c8303840141f70000c1c010802c4a0a7018380efe0802c141f80000c1c5b0802cb40a70000c1c070802c2c1370000c1c080802c141370000c1c070802c2d0470000c1c07058282c2270000c1c070802c151570183888077f040160a8018380e081a840160a8
  | 8, 0, 8 => 0xc1c0103820160a701838b6070802c141680000c1c01038404a0a70000006070802c142760000c1c070802c142670000c1c010802c140470000c1c070802ca60a70000c1c070802cb41670000c1c0712040160a700000060203840161660000c1c0708028081f70000c1c0780840141f700000060e00840161660183906070802c147980000c048303840160a70000c1c070814816167
  | 8, 0, 9 => 0xe81c8303840160a70000c1c4400840160a70000c1c010802c142a70000c1c7203840141f7018380e10058283e138000001c070802c14706018380e080802c1416800000060e0382c2c2260000c1c6403840160a70000c1c070802c14a670000c3a0203840160a70000c1c830382c142270000c1c10058282c137018380ed604040160a80183a0c0708148160a800000060e0802c142a6
  | 8, 0, 10 => 0x69803840160a601838020708148160a80000c1c830802c1413701838b6070802c140480000c1c0103840141f70000c1c5b038401616700000060e41840168260000c1c070802c14797000000602038401604601838b68303840160a80000c1c0708148160470000c04070802c141f701838c80103840160a80000c1c010802c141f700000740e03840161660000c1c070582808227
  | 8, 0, 11 => 0xc1c077f040141f700000060e2d840b40a6018380efe0802c141380000c1c010802c14827000e81c070802c141f7018380e080802c1404800280740e03840160a700000065803840160a60183a0c5b03840160a80000c1c1005828081370000c1c0708029041f70000c1c0704040161670000c1c07058283e2270000c040103840160a701839060704040160a800000060e0802c2c136
  | 8, 0, 12 => 0xc1c0708168140470000c1c10058283e1370000c1c0705829042270000c1c070802c148670000c04070802d200a70183906070802c7c0a8000e81c0103840160a70000c1c070802c2c77701838b6070802c14b38018380efe0802cb40a80000c1c070814c141f70000c04077f040160a701838b6070802c141f800000060e00820160a6018380efe08148160a800000060e008404a0a6
  | 8, 0, 13 => 0xc1c07080283e1370000c1c6400840160a701838025b03840160a80000c1c1005828270d7018380e080802c141f8
  | 9, 0, 0 => 0xe81c070802c14c00018380e0b050898060e03840165a053800060203840160a60000c1c010802c14c030701c205205829c00030701c200a0fb00c1c070802c14137018380efe0802c14e030701c200b05209c060e0081c200b05380c1c070802c141f7018380e100582808e00018380e10058598060e4181c200b05380c1c070802c14167
  | 9, 0, 1 => 0x30701c101005829c000307040160a09b00c1c5b03840160a7
  | 10, 0, 0 => 0x60e03840160a6
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfcbfc823f2ffe044e3ce3c038f080460e3ce3fc38f080460e3ce3c038f080460fffffffc00000000ffff3c23ffc82464fffffc23ffffffe4fffffc3fffc82467
  | 0, 1 => 0x3dc0037db9bfff00003ffc00000fffffc23cf882464c34c37df0d3f1fbbe3ce3fc38f38dc78f3ef3c23cf882464fffffc23ffc82464e3ce3fc38f3fdff8
  | 0, 2 => 0xe08e081f8238c3c30c10c3dc3077db9b1c31c3e070c7239cf3ef3c23cfbfffff034037dc0d001fbbefdefc1fbf4f07e3e3ce3c038f080460c34c34030d3f1fa0
  | 0, 3 => 0x1c31c03c70c72387fffffc23ffc82464fffffc23ffffe464f3ef3c23cf882464c34c34030d080420fcbfc823f2c820440c10c3dc30400000e3ce3fc38f080460
  | 0, 4 => 0xc3dc0037db9b1c31c03c70c02007e3ce3c038f38dc60e3ce3c038f3fdfe01c31c02070c723843cb3cbfcf2c0e05f034037dc0d37dfbbf0af0bffc2883bdf
  | 0, 5 => 0xe3ce3fdf8f38dc7bfcbfc823f2fffbdfe3ce3fdf8f38dffbffff3c23ffc82464fffe3c03ffc80460000003dc0000001bffffffffffc82464e3ce3c038f080460
  | 0, 6 => 0x1c31c03c70f7fb9f000003dc0037db9be08e0803823fc040fcbf0bfff2c83bdffffffc23ffc804601c31c3fc70c0201ff3ef3fffcf88247fe3ce3fc3bf4f07e3
  | 0, 7 => 0xe3cefc1f8f0f07e3e3ce3c038f38c460c34c34030d3f0420c34c34030d3fdfbbc34c34030d381c20ffffffffcf882464e3ce3c1f8f38dc63fcbfc823c2883bdf
  | 0, 8 => 0xffffffffc2882044ffffffff8f080460fffffffc0000001bfffffc23ffffffe4e3ce3c038f3fdffbfffffc23ffffffe4e3ce3c038f080460e3ce3fc38f3fdffb
  | 0, 9 => 0x37db9bffff3c23ffc82464ffffffffffc02004fff10023ffc02004000effdc003fdffbfffffffc70c020041c31c03c70c02004c34c37c30d3fdfb8
  | 0, 10 => 0x70f7fb9fe3ce3c038f0804601c31c3fc70c7239f034034000d000420fffffc3fffcf27e7f3ef3fe3cfb8fc7ce3ce3c038f38c460e3ce3fc38f080460
  | 0, 11 => 0x1c31c02070c72384ffffffff8f080460c34cf7df0d3fdfbbfffffc238f080460ffffffe3fffffc7ce08e08038238c040e3ce3c038f080460ffff0823ffc82044
  | 0, 12 => 0xe3ce3c038f3f1fe0fffffffc0d000420ffffffff8f080460ffffffe3fffffffcfffffc23ffcf2464fffe3c03ffc80460c34c34030d3f0420e3ce3fc38f38c460
  | 0, 13 => 0x1c3fc0037fb9f1c31c3fc70c7239ff3ef3c23cfb8fc64ffff3c23ffff3fe4000003c00037db981c31c02070c72004f3ef3fffcf88247ffcbf0823f2c82044
  | 0, 14 => 0x3c00030d818000003dc3077db9bfcbf0823f2f8e044e3ce3c038f38dc60e3ce3fc38f38c460fcbfc83ff2ffe3c71c31c02070c72004000000003077db9b
  | 0, 15 => 0xfffffffc0d000420fffffffc00000000f3ef3c23ffcf27e700000003bf7fdffb0000c3dc0000c01b1021002040802004000003dc00001b9bfffffc23ffffffe4
  | 1, 0 => 0xfffffffc70c0201f0000001c00000383fffffffff2c82044e3ce3fc38f38dffbfffffc23ffffe464f0af0823c2882044fcbfc823f2fffbdf000000003077c000
  | 1, 1 => 0xfcbfcbfff2fffbdf0000c0000037c0000c10c0003077db80fcbfc823c28820440000000000001b9bffffffffffffe464fffffffc00000003fffffffc70c02007
  | 1, 2 => 0xffffffff8f080460fffe3c03ffc80460ffffffffffc824640000000070f7fb9f1c31002070c02004000000003d77dfbbffff3fe3fff8fc7ce3ce3c038f080460
  | 1, 3 => 0xf3ef3c23ffffe464c34c34030d3f1fa0c34c341f0d3f1fa3ffffffff8f080460e3ce3fc38f080460000000003077db80fffffffc00000018fffe3c03ffc80460
  | 1, 4 => 0xfcbfc823f2fff85c0c10c01c304703830000000000000000e3ce3c038f3f1fe0ffffffffffc82464ffffc823ffc80040e3ce3c038f3fc460ffffffffcfb8fc7c
  | 1, 5 => 0x34037dc0d000420000fcbfc003ffbdfe3ce3c038f38dc60e3ce3fdf8f3fdffbffffffffffffe464000003dc00001b9bfcbfc823f2f8e044ffffc823ffc82044
  | 1, 6 => 0xffffffffffc80460fffe3c03ffff1fe0e3ce3fdf8f38dc7be3ce3fc38f381c60f3ef3c23cf882464e3ce3fc3bf7fdffb000000000030d818f3ef3fe3cfb8fc7c
  | 1, 7 => 0xe3ce3c038f38c460e3ce3c038f3fdfe0fffffc23ffffe464000000003077db9bffffffe3cf8824641c31c03c70c72004e3ceffdf8f3fdffb000003c00030d818
  | 1, 8 => 0xfffffc23ffffe464034037c00d001c383cb3cbfcf2c02044ffffffffcf882464e3ceffdf8f3fdffb3cb3cbfcf2c0e0441c31c3fc70c73b9fffffffffcf88247f
  | 1, 9 => 0xfff03403ffc00420c34c37c30d3f1fb8e3ce3fdf8f38dffbffff3c23ffc82464000000000d37dfbbfffffc3fffc82467e3ce3fc38f3f1fe0ffff3c23ffffffe4
  | 1, 10 => 0xc34c37df0d3f1fbbf3ef3fe3cfbffffcffffffffffc824640c10c3c03077d818f3ef3c3fcf8827e70000c01c00070383fffffffc30400003ffffffffffc00420
  | 1, 11 => 0x1c00000003c34c34030d3f1fbbfffffffffff8fc7cfcbfc823f2ff2044fcbfc83ff2ffe3c7fffffffc0000001bc34c34030d3fdfb8fffffffc40802004
  | 1, 12 => 0xf3ef3c23cfb8fc7cffff3c23ffc82464ffff3c23fff8e464fff00003ffc00000000003dc00001b9b000000000037db98e3ce3c038f3f1fe0f3effc23cfbfe464
  | 1, 13 => 0x1c31c03c70f7fb9fffffffffcf882464e3ce3fc38f38dc60f3ef3c23cfb8e464fffffc23ffff3fe4ffffffffffffe464fcbfc82382080040fffffc3fffffffe7
  | 1, 14 => 0xc10c3dc0030d818000003c0000000181c31c02070c72004ffff3c23fff8fc64ffffffffffffffe4fcbfc823f2ffe044000003dc0000001b000000000037fb9f
  | 1, 15 => 0xfcbfc83ff2ffe047f3ef3c23cfbf3fe40c10c01c30400003000000003047038300000003f2fffbdfffffffffffc824670000c3dc0037db9be3ce3fc38f38dc78
  | 2, 0 => 0x34037dc0d000420ffffffe3fffffc7c034037c00d001fb80c10c0003077c000ffffffe3fffffffcf3ef3fe3cfb8fc7cdf7df43f7dff3fa7ffffffffcfbf3fe4
  | 2, 1 => 0xffffffe3fffffc7cc34c34033d7fdfbb034034000d000420fffffc23ffffe464f3ef3c23cfbf3fe4f3ef3c23cfbfffe41021002040872384ffffffffcfbf3fe4
  | 2, 2 => 0xffff3fe3fff8fc7c0c10c3dc3040c01b034037c00d001c38ffffffffcfbffffcd36d34234dbf3fa4df7df4237dff3fa4fcbfc823c2b8e044f0af0823c2b8e044
  | 2, 3 => 0xfffffffffffffc7cffff3c23ffff3fe4f3ef3fe3cf883c7ce3ce3c038f080460ffffffff8f3f1fe0ffffffe3cfb8fc7cffffffe3ffffe464ffffffffcfb8e464
  | 2, 4 => 0xdc3dc02370ff2004000000003040c01bffff3fe3fffffffcf3ef3fe3cfbffffce3ce3c038f381c60ffffffffffff3fe41c31c03c40802004ffffffffcfb8fc7c
  | 2, 5 => 0xefdeffc3bf7fdc78fcbfcbe3f2fff85cffffffe3cf882464fcbfc823c2bf2044fffffc23fffffc64e3ce3fc38f38dc78f3ef3fe3cfb8fc7cfcbfc823f2cf2044
  | 2, 6 => 0xf3ef3c23cfb8fc64f0af0823c2bf2044fffffc23cfbf3fe40000001c00000383cf5cf4033d7fdfa0034037c00d001c38034034000d001fa0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0fc103f03fe000ff0ff18bfc3fff80ffcfffcbff3ffff800c00c4003000068fffffffc00249200fff51e77ffdb6dffff0ff18bfc3fff8000f00c7403c0006f
  | 0, 1 => 0xc640000006dfff00213ffd24912ff0ff189442db680dbfdbeff6fff3fffa6ca6fc29b30d87851e51c65478924edff0ff18bfc3fff80ffcfffcbff3ffff8
  | 0, 2 => 0xa53a513e94f0c787ae1ae39ab876db1259c59e49670f27f851e51c65478924ed03f03efc0fc01fff08d08c582346036aa60a61829830d800db0db08b6c3f3f80
  | 0, 3 => 0x5935903d64cf2787fffff39bffffff92ffffdf77ffffedff5105100144092480db0db08b6c3f3f80fc0fc103f03fe000ae1ae39ab876db12a6ca6fc29b30d878
  | 0, 4 => 0xae188002492000030003400c00007a60a61829830d800ff0ff18bfc3fff8059059009640f278024f24f7493c0c07f03f03efc0fc01fff5215229948493b12
  | 0, 5 => 0xa6fa6ff69bf0d87ffc0fc103f03fe000a6da6fda9b70db7afff51213ffdb6d92fffff39bffffff9200f00e7403c0007fffffffffffffffffa6ca63829b30d810
  | 0, 6 => 0x5935903d64cf278700f00e7403c0007ffc0fc103f03fe000fc05208bf01b7200fffff39bfff6db1200f00e7403c0007f5115121144492492a6ca6fc02362916a
  | 0, 7 => 0xa6c08e4a9b144a78a4ca4d429330c068db0db08b6c3f3f80db0db08b6c3f3f80db0db08b6c3f3f80fffffffd47adb6eda63a61b698f0d807fc0fc101486da912
  | 0, 8 => 0xfffffffd402db200fffffffc00249200fffffffc03e4927fffeffdefffbfffed00c00c4003000068ffffffffffffffff0000000000000000a6ca6fc29b30d878
  | 0, 9 => 0xff051003fc1b6d80ffffffffffffff97fff51237ffdb6d97000aedc800249268fffffffd64efb7875935903d64cf2787ff0ff38bfc3fff90
  | 0, 10 => 0x3fcdb6d97ff0ff189442db68059f59e7d67cf27ff03f01e740fc00dff59f59c7d67cf27eff7ef7fe7dfb9fcfda6ca4f429b30c878ffcfffc9472db6e8
  | 0, 11 => 0x5925902d648f2785fffffffe9b34da78db0ff18b6c3fbf80ff0ff18800249200fecfefc3fb3ff878a40a41029030c00051c51c41470924e8fff50213ffdb6912
  | 0, 12 => 0xdbcdbccb6f3f3fe8fffffffc0fe49ffffffffffd472db6e8ffcfffcbff3ffff859e59c65678f24edfff51e53ffdb6dfadb0db08b643f3680a6ca6fc29330d068
  | 0, 13 => 0xff1ac002db6855935923d64cf2797f7ef7de7dfb9fcedfffdbeffffff7fffae0ae38ab836db1059259025648f248551f51e7547c924fffc050003f01b6000
  | 0, 14 => 0xa60a63829830d81000f00e76bbd2497ffc0f4103f03be000a6ca6dc29b30d868a6ca6fc29b30d878fd3fd13ff4ffe78758058001600f200000000002b8524912
  | 0, 15 => 0xfffffffc07a496edfffffffc03a4926d51e51c6567cb25ef00000002bb52497a000241000000800051251025448924850210229808401b12ffcffdcbff3fffe8
  | 1, 0 => 0xfffffffc03e4927f0130103c04c00787fffffffff03ff200a6ca6fc29b70d97afdefdd67f7bfe4ed5005000140092000fc0fc103f87fe91200000002b0124000
  | 1, 1 => 0xfc0fe18bf03ff200000ac10000248000ae0ae18ab836db00fc0fc101402da0000000000008400912fffffffffffffffffffffffc00e49207fffffffc00e49207
  | 1, 2 => 0xfffffffc03249268fff00213ffd24912fffffffffb3ffa780000000164cb25875935103564cb258700000002bfd24dffffff7ff7fffbfdffa6c00e429b104878
  | 1, 3 => 0x51e51c67f79b64eddbedbcef6fbf3feddb3db0bf6cff3f87ffffffffff3ffff8a6ca6fc00320906800000002b8124900fffffffc03249278fff00e53ffd2497a
  | 1, 4 => 0xfc0fc103f83fe810081080182046030200e00c640380006ddb0db08b6c3f3f80fffffffffc3fff80ffffc313fff6c912fdcfdd43f73fe4e8ffffffffdfbdfefd
  | 1, 5 => 0x3f03efc0fc01fff000fe188002db200a6ca6fc29b30d878fffffffffffffffffffffffff7bff6ed033032bc0cc01f97fc0fc103f03fe000ffffc313ffffe912
  | 1, 6 => 0xfffffffffff6db7afffdbedbffff7ffaa6da6fd29b70d87aa6ca6fc29b30d87850c50c4143092068a6ca6fc2bb72d97a000000029810481051ef7de547a9b4ed
  | 1, 7 => 0xa40a41029030c000ffcffdcbff3fffe8ffffcf53ffffe97a00000002bbd2497fffcfffc9472db6e85935903d648f2685a6caefca9b34da78000a618000209000
  | 1, 8 => 0xfccfcd43f33fe06803f03ef40fc01dff24f24f7493c0c07ffffffffd442db68000caedc80324926824f24f749380c06d5b35b2bd6ccf3f97fffffffd47edb6ff
  | 1, 9 => 0xfff01e77ffd24dffdbcdbecb6f3f3ff8a6ca6fca9b30da78fec50e43fb1b6878000000000fc00dff51f51c7547c924efffcfffcb6f3fbfe8ff0ff18bfc3fff80
  | 1, 10 => 0xdb1db29b6c7f3f92ffefffefffbffffdffffffffffffff92ae0ae382b836d81051f51c7d47c927ef0000800800040200fffffffc00649202fffffffffff6dfff
  | 1, 11 => 0x30003400c00007db0db08b6c7f3f92fffffffffffffffffc0fc103f03fe000fc0fc10bf03fe200fffffffc00649212db0db08bfc3f7f90fffffffd44adb685
  | 1, 12 => 0x51e51c67df996cfdfff50e53ffdb697affff5f77fffbedfffff00e77ffd2497f000020880000120000000002b8124910ffcdbecbff3f7ff851efdd6547ada4ed
  | 1, 13 => 0x300036b8d24917fffffffd432db268a6ca6fc29b30d868f5ef5d67d7b9e4edff0ff18bfc3fff80fffffffff33ff268fc0fc10000248000ff3ff1bffcffff87
  | 1, 14 => 0xae1ae39a9834da1000c00e40030000785935903564cf2587ff0f7183fc3bfd80ffffffffffbfffedfd2fd127f4bfe48500100210004000120000000000092485
  | 1, 15 => 0xfc3fc137f0ffe007dbedbcef6fbf3fed0010001000400002000000002042010200000003f85b6912fffffffd47edb6ef000aedec0024926da6ea6fe69bb0d87d
  | 2, 0 => 0x3f03efc078016edffefffe7ffbffcfd03c03ec80f001ff8ac0ac102b036c000ffefffefffbffffdf7cf7fc3df39fcf8db3db0bf6cff3f87ffffffff6fbfbfed
  | 2, 1 => 0xfffffff7fffffdffdb0db08bfc7f7f9201e01c64078004edfecfcf43fb3fe878db0db08b6c3f3f80ffeffdefffbfffed5925902d648f2785ffffffff6c3fbf80
  | 2, 2 => 0xfecf6fc3fb3bf878241243109040c01202c02ec00b001878ffffffffffbffffddb2db0af6cbf3f85db0db08b6c3f3f80fc0fc103d03de000f40f4103d039e000
  | 2, 3 => 0xffffffffffbffefdff0db08bfc3f7f8053e53ee54f893cfdffc51e43ff1b6df8ffffffff6f3fbfe8fecfefc3db3df878fecfefc3f33ff068ffffffffd7bdf6ed
  | 2, 4 => 0xd80d8003603f20000000000090404012ffffffffffffffffffcfffcbff3ffff882c82cc20b301868ffffffffffffffff5935903d448d2685ffffffffdb3dfa78
  | 2, 5 => 0xaecaefc2bb36d878fe0fe383f83ff810fecfefc1432db068fc0fc103603fa000fecfedc3fb3ff868a7ea7fe69fb0dcfdf6cf6fc3db39f87858058001600f2000
  | 2, 6 => 0xf70f7183dc39fc80d80d8003603f2000ff0ff18b6c3fbf800010001800400302ff0ff18bfc3fff8003e03ee40f801cfd03e03cec0f801fed
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 311 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 311 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 311 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 311 then wireAt i else 0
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
  | 5 => 65
  | 6 => 1492
  | 7 => 3078
  | 8 => 773
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfedf31a1fadf2db3f75812a4f45ca56ef032f14edd1a5b1cdcd32592dbb64a29d7fce9ddd745ce8ed695cf4cd4ba9f6bc56acfe3c1cad5ddc0ca9602c0c1e80bbfffa1c6bf097fa3bd3e4b8cbbfec185ba3899e6b9d63826b877b753b5a82bdcb2255577aecf1ef9adfa9360a425b080a246dc099f36a4059edbc4f59e3acb9c98e5a94e98d063c38c34c73d7f3ad27b7e2718977d2e9b48783c0fdd720e62b06d06823b6a452c0161409a835eddc76f593d15ef57209e0755b4f36e555569f05027132450028a4c4b4d58c6498224af3a5dfa6d3a56ba9738b6d6a131c67f5f31427e4429888a8213c50ca5124f6a3610b73dc110b521ce051e750200ce8aea
  | 5, 1 => 0xff6d6abf
  | 6, 0 => 0x9f6f7cb09f376ad09eb63be099670d30992267b098a3f7e0984ef790979a5d30964dfcc0952c7e2091854260905670508fdd224087f07af08770ba6085af385082f0f6c07b7a55707463008071f62de070bcdf006ea668806e4120e06d8a11806d1a89e06b64d8c06a0c8df0691e039065f9d9b063ce63f063251c40629371906281255061e846306052ddd05ff60e205e6e33005c9799904f0906104cbd04b04b7ffe7044c27d404443a8d04100dba0400895103edb2b003d201c103bbb14f0380652a035a9919034e824803488a2f0342f9cf031bf14a0308810602e58f2b0153d1590123ac530123519e0108403400c57b1800a0b27c001c4d2e0017740d
  | 6, 1 => 0x145e7f4913dab11b13ba7a1213a576c8136e8571135d2aff133336b61313b31412f5696812aa21501257b2d712546a7e1225904211de82f511a454ca11719df2114f2293112948161105b1e811035b3110dff4ad10d2472810c3d5a210b35c8510a6e896109eda1310704d6c105ae33b104cc9361016a5eb101437aa0ffc5e130fbe3d9d0fb28dd10eccb7400eb8d46c0e8b55da0e83f3810e2eec270e0da8eb0e08b2710dc001ce0da8ce080d8687440d802d980d7676890d5d4d3a0d5091710d0f622f0d0cbbba0d0876b00cbb9cab0cbb847b0cb3a5d00ca8ca970c477da10be31cbf0bc79bae0ba05b630b895e7c0b5f40c90a5e1fd10a58b1670a42f495
  | 6, 2 => 0x22f9de8222e4ba40221357eb220904b421f40ce021ea9e2f21c1268721a84b1b21939149218fa940216d345e21647c09215ccfd321274c852118ea5b20f6eeb220d86c1b20c2b356208a8efc207cbea62053d89a1fd528dc1f9c44651f68bda21ed67a9e1dd8c7ff1d79ceb11d779a0b1d67fb0b1d62fcac1d2cefc11d15d06c1ce5f0361cc96b6a1ca8ccff1c70b31c1bb968751aa3f2cf1a8a4c6d19ff4c3119c38a7c198e9dca186a5f59185d4a4f1799c77d17971c811743e8ae173fe41917292fef16cab25b16bbee7316b8164b1678d054162ca5cf1615b49115c0106615bdf7a2158d7e83157f9bb8155e02fc1542117c14b3d85e149b07df147c368d
  | 6, 3 => 0x2bb9d7462bb70f972bb5fe092b9da1a42b914bb92b7ac2912b64216c2b1f9dbc2afce4ed2af417682aedfda82ae9d0c82ae7ecf32ad8e4602ac984862a836b2f2a82788c2a70316f29f9425f298caa25298a0fb12975b36a296aa2a9295f47c128d60872289210ce28910cf82874eded2856b77d284ff25e283cb50627f7294e27db242427b3729c272e6faf271b5b8a2702fa55268be47e268b436d267f54db2658552a2627288525d70bee25af719d25a631e72582b329250b544224fb6dc724f6bc8624e0ea0c24dbddaf24d47ad724cd3e8824b96a15242e8a982402d8e52382f04e236dd29623666b822360470f2352dd68232e44fd232d97d4232657b6
  | 6, 4 => 0x36c793ea36928698368022d5367939aa3657f9cf365527443649991135fe3c8235bf16ed35a2e211359e08d4353474843528b256351c9aed34afe29134702ab8340d192a33d88edc33a7524d333471313331475a331b23c232fc7e7c32cfa2f43282abad3280339a3264379a325db36c32529a1c31f5d03d31e6caf631e19a6431d8a74131c2fa62318b015131206b47311f78a4311f4b1930de5e0a30d49dcb30d1266330afa3e630a147bc307f7da3303cf1082ffd98062ff09e262feb82b12fcbc7242fc211d62fac02022f98c1712f666c102f48646c2ef8c3142e9ee10b2dbe0ca92d4c088e2d4312632ca20f472c9221e72c0a485e2bdf030a2bd39214
  | 6, 5 => 0x44b5f23c443e3f5b43f1f04c43cfd02243995d61437e741d42d567a842ba626842ad9c65428c1cbe4206f138417ae7e7416af65d414480e441204cd841023b5f40f93c1140e6175640bcb86840af24ce405e842b402365333fe232c13fbed2dd3f9c6fdb3f7a17883f5d313f3f5a7c293ef935f03ec7a84b3e83a7693e5b5ca93e2c74803e0300bf3d7ac91e3d6089e83d5348c13cd089e93cbca7153c9d50d23c9b9aeb3c8cf5fa3c3a22923c394efb3bc2a2153b671f7c3b4822d73b411b2a3b0d53a83afe3f293aaaf6cd39ef7bdb39dcd06c39ba1cff39b2d81e39a42e0c39997e9438b4c71738a6759d386b5edd38293e91374039b9373f677836d9b4fc
  | 6, 6 => 0x504bdbf54fbd7f2e4fa727e14f7647824ef4d0ab4ed1efa54e875dd94e5a38bd4e52ddbe4e1594024e09ec584dcd1f6b4dba12d74d976b234d702f384d51a8794d2a24134cfb60fe4cc83f594ca2cc974c353f404bab9a374ba2242c4b769de14b6882954b2e8ede4b058b684aaab5b84aa95f124a6cd03a4a50b12f4a33c3f84a2bb5a04a2692c54a1f268f4a03b26749bd3b1e49aedbdd49731193492e513d48f626c648f5460848e58c7a4857d09347c30cac47828a3647732a2147715198474b801247468a824717dbbc46ecb513464ff956464e831e461717a045eef59445d842c7458f4e45458cc1f94561720445526eb544e6655044d7d65b44c20f76
  | 6, 7 => 0x5a4a08f15a04ed7b59e8d94359a036fe598ad6ed597b30855959d7f4593d0b1258da47a158d48bce58b353aa58b0649b5866941357907cce576b9f39575cac735749b5335743c5bf5730b19a5729bf2656abfe705692c1015669efa9564427f9563cb1a0563c195a55fe9ae455f2918a55c0b7f8558e4334558c26735563a2025559e168554174d954f738d554d66e8754c8603f54b869e753ed5d7f53cca1b353af0c86539aae57532180925317ee905302a8de52c635ad52c22fa452bc809952921e1352765ccc5264c9a15207d8a351c993fb51a3b22951a0942651925659518122c75134b7455125421b5109f90250fc801050e4827550e44819508cbf0e
  | 6, 8 => 0x642267a1640dca4263fed17363eedb5963dbf1156393c7bd63871a8b631b80b262dfa72962df42bf62ce657462ba08316284d2336264360b61dd0d9d61da81d361a4ad946144ead660cd395560c081b760a1ed93606f9614605ea1ba60566cc5604ccd44602b50d25fc4a3aa5fa93c545fa1c0d25f6d1f7c5f6aa0325f3c4d2a5f389a325f16df6a5f1683c65ef7a2cd5ed0f1775ebc98d75eb484ae5e7acd525e68b93c5e33bce65df9882c5de3db2a5de0c5d75dcdb1b25db463d65d77c3de5d4066905d16f7cf5d08fc795cfad8c45cb102285c86ba0f5c65144a5c1eece45be871f25bce51b95b95e0415b8c0a0e5b7b41965adc879e5a6b7ab35a4ca49f
  | 6, 9 => 0x70eea81f70e9203a70e86a5570b2846f708b5fec70592c3970422e57703777bb7017dde970158359701232276fc691696fb5b6716f4bf27a6f2df91e6f0196156eb288006e16470a6e13b8366ded31a56d91c27e6d89fff96d54d6386d543d876d36bf876ba986f06b6f987a6b02950d6a74f53b6a626b8f6a241aa369ba77a169b8f0ee69904ec9694fe006694eed6368e5cf9068dc8f8b68b92ff1689fea2368799f2c6878bb4368603c73682bbc9867f5d17267d9eb7967d0eb4d67bb5db4674befc16703a94466fdf51066c4cfd966b9cca8668b3337666f142c664a189d663ccda865e920f065b383de657e37b6655184c664f934c964e48159643b0360
  | 6, 10 => 0x79c3ce9f7998894b79739b9c79630c427955c5df79531d0879486cdb7932640878d5bbb1789e55d8787fc807787c20127870a2e37848bbbf784552ee7830bf1a77fab17377bd7eb377b43efd77a5f060777bf3f97748b13c770760df76e9eac576bdec5a768ad168767b9d51764bfcf3764307cb760bdc4f75f1ac86756009ed7526452274ec1add74b26e2c7477ac377461049973f2cabe73d955fe73a9545e739c6715737c5768735ebc8e73482223733d2259733cef7d732b29a37311877d7304fbc8729e9895729563f07250caf3723f2ed4723c687571dcaed971d3a2cb71cbd6c071b9830571a852d6719d63fa718cd3ac713103a37111f5537108f048
  | 6, 11 => 0x85f4748285d85577859fd3cc859c958d858c94e1855258d8852329008506865484bb6a6b84b750ed84b1c1dd8485603d847bb0f284608b3e83fc792483d062d783ca45ee8373aa1f8355507482e9bdb182bd6582828059f08250787982387b2182332726820e872a82064d6581d532ee81beffd98141cce880e8a84080d3660f80bf2ac680854553806b5bd78035896380196a587fe4661a7faf567e7f989fae7f1c29d27f19202a7ee8551e7eb988177e5a71b87de3307e7dbdeaea7d9d7ce87ce5897f7cc2e3007cafcedb7ca423e57c473df57c328caf7c2cfebf7bd59cf87b6e0d787b557b227b48ea9c7b3832d67ad0a7227aa4ccd07a8f16ec7a39177b
  | 6, 12 => 0x90e37c53909ba02e9081cf049073b6499006b2dc8ff4127c8fde2feb8fc9a9748fc8f4e78fa90e0b8f35e3838f2f69968edab47b8ecc52dc8e953daa8e13f7218e11a9088e10b69a8dc876538d830c3a8d26ad948d07ff868c9d4d978c833b648c810a2e8c0b847c8bfd88f18be9103d8bade6a28b94b4308b6a55778b02f4388b01b4618adf06d58ac3da808aab7a3f8a9e96a18a467c3b8a34f76c89a23c7b8980353e894e46cf88fcfe5588dc5e9f88c5b79a889a3885882f52c48825b57d8821d1e187f346a287efca6c87ef52b687ecabec87a1782b8759faf8874fc43f874ae248873b9187870de19f86a071d8869460328663a04b86496ea7862e0cea
  | 6, 13 => 0x9ca008139c556d109c178adf9c0b65d49be869a39bdf60559bad916f9b7b5e399b55290c9b4865e59b390a019b156f8c9af2a3719a10fb4799fcfa1799b58b9e99b24a81996d56e2995692149954979898c6984898aa793d9845b03d983779b797ef513d97df84db97af11c797957e6597942172978f500b9777dfec972bee0196c080f9961d435195d16e4095464c269518e59b9512f36b950f75da950010c394475bac9440b4219436e1fb9431726593fc760f93f7807f934d9a2d933b4af0931c84be931b7a5f930919649307726292f7e06d92ca9add92a884949267232e923926aa91dccc7291886ac29166e83991662ced914b1dc691027ae390f92980
  | 6, 14 => 0xa8bd87b7a8a1c46fa8909840a8782df0a870a461a8403b3ba7b3172da78f4836a7592fdba6ea7df4a66f7140a6201a54a5fe841ca5db284ca5838734a57b9e64a53b08cea530e784a4d691aba4aeb6dca46cb09aa441b36fa43c2b85a3ee1967a3b0f630a2de989ca2bb2e9da2503d3da2260f2ca2096dfaa1e57330a1c639a2a1a82ed2a192759ea13d2202a12802eda0f952f0a093a6d9a08bc599a087ff2fa04ac804a03bdef99ffea3059fcac5699fa6bf909f6861d19f17a68c9eccf3839dfb3d539dee93559ddce9239dd3b47e9dccd3d09daf83b79d80f9859d5ea6fc9d3c9bf49d1aff679d13f6189cfcd1f29cf1c90c9cd72ed59cc54da79cb65aa9
  | 6, 15 => 0xb22e9d93b1e10d91b1d2b0c0b18b9460b18aa1bdb114986bb10769c6b09dde73b090a966b08a7d7ab07ddc9bb0492cadb0361ea3b0133c5eafe89202afd1c7efafca3576af35d473af2d9858aef7fbefae5749d4ae3f5f9cae33b7f2ae1798e7ae0f20a9ade9db15ade4d713add504f4adb10d81adae7005ad451a4dacf76471acf22073ace1802dacdbf53eacb1290eac83f678ac745010ac453803ac269518ac223f7dabe757e4abc3df94ab9e8267ab9acc3eab98e403ab4ae430aadea1c5aa899c59aa6be325aa2956dba9f04fc8a9e0dc83a9cf09e4a9b3e777a99da953a9814cb9a968953ca9534a23a9167547a8fc3611a8f41ea8a8d7ff9da8c2d320
  | 6, 16 => 0xbc3227b9bbdeef1bbbb81129bb9909aebb975fabbb8eba4bbb41cdfbbad30b04baa22a8fba907b87ba870e0dba7f2e04ba39708bba0f5725ba05cc35ba04a7adb98452c2b97141a7b9560ce7b8d91b38b8b65bc9b864fe22b83c9481b839177ab8350a60b6d510a0b6bf4edab69c1f38b69bf04fb688c900b66e8be3b6392766b62064adb61c5d24b60e0b2ab608ebfab5d36433b59527a1b584ccc9b55d5596b53f94bab5399280b4f449ecb4be85ccb4b38b69b4790ae8b46c53b1b462bb1eb461afb7b444b978b41b2a03b41441d5b4052a77b405019fb396e31eb382cd08b36d65c3b352f7ecb2edc3a5b2eb5cb3b2e752aab2bf3f95b2bdc335b2663f07
  | 6, 17 => 0xc5ff2759c5fd5e6bc5e4d03dc5c8b132c5b437b4c582f02bc52120bcc502377dc4da7c2bc4a96874c4931119c487696fc44ac923c42c3441c42665adc41d25f7c40c3ccac3d0e2b5c3921325c36db096c3524bc4c3309746c2aed5fcc26a3e8fc24e1f84c244a440c1edfd95c1e1f4e0c184e298c13d5ef2c1326504c1175cc2c0b523bfc0ac573dc08a4bfbc0816745c07565e6c06eb141c062c9cfc05946dbc04388ffc04356e1c03e6151c021bcacc01f3f2bbf85ac3abf6de2c2bf62e34ebf3f53c7bf208bbdbedb49bbbec685c2bebd2cbbbeab353fbdcab617bdadc90bbd8954b1bd6f3cb2bd5b84ffbd504e29bd2d403ebd06c96bbcfb2c3ebc7123b4
  | 6, 18 => 0xd24f82ecd230464fd22eab12d22b0b99d205b6aad1d41efdd19c6ca2d1812503d16846ead1356b0dd0d14444d0b06760d05dbf06d04f9b51cfc8eff6cf5ff9c4cf3512cccf183bccced327b3ceb3e518ce8cec50ce5a5944ce4e9aadce42bb34ce0fb581cdef0fa4cddf4c90cdcd756fcd217cc5ccd0c62ccc72c7f8cc700ea1cc4c3c93cc2f8a81cb91aafacb47fb69caf3d0fecadfa874cad7f953ca986af5ca7e7a80ca6edb80ca58b31cca1a1575ca175752c9fefcd0c9ac6cdec96b0b78c943b2c4c935e998c9311a3ec912f112c8ba374bc88afdadc83b95c5c82d84efc75a2424c757de2cc7560118c6ebcd4ec6ca6af1c68314e4c68240b9c6774a18
  | 6, 19 => 0xde38dacbddfc13c3dd92a514dd580b4fdd32c501dd14a80cdc943abcdc759599dbdd4967dbd77df8dbc63c43dbbed725dba00e1edb2c04c2dac4ed1edab4de7ada5fee47da4401d3da2d9e85da14dabcd9d7a391d9ce5eded9b594cad9930d2bd95cbfd6d9428e32d8ec4d9dd8d1bd2cd8cad74ad8c0b7bbd83bcf6bd8327f90d8122233d7ef799cd7eecd68d7e64eb4d7d064fbd774d07dd760900bd71e3e92d708d53cd6da56a0d6af5112d6662791d5810147d566f8f9d4fe7a4dd4f8d4aad4ba5311d4919ab1d483611fd4535f7fd409dacad3a915aed3a412a6d3903bd0d3315ec6d32e08fad2fd472cd2e32d08d29a5259d284234fd277b40fd2713db4
  | 6, 20 => 0xe7300186e6f5959ae66f8da7e65722a5e65392e9e64cad07e6484d4fe6440e80e61eacf7e5d1a48fe5c27422e59e699ae5927282e5858539e51701ade4743dc1e46007c4e4471a2ee43126cfe4028471e3592adce3573be3e31bf172e31a21c7e2f7c993e2daed01e2d23e5ee2633c5be24836b6e1fe4191e1fd7feee1fa3a62e1cb2dc0e19ed56ee1996e53e175b772e14c5bb8e10d16ace0d9c1bde0c195dee0c0eb3ce0b33483e0a17cace0791c00e02fd22ae0011f11dffdb81adfec7292dfd68369dfb1b0eddf9740e8df8c8e36df898c22df597a91df5762d9df3d5b86df34a477df0641ccdec11d96de6b4fc7de648a05de53d5edde4beef0de495b95
  | 6, 21 => 0xf19da2def1822d02f17d1e6cf1673bdbf0c5da8af0c0fe78f07df721f07bef95f06f6da8f03c4f91efdb0eb1efa938b1ef96ea10ef10aa6aef053541eec2d005ee8eec69ee4e4897ee436b9bee075457edf3763aedac6687ed648c57ed23beabed1a754becd12ccdecaf9298ec742e37ec6e41d9ec62164dec27a291ec14b570ebdb5e66ebce88c0eb9cda82eb86c48aeb865a11eb7d9de5eb3e5dd7eb3a4ea6eb3354f5eb1f124deb17dabfeb01a236eae8bbc4ea8d40fde9c59bf7e9bd1edde9ab169ce978d65ce922a3d6e90eaf4de8825c8fe84ec59de825cfede80a176fe8013caee7e8f3aee7c0937fe7b718dae7a47474e781c4e5e76d1ad6e750349b
  | 6, 22 => 0xfc3bb189fbfdfb68fb6ed06dfb5b5606facd09bdfac0f34cfa99b34efa930b2ffa8356a9fa6827a4fa66e5bffa0e42d2f9cb3cdef9c085a7f96890cbf8f7a3a7f8dbcbfcf8d0d464f8cf04dbf8b07c07f8a879e7f87d7e56f846d447f8111979f7f56088f7b3ff22f7b03f87f798e874f78b84f8f75c5a93f73fff65f72d733af69881caf65b4ab0f64e4d44f60ad8ebf5c90212f55cc843f524d58ef5028d85f480ec5df45fe691f45141a0f4284ac3f40c0991f3a082b4f36e2ce5f3556393f34a227ff33e2b45f334fe84f3313dfcf3112e4ff2d19f4ef2962ebaf27866fbf224ac1ef221ca1bf1e2bf5cf1e0c477f1deb6d0f1d13f5cf1c09147f1a1af97
  | 6, 23 => 0xffe6c70fffbbdee6ff844943ff3c8e7cff199a10fefcb208fec5a7e4fe92038efe88033cfe4e5997fe435339fe3b97bafe1affcffdf9659afdb3413afdaf27bcfd50dc95fccb1e42fc7a3de2fc630431
  | 7, 0 => 0x567fa51055450540544cdf60532d23705248c3d050cdc22050caf6c04e70ca904e4e8ea049776c2047e8d1504652ff004546ee30451253504100dba040927d803ffa60a03f72aa803e8aec703c8775403c1e6e303b6a79003a7a7ad039a82b7038c16710360aaa70354cea9035072c10342f9cf033a0ff40335143e03337d3b031a841f02fbbdeb02d338cd02c4fbd302a7ea25028e48480288edb0025ebca50241f42c023e56a5023de7c8022eafa30229321f021dfac8020d503801eda1a001c75abc01bf50c301ace790019520ef018e690b016d7b8201417d7101189fc6010155d700fda5aa00ed938300d64fc300bd628100aed0e90010997e00030e7b
  | 7, 1 => 0x971ca1b096465950956ef760953c412094b9571092ebe4009280bb20918ed4009188e4c090422d808d68ecb08a3946608a2da960895d5190892ea830889983b0875c2bc086df8bb084d0db80841b03c0828fed70828faf60822c4d2080df7c008026f1307e5086e07dd5f7707c8d1c207b56b3407a1618d0798ef0d077ce1a60777a26e076568770749dc2007493bb1073e63370706f40606e0c14b06da0c8306cc483f0694c235068d4b130674bcee065bc47606487f4b0620bd3c0610f64e05f4b00505eae67805e1d8b905e1281605da15a005d2cb9505c6c8a205b329cf05b2eac505af336805a102cd0587905b057d8205057b19b9056ee171056af0ba
  | 7, 2 => 0xed4b88e0ec8bd320eb3ce750eab8e090e86711a0e8522c40e8208860e58868a0e4d53920e0b84730de5c3200de050250ddd55340db6ae630daeef0b0dad92050d8687440d6894400d31c24d0d3101500d0cf8c10d0bf7290d0b4b9c0cb2e1170c9f1b370c98f7a20c98ae110c7ed8d10c684c340c59628c0c4b673a0c3025590c2ff16d0c1f09b30c1de1fe0c1a821d0bffe66c0bcfd24f0bb355150b5c916b0b4cfe0c0b36b2d90b236e970b2172030b0d46330ae4a7740ac78f9b0abd1b4f0abbeaee0a9cd3050a75aa570a3a77c00a3782cf0a3643350a2c36150a1cef110a110c4c0a01adfb09d94c0b09c030ca09b7834a09a70b72098a3f7e09772b59
  | 7, 3 => 0x154d4c8f1537b5d8152d86e315290c871515e26114e3a8c014d158c514b7c4bd14b726ea149a4ea1147d503d145be6f11425a52614236703141f8fdd141a49b213fda56313a260fd13903b3e138bc72e1383ce79134ffb8f1338b6661332ca01131fe96f1313b31412e220cf1288b046128628ed12824bf1127d3d8e127776401255565b124ae4e61218d9d31205328f11e861ff11cd590511c9fc591182c6e9115cfd851158bc8d1149f222113c00b61117f30010fafe6d10e31f4f10b35790108dfb0010873aff107fb85f1061081f0fd4c59b0fcf05c80fb5ed580f856abc0f7d0cdf0f747f2a0f6189e90f51ae2d0f1d47e30f0af8d30ed51c0e0ed4fd10
  | 7, 4 => 0x1a47a0421a28899f1a20ce9119ed676819e4b47719dee4d419ce14f019ab1c6a1990580c1984a60c19728323196926bf19653e70194a9f68193bf80a19324a89192f3fd61927c55919232905190ff76018c367c318bc18ae18bab78118b812dd18b26e22189eabce188f0b2a1815829317ec8ed517ea9bad17e17fa417c5c23717bf419b17bd685317bc20f017b2ae1217a41e7e1779933a1769b970176707ad1763243a1747ce4017345874172afb181702826616c7550716c4ecbb16ae4cb7167b9a00166c05e016640b2d163d5ab7162cb3dd15d7940915cd944a15c9182815b8b1d515a42fb5159b56a6158cf5071571fd2815653d6815554fd0154ef378
  | 7, 5 => 0x1e90cba41df5c4f81df400891df000af1dec902c1dec22431de4ce581dda717e1dd645d51dc0ed751daf8ff81daa88951da1c6791d64beba1d490ecc1d1ff9bc1d1e19bc1cd5a4881cbb6efa1ca711891ca6a0f71ca64f5b1c9476741c9385c61c92106b1c8c110f1c7cb0cf1c6ef0421c6686f61c3444581c27ef0d1c166f5f1c06ee511c05cfef1c02e4e51c023d801bf4b44a1bdb1f341bd07d241bba40231bb8628c1bb3f4791b5aa7ce1b433cf41b4255d41b2f67c21b171bf21b02258a1b01564c1af7262a1aca7bc81ac7ece01ac5371e1ac2a53e1ab65c491aaa63a81aa077081a939d131a6dd1431a6c12561a69fe841a63bf4d1a5d9b581a4881dc
  | 7, 6 => 0x25836aef2567d9b32519ac8b2512c07024f7543824dbddaf24d6cd2e24a6e15924915091248db16a2485e17f24295ab6241a1c8a23efb98523eecc9523e9137a2399309c237b23f3234f6a07231e048e22bd091922a00280229a109322904368226e339a22696ae8225db3062242c7d021f0ebfc21da66e821d6d258218a64562185dc37217a002e21701c6821648528214d3e852140d9ce2132c46a212e936c212d177a212bd532212aa4002125b1672118d8ca211250652110166e20e8a09620dc7ec920c55f8720814bc420702f97205e88a12056771b204bf758202df90d202d5824200a15122009c0211f9c44651f5033921f2f304f1eb80c511ea9cc22
  | 7, 7 => 0x2ae3339f2ad101ba2ac299d12a9e670e2a7f6c962a77a1e52a71985b2a5259ba2a3e98622a37c9d22a14a1692a03f87229fbfd3129caef382985845f297cc0d42935e746291ea95329199ff829183f49290b947c28fbb0cd28f2496d28ca102528adde4d28730de828708577286f8452286eb3dd2850803028226dd12808992627f2fc1927d27a5a27c003a927b5d8e227af507d27817c292773e486273c4f3c2732949c2730f4cd2726dd472724f3bb271e4bdc26fa869a26d06c1026c3d49426b16b6126a6ede52676229b2651e9af2639447d26216ff326144d3626099ed525f197ff25d65cfd25cc306725c57f8825c0e50e25a5364d259e3e1c25975850
  | 7, 8 => 0x30ac10c23088d92a303e0b7a302f8f993027f2682ff39f242ff35bab2fd2e75e2fb4080e2f98a1c82f8556632f7e3d872f7e31ac2f7e29e22f7aeeb72f543ab32f2664432f0d858f2f0037b12ee6a1a12ee11b4d2e980a812e91ec2b2e7580902e6a76532e5d03c12e4f101d2e43c3c12e2cb24b2dd94f542dd025012dcd64312dca65fb2dc73e3e2db8ca292d81375d2d7eac952d6c76452d6425af2d4d2e3b2d48cd4d2d0e39ee2d0b08af2cff9cf32cfda1512ceb468f2ceb381e2ceadb072ce182462cdf28f32cd48a3e2cbfb75d2cbf26472c7be8862c65297e2c10055a2c002f4b2bed68c52be357312bdf030a2b8b31f12b32a9b92b3208062ae781b9
  | 7, 9 => 0x35db1d2535d968a535d7765e359077123551a029354c0f9d3535d36d3515066c350001c734ea9d8534e9bb6834d83b1234d143a234c7ce2534aeaf24349436d8346473883458ce583457b94234541a51343106513405bc7833f8bf9833f8b6f933d3bf6c33b8069c33b2c29e33994413338b145733718a563334f23b3309ff4532f430a932dfb21b32c69f3432c206873292f62f328a68dd327951d13260b7ac32559f43324ad9dc3233f9b831f5d03d31da1a7e31ceea5331ce712d31c427d731c2409731bdaf9d31af429a318aecc0318ad8e131810abe31422809313770bc313082ac312d716f312d020f311656bb3107d3ae3103599930db987a30b1a181
  | 7, 10 => 0x3af694ca3adbcc2e3aca73853ac9ad803ac456db3a9e17353a8e31643a7a6f103a76391a3a75cc833a4fc2b63a4a02173a2d2a563a2436063a1fbb533a1a85c33a12eddc3a12271c3a0ecb513a046aa13a03315539edf01039a4c267397fe1c03931a1f839172b0f3902ebba38fe1c8a38f9f1d038de45a838db6def38c12eb938a7855f3899b8e1388eec623865c14c3846c73e382fc3c3382d8f77382a570f38168c59380acf453805462e37f1618c37e20651377b940f37739302376a4f693741db1b374100aa373e7ec636f1a5a336f04d9436f03f6536db0b9236d40a5d36cc8fb136bb1df736727dff3661bf25364722363622fc1e3607119c35e5f043
  | 7, 11 => 0x404999094027bccd3fe11e263faa646c3f5f549d3f5b35893f51c0663f47c0483f4403eb3efbbcfe3ee3c7563eb38c713eb167ca3eadf8b13e9ebcd13e9204e53e713b423e51fe3b3e4f23393e3a661d3e398b1a3e2424c43e19f81b3e1439d73e098a5f3e049c783dde00c23dccbcab3da834923da55a963d9603653d71fd593d6f2a1f3d4d45463d43831d3d4156033d21d1683cfa499c3ce510603cdcff4f3cc98e253cc6eb813ca51e343ca411b43c8cf5fa3c7eb0e93c5fea2a3c15c93d3bdf9bf93bd23dc43bb4ec173ba453603b901f663b879d9d3b86bb803b819cd43b7aa4333b749aa03b44936c3b422d213b2c7fe23b1fa0fa3b1437703b0bddbf
  | 7, 12 => 0x44d5ebfc44b139ef44b0b53e44ae4d90449c0657448b58424488eff6447f5f9c446609b644637b7c4449f6dc442d00d14420251d440c2a3743ff470e43f8662a43f4dd9943f00b2c43e12dec43c11da543bbce6943a2f63d4398ddee4376329d43662798433fa33f432ead394320af4b42f1942f42e4851042aec369429bb6704266f78e424d2c9b4246a26b422c7f4c421393b5420847614206f1384203720541ea936441deef1b41a633a641942d61418bb65441863cb0418491fc4183d824417c5d424177097541588a44414f9a654138c8294111d70e40db784a40d1b1b940bd4a3540ba3bb340ad8b1d40a60b374093cf934093082940811af040557fc2
  | 7, 13 => 0x4b435eac4b36c4a04b2460544afc9a304ae5e7da4ada94f34abb17904a91ddb14a65bfe64a4cd7ba4a0a94454a07ce4749d75a5f49bee5ca497e8ab749731863496ed6c6495faea7493476e3490ec1af48efca7f48de1a5a48d983f048bff03348a64b99489f703e4861424c483be76748312d7948185d2547ef23c5477912bf477294e6476cf968475a4a4d47468a82473a6d9247124188471022a146f78d6b46f3f1d646a5aa934695e5d24653b4374646e00c461df00c460ee11d45fce37f45e12de845bd00e6459d1a4f459bebe6459a7aba4595190c4561370c45516817453e5a2c45379532450d57a54504bd6645005d0b44efaef644e96cf844e281d0
  | 7, 14 => 0x51d54e5151cea8ce51c993fb513f899f512fe88d51004d2d50edc22b50eb94b950e28de450c13ae350a4ce5f50619e135047ce8950350d14501a2e3d500d7a315008758d4fbdb5a34fb750c94fa77cfe4f93beaa4f5a6fd74f47ef4c4f24ab4d4f1c75a54eb55d3d4eb504874eabf50f4ea719c44e93accb4e8c23dd4e8393474e8225634e682ae94e3c11704e2ee3624e1c7b884df6d1214da171e74d8edfa44d57f66f4d3f20ea4ced57874ce69ba94ce12a5a4cbb6c7d4cba213e4cacc4fc4c8b8f134c89535d4c7de44c4c74d9df4c353f404c1ac3744be543dd4bd7c0734bd57f1c4bbb60d74b9779ef4b7aa66c4b6d7f204b665da04b5cc0de4b43aa9c
  | 7, 15 => 0x56f51c3656f2aec856ac946156882d2e5685c9dd56590b95563fe677562c1268562b2e035622538d561755885604e29b55fd98a955f262bd55ef4f2355eaa36555dcb79c55bd28bb55aeacda55abb4085593c9de55825803557784d6555672e1553eb09b55293f5f550d954954dd936354b9eeba54b1d5ee548e179a5485ce8054617bf95431b23f542a9fec53f6003c53eb8e5953d589f453c3f8a453a427635360be5f5349833c5344c02b533d603a5333ba725329a815532867b253272c7c5311d9f7530dd6955306af8f52fe543752f219fd52d1820052b46d8b5271f78f5270ec6c525ccee85253a77f5250435052481f37522cf0d15226ff28520c3816
  | 7, 16 => 0x5bc63f775b9966485b791fcb5b60eb4b5b56eed25b4c7f215b3a98675b1e795c5b1760205b10def85ad711ff5aca5d735a9cf1fb5a920e985a86b4fa5a7e49e55a70c1f95a68d8a95a64b4d15a5fdbb45a5e88025a4d2e935a10c59a59fd0b2459e3c8af59d88ff45996f09f599470e7598f6cca5979ab675967199a5954abc0594545ac5943b1655931dfdf58f0391a58ef4d3d58ec85ee58c2ef5958ac0a5058a7d399588c1fad585ccce35845bc75583ded81580aba2258039e4a57b9a525579d4d45579b647d5792d24c578e7901577f4572577dd5a25771098b5769d3f6574d8e6e57359e81572aac1e571a8f895710d06857106ce8570229de56f6b12e
  | 7, 17 => 0x609ba710608f01096088c02160656e9f60226293601d50b95fee331f5fe245c45fdec53c5fc91f585fae7b465f9ed8945f8387e25f83829a5f6c6cfc5f66e6445f4dc09b5f389a325f16df6a5f084a655ef7a2cd5eb338c75ea09e625e8bb1c25e7af2565e790f115e68b93c5e1348635dfd04b75de69a595de4de8d5db7a25f5dadfbca5d97f1e35d95a99a5d8fa1b45d8de1f65d80d9fa5d7c35235d5851685d4a536c5d470a605d4631575d45a2725d42352f5d317bad5d251b845d1c83465d05a0265cfe36915ccfb9fc5c99dfdd5c8704475c7c04cf5c57add25c47f1045c46243c5c4539315c2756425c1f581b5c1704e55bea8e935bdf984a5bdc9b3d
  | 7, 18 => 0x662082b265fdfdb165f1537665f0a6b065e5a9e965dd7ad365dc67c365b9e4e5657bce9e6564da55652dcc6965156ff36511f95e64ee663164d9641d64c6789064c5cdee64c31be464bc892b649f79ed646591ce645d429a6435b11a63f9a45b63e27a3463df354763de931563b09b5e6397fc7263965c2863869767637e2380636c11e06354dce763303bd6632afeaa63233d9962ee476062ebff4d62ddcc1362bc2e5c62b94e0c62adb27b62a89ff762a0b64a627e8a476260b0496226553962125aeb61c76273618f83aa6184e8be618040f4617b5421616dfee361597ca7615159d7610981d06104a3fe60e9aef260e8e04360e58f2e60db17aa609dc393
  | 7, 19 => 0x6a8d10a46a55093d6a4b76f66a3a5f1d6a38ec4f6a238fa96a161b4269f45ddb69f1dcff69e643d869de091c69c1909169a826096993f46769904ec969548d24694d9f876918e240690b0d3968bee2ec68badc8d68ab8eb6689eda76689adc6a6864628b686021f6684bfce0680b4b5c68025c1d67eba76467e36ec267dba16067d9eb7967d44f0c67d1992867cb468867bb7b7267a5dec467a20d5c679e3ab867860e79676ae4a9675c9966675419cb673d759c672c09646722ad006718af68670c829367068df5670425a966ad982d668c7880668b3337667cc29c66759eef6671fa71666254656658320f664ba436664a2e4d663c6776662be98c6628798d
  | 7, 20 => 0x6edf7c9c6e9f61156e94266e6e899a276e83e6036e7696f56e65169f6e587b8a6e3b3ad06e07e4c16df0fec26dda75b46dc9097c6dc10c6b6dbfad186d9996936d8dd8eb6d8847ba6d6e41066d6197ab6d4541c66d1f9e616d1b550a6d129f076d0d50876cddd4026cd1684b6cc833996caa7df36c6b07056c6767be6c62464a6c5e9d666c55d0e46c55ce416c46273f6c453e1d6c3e96666c18ceb66bc7b2ce6bc738476bb538396bb132686bab9a0f6ba8875c6ba0ff156b9ca6a46b6b65bc6b58ddda6b58ac7e6b43aaa66b408f3a6b3c1e276b3804a96b3017626af15b356af0fd6a6aefe1a56ae8dddb6ad97ffd6acc29296ac5e7666abb67e86ab9dd9c
  | 7, 21 => 0x746f8f6a74347754742f6dea742b12507425f87574252e827424f4bd7404923d73e5a4f873d5181073c1a1c173b7125c73b1119373a86ee773a76150739d6ef2739605b4732cb951731e23847308071d7302dfac728f2aeb7289d0a07284db10727e079d726c74c87244f1a1722f623071fe46de71f3f72071d3a02871c7dc167162e77e7162bd45715adeae7152b6dd71448e3c712d46227112f25a71006e8f70eee48370cf873f70cc580370ac39d170827fab707202f1703978877032d0ab6ff442ca6ff18d3c6fef05cc6fb5b6716fa3a98d6fa224ac6f976d6a6f8b10406f74ddbb6f658ee36f43ea976f2968226efc04706ee8d5556ee69dbb6ee55b73
  | 7, 22 => 0x7b28e4477b2108ee7b0c8f827af6e68e7ac3e1087ab727927aac77f87a9eb29b7a91539d7a8cb28a7a32e6c47a2c53b07a1a790879f15f8f79c3821679af28b4798544d4791b07b578ec302a78ebe05e78de9bf378d0df787882e9b57870a0407862d689785978f0783fe09f77fab17377f7c2dd77eaf89977d27db977cbd18277c666a777bda0e77781a0a3773236237720f5ea77077560770282c076ce319076abcfae76a6eed2768fb0a3768d3e1e766cdf6c7669dadc7655fd2f76113b67760fa0f07601dd5b75ebd31b75b5539c759208f275825b8b75715c62755e16317515aaed7513970d74fb6bb774ed2c6b74e27ce574c7f682748985367480d247
  | 7, 23 => 0x8004283a7ffd98447fe08fc47fd996ed7fb845d27f89bf0c7f7cb5047f79fff47f6c93bd7f456aba7f21f4997f18940b7effd6a17ec9c7b37eb5102b7e9610ab7e82f9567e78efae7e7424c07e6bc8717e62c7897e5eb0787e4c98d37e4c27237e45001d7e2fc5837e2b27917e296a9b7e1ef2e07e151cff7dedc6017dd991d87dd824b97da992dd7da26fd37d87996f7d84ed327d82bb8b7d674d9d7d48cfc67d20967e7d0c8cbb7ce0aeae7cdee4b47ccb7b167ca027e27c9f7e7c7c9655797c9266867c8e73657c3f68397c3b9ef67c15fc2b7c04b4077beb68f87bc32fb07baf134d7b8acdea7b8a2c837b5f89e47b5ee8917b50240a7b39cafb7b31925d
  | 7, 24 => 0x852dea288515b8cd85029fdb84cd083084c9277b84bc4e4e84b6cf288475d57484582d55844692f5841b456684135e9584117ec08401ad4183f73f8a83eaedc783cbd3c083c148a4839ea6548394a9d4838bc06d836da8d88366508483324e8f83240ce4832111f38311930b8302b3d682f7f5b382f798d582f711c782e92c2782ce7b9982ca2daa82c9e5be82c1527082b6236a828ac9e38277261f8209a6128206218882055ac281de8ea081d6cb1381c5781281be0906819c32b2819b6b3581975c23815427aa81450cb28141be778130b34b81259f6c811a9ba18119fa0280fcd81780d3660f80b8c97c807df7fe806943d180576af3805102f28032d812
  | 7, 25 => 0x8ac1d3288ab8457e8aae30e98aa5ab918aa2abe88a90d2a58a7a9db88a6d83728a5552178a3e46248a35f35b8a31a9ec8a25c7cf8a1656d289f3be1789f2d53c89d3785e89a709ca895dfe56895adeb0895789e78944bb88891b32c988e62e3a88d9841188d4431e88d3fa2888cf83ed8863a62e885bec3388386b4d8833f551881a72168813295a8802cfa287f2956287861d43877cf99387592602873c288b8737715886f9555e86ed1c2486e4d1fc86d28a6386bb989c86a568d4868a74a6865fd91e865a34eb864f2f8686453eb9861a5c818619b51c860c2be6860993d58602dca985ecb3bd85d1b7bf857f37778577d88585721f6a85625aa98551395b
  | 7, 26 => 0x8fb809908f98755c8f8b65ae8f6eb9328f55f01c8f533e868f3124278f2f8aec8f088a868ed225db8ec56b198ec451bd8eb88dab8eaa626e8e72fc958e46ca478e3ad9088e1df7b78e1d627c8e19f9ab8e0cb6028dd424298dc2cd0b8d9ceb668d9943438d9225708d7869e68d76345a8d6b31b08d4268ec8d1d57f98cf0a16a8cea01ea8cbe91828cbc92dd8cbb13f68cb5433f8cab26a58ca1ca418c9fdcc18c89107e8c839dfd8c3afb688c37c8d08c104a9a8c0b11c68c08a97a8bf4bc308bed4dad8bc0d5c28bb1328c8ba1dbf28b5058e28b4275f38b3b80918b33bd8c8b2f2b7f8b1b39fd8b1151098b04dcb88b02f4388afaebdf8af2be0a8aea8117
  | 7, 27 => 0x94acc95294a61f009493f2d89486a72a947cd4639474261b946f24369437e563941fa722941374cd9400e2b093f5b43693a54b62939c8143938b73e2937447fb93589e499353153f935241a49350940a934f2dc493384e8a93209e15931fe4249304aa3492f9ae4292e53e3792e1097292a383f79274a5289270e19092427637923e240b923924e792352ad991f8b16591e9035891cac90e91c3374791aa43b591950952917b1e36916d61b3916040ff915ed340914aab109142b4359131fa0a91248d7d911fadd9910d596290f6af8390b356ea90ac72a0908fd5549061903f904798309045130b904504a79022d1e7902116718fdebaae8fdac9c18fd91ed3
  | 7, 28 => 0x9a67f3379a66c7f69a6618f39a31aaa69a3188819a1dcd2a9a1c8ce89a07ed3d99e5a3ac99e07765998e521e99823e4f994f3826993e76f1992a16449929f7319927c24e990a109798f04ae198e1de9b98df764f98bce30c98ba7f0998a20661989a6e7d989639da989326c69861c14d9860b736985f40bf9851bf22984aa392984429e79824d7819812c8979811ba8397fc608297e8ce8197d861f897aa597a97820f819773f442974a5a3996fe905796fc4e5696d72ef996d0bba096d0132196a90ab6967edfc8967c8c2e965c958995ef59af95dd264195c62ad995aba284959ee85895626b319553881e9522500394f20c5594e8795694e3ca5f94cc631c
  | 7, 29 => 0x9fb5551a9f49c07e9f451bc29f2debc79f1dec7a9f0ee7459f0c24059ed42a8b9ebaa7f69ea8900c9e99574a9e91afe89e910b679e8e5a969e7b41be9e6e1c509e5b2f2f9e57beac9e4ff7719e04ec509df4f9a79df350f39de1f3ca9dccd3d09d84d7969d7ab9039d3f16bb9d3e8f329d246afc9ce2885c9cd5fbe69ca8e6789ca61f269c98618a9c9244319c6d66999c670a5b9c5e759b9c3be8709c2aecef9c0c15b69c0945a09c0635639c02b3a79bc91b3f9bc071759bacfc349bab3d6d9b747a899b6f9ad19b5baa0a9b55290c9b53791e9b4683ef9b3cd8b89b2dce579b1d4b609b13bebf9ae8c2cb9a9a44729a8bf7aa9a78a26b9a6c49ac9a6bb471
  | 7, 30 => 0xa564f102a5375be3a50bcd0ba4b7b929a4a77657a497b14ca4755945a4626ff5a4484375a419bb41a41314efa3f6c2bba3e1e4caa3dc16d3a3d9c2d9a3d38329a3b71eeaa3a12717a39c9fa5a372fbfea32d150fa320cff4a2f38e3ea2c26954a27eb005a27497a3a257f9c4a24ec56ea241eaf0a23d3a6aa21e9bbda2159530a2066a62a1e53f60a1d2a4f9a1d22faea1c22db6a185c2e3a15def42a14856ffa143ec0aa13530fba12a7d82a10bf6fba10922f3a0d80bdda0ca5129a0ba2447a0afacf0a0a7274ca098813da093d74aa0855b69a07d777da06bbb55a05872d4a04743e6a03a73baa03644d3a028cb9ca023dba0a01eb416a014be799fc67452
  | 7, 31 => 0xa9fb4969a9d8de5ca9d1feb7a9ce7a41a99a62a7a9925c3da9744f92a917ebcda91197bba8fbc35ba8e0c061a8c1fe86a8b16bd0a8a6af9da888922ba8579795a84a90f6a84315e6a8417749a82101fba7f0b8ada7e55717a7df1306a7d6b2eea7d5fd3fa7ca4bdba7ba6418a7b430eda79c234da78974f5a76b4f4da7675141a76199bca72b3a68a710d5b0a708bb6da7070867a6f57586a6cea97fa6c7661ca6c5cbb4a6bbb42ea699bdbfa6768364a66aaf8fa640a41ca6375980a632cacda628d244a60af982a5ef21d7a5e6c096a5e53203a5d62380a5d302cca5bf2465a5baec92a5b762c6a5ab549fa5a9241da58c8c60a57de989a57db4c8a56864e6
  | 7, 32 => 0xb040f069b03e1077aff9baf9aff5a17bafd5efccafcbe12caf9efe90af78aea8af6a54ceaf67f2c5af586082af4ebf52af470c66af41a461af3327ccaf293e55af0aef8caf0a244eaef7fbefaee7910eaec0d7d7aea90596aea402e0ae98bf4cae8c1e47ae4d2233ae44786dae43e66cae107fabadcd7a96adb1d04aada685f3ad8a2a40ad6516d7ad642a73ad4c86a9ad400959ad1e11baad1aed5fad1760b6ad13837cad09eef0ad08763cad02f475ad00c023ac207a85ac203c81ac11b69dabea86aeabe68b3caba0f324ab803d66ab7128a0ab377bdcaaf7e2b6aabd82d3aaadf602aaa2f2ebaa94d60eaa820f7faa816580aa6baa8baa5f8a46a9ffdafc
  | 7, 33 => 0xb599d5d5b5902909b58b1f69b554a760b50b7a76b4fddd0cb4f848e5b4e0e684b4d28f2cb4be85ccb4aea82db4abb72fb47473acb443860bb426fbacb403b48eb3f1b570b3e50b80b3d27f62b3c24a54b3971adbb3842a74b3837fb6b35e8e2ab34d471eb3129c5ab31142b1b30d13e0b2f591f6b2ee761eb2a3c3bdb294343fb292ea5eb28f99edb28e70d0b28b9fb9b27aa2abb274a0a9b238fd55b22e5d43b21cccbcb20e28b8b1f004a8b1b90588b1918fb0b18017d5b17411e1b16daea2b16c1065b158ad0fb146c193b13fcd78b13be69fb11cca9ab118dd33b100ccf0b0fe0b1db0d11360b0c74a2eb0bd8805b09450edb08e7f29b061798eb05a3c8b
  | 7, 34 => 0xb95b73f0b95247afb950f8c6b94761ffb9434dd8b93c22e9b924d9c5b91232bfb90a9123b906c6e1b8fa157bb8e55231b8d69a5eb8c03314b8c028f6b8bba543b8a39b79b8a23c8fb89ebf68b88ab25bb8835ffeb8750d6ab864fe22b8572b6cb833b1a0b82e8fc8b82841cfb7fafb32b7d97460b7d57de9b7c3fbc4b7c19378b7b439f3b79ae05fb78c2781b75eb159b749d50ab74634abb73f38ddb737b8cab73161e9b72f4b60b6ff2650b6f675c9b6e30745b6c7113fb6c4937ab6bcea04b6b24b4fb6a66bffb68b64efb678acd2b657f013b6270e3bb61f6ec1b619a837b6187b80b6022b0eb5e0ad80b5dc167cb5b461f1b5a9bb0bb5a1bf82b59cf503
  | 7, 35 => 0xbe390894be159bfbbe14a030be052e74bde6d522bde508e2bddd1fe6bdcab617bda5ba88bd8cffe8bd619392bd5d4066bd5c6ceabd569d44bd3004cebd1d9d66bd197d31bd189bfabd0f3acdbcf03cf9bce0ee17bcd904bbbcb6a84fbca14594bc896e54bc7607b4bc5eaaffbc39f51bbbf4c111bbf2c6b6bbf1e499bbecc5edbbc07883bbc01f92bbbca07bbbbb2494bbaadf54bba3fbb2bb793359bb6bf353bb5f66ffbb475f2cbb451c6bbb1e0599bb067030bae435a9bade97aebadc8e4dbabaebcfbaab3868baa0b4a6ba975a43ba9440aaba6ddb7aba5f4a6cba506113ba47a138ba477134ba09adddba042ecbb9cec865b9b21282b9839c69b978f1bf
  | 7, 36 => 0xc3e22da4c3bb639cc38d3d11c385b43ec37b9f36c37604d3c36d5f1bc35cbd48c35a0575c33155b1c2ed6255c2c4be0cc2be33fcc29cc918c288da54c26e9b1ec25bab92c2551927c2542d04c232b877c22fd643c2189e05c21450dec1fec366c1f081bbc1e25726c1ce592cc17e3825c1732924c1522b48c14db770c10c93d2c0e5cef3c0b8cca3c0a94172c0a23384c0a07d9dc091d8acc07565e6c067e00cc04f129ac0324461c015f1d7c0147495bfe71078bfccba17bfc15324bfad74c4bf870a7ebf6dea7dbf5f94a6bf52f044bf5270e8bf4ef06fbf4b8b06bf3d3bf9bf35a650bf09e5eabecb0aa5bec8c63dbe937088be766b2cbe54e56bbe4929db
  | 7, 37 => 0xc7eb7b10c7e4a5b2c7db80e1c7c57366c7b9162ac7b5b44ec78dca68c748c8efc742499ac71e2c4bc7190b10c7049024c6cf4479c6ac59e0c69e7be3c67f7508c6616f8ec658701bc64fffdac6496e6ac625d8dcc61dd36ac61b1e54c5f2e1ccc5ead896c5dbc5b7c5c197f6c59edc33c595eb9fc5884a76c576e732c56b8624c53eb494c53b428bc5360fb0c52caadfc52a3a92c529e28dc524134fc51c6308c5072f70c4f17c22c4ed16abc4dd1aacc4cf2a05c4cca2acc4c80a68c4b98e87c4ad5e92c4abdb4bc4aa3351c4a22e8cc49e2c96c49d09bbc48b4146c476406ac46caf09c45c0709c44c184fc42d8921c4246595c41dae32c406c3f6c3fa5eff
  | 7, 38 => 0xcd66305ecd65b544cd5d95b1cd53e5becd52d7cdcd4aee20cd43454dcd359d45cd139893ccf8af74ccf4d67ccce6e03eccd0c62cccc52a17ccbf29a0ccbc92c1cc9f60b3cc5e9a47cc5d6fbdcc2a050dcbf50b6acbe57219cbde152dcbbfc15dcb9fc35fcb8c3f13cb69ce5ecb549467cb5012d4cb349801cb1e07d8cb0e393dcb025607cafb0f52cad7869dcabe2c2bcaa3c40eca91108aca826d5aca54dc08ca5242a8ca4db1a5c9fba24bc9f9bd60c9f8ee7ac9e8e892c98e47ffc973ba56c94cbee9c92b194cc90b667ac8e2cba9c8c1c799c8bf4a13c8bf29d2c8bad4eec89c5692c8833829c87d6749c85735bcc85246a6c8144c74c7f9e031c7f3b4e4
  | 7, 39 => 0xd388e184d383e056d37fe0b5d37d0310d36c2b26d325a334d2e347b4d2cb527ed2b65212d2a899a4d2a6e32cd28da698d28c47b6d2818fffd257e8b9d24558f5d228ce82d227a095d2267988d22379dcd206ce76d1e2be24d1bac628d1adc1ced16d444bd138e84dd10ff778d0f46623d0f045e1d0b2fbe9d0b17bf4d09758bed07fa50ed07bdb16d06fa9abd017d114d008a737d00843b7d005ac46d000bef7cfe7880ecfc87d91cfc206a4cf7f9174cf2e0516cf2c69f5cf208656cf196a7ecf0fe529cef74cf6ceef46beceea398ccee27a34ced1b316ce9d354ace924676ce6b659dce5b4dccce561642ce4ad0efcdfbffc3cdc9ae37cdbd0093cd9e0f03
  | 7, 40 => 0xd89baa02d896af63d873d567d869e4eed81cf93fd808765ed7f5eb5cd7f3bdead7f0ecd4d7e5e446d7e334e3d7c24706d7c02e62d7b3164ad7ad4458d79f9109d785b8a2d77e4e07d770e5e0d75e8d0fd7593a2fd74e7c0cd74112a8d73822c9d719f753d710acf1d70c7e20d70b1f32d6ca5b64d68c64d4d6827ea1d6422a3bd636e9add61e2c4fd5fbd361d5f1153ed5e14379d5cf0959d5b44c55d5b41e40d5a17583d5897524d58739a4d579ee5dd5484081d53d1000d52c7513d5220327d51f2d11d4f23805d4f0f799d4ef98fad4eb7512d4e9720fd4ac7129d44455f0d43a869fd41e742ed3ff0dd7d3f580b8d3ef151ad3c303add3bd3c1ad394c8ca
  | 7, 41 => 0xdd1f7eb9dd1f5e1fdd023d9cdcf61870dcdf2a53dcc9e4eedcc8f24bdcc2d6ebdcb07f2adc8e32f7dc7ccd3adc745641dc4cc89edc468c75dc43b0bbdc15be7adc145254dc0d1f54dc0b8b92dbea5838dbd66279dbc217ebdbbc2d29dbba46a7dbb7db00dba5c180dba5bc52dba270bddb9e4415db98c578db7c6105db73afb5db5796e8db1c1244db0c48e5dae15608dad6de3adab5fe11da7ca94ada5c102cda5b5082d9f339e1d9e0ee8ed9d5bdd0d9d3059ed9c9b650d9c9159dd982d1cfd982c8fbd96c09f3d95feaead95b6233d9416795d92947ced8f816a5d8f58235d8f349e5d8efac19d8ed43cdd8d69c0bd8cd705ed8c87aced8c624d8d8a55fda
  | 7, 42 => 0xe400b320e3d7e32de3c5ccfce3a96caee3a5922be38f2d78e35fd703e33d926de3247725e31ed1ebe31c2994e30df211e2c5f762e2b96760e2a3a791e26d9beee244b55ee243723be23a18e3e21be6e1e1df1b87e19b174de1410c7ae133f893e0f8509ae0e0bbd7e0b0c46fe04d6edde0413963e03bd2b0e01e40dddffb111edfe94487dfcf7e54dfc3b2f6dfb43381dfa56efcdf9ae9ccdf99d6a4df898c22df739c23df38302cdf312fc3df185981df130c3cdf0bc77bdef80f00def54073deecb9e5deeb28edded551a2de9849e3de91cd35de8ede08de7e9979de2f4563de12074addfe994cddfc13c3ddea6151ddd648adddbaf2b3dd8fb99fdd29ad5e
  | 7, 43 => 0xe975ef70e967877be964c3aee960ef63e9566778e943eda8e9060583e8f4ce52e8e9640be8cf8ba4e87b7b15e84b73e1e8336057e82cf361e7fd753fe7e340dbe7a5e8dde78ddb80e78bfd3de7731eefe74840b9e7303527e71705cde6ffbb90e6f65c50e6d3c175e6d34826e6c8900fe6c14971e6b6f618e6aaed47e6a67a04e69b64dce698fc90e69551c9e6792921e604fcffe5f93c5de5ae65d4e5a254c2e59d96b3e57d3b02e577c119e5728106e54ed277e54da7b3e54da510e5465ba0e542f83be53b95c2e52648e8e51c9ea3e4e99fabe4b843a0e4ae95b3e4a9c7bfe4a7316be457f2cbe44a5e60e448b175e4386609e42f31a7e4247b2ee423395b
  | 7, 44 => 0xee36c9a5ee343295ee2f9d1dee2af4d3ee2adb98ee28fd55ee28865dee091bd4edf34286edf00c4cedecc577edd9858fed7dc820ed65bc25ed38336bed36093eed105b43ecf958ccece2987aecaefd5dec99ef6dec83f7cfec745ccbec72facaec6e369fec61014eec3f54daec309f4aec1d9924ec15bfe8ec1226f1ebf68f62ebeaa7cbebeaa528ebdafe26ebc05f85ebaed3bfeba52384eb781bb7eb5c844eeafba58beadd2ffdead56621eac4ee49eabefb5eeab44034ea8d3e5aea762c75ea5d0618ea5c37edea41b05aea2df212ea2c176dea159cccea0bb341ea074306e9e47330e9d791d3e9c9db2be9c1773de9aaf229e9a32746e985e137e9840b59
  | 7, 45 => 0xf547e4f9f542c7dcf5373f08f51e5439f51beee3f4ee02ecf4e61d0ef4bb4d41f4b2c32cf490429ef476af49f46969daf46956cdf4619775f45333b1f44d6af7f42435d0f4211c37f41bbb30f4051686f3b343d2f396896af3892a6cf3733036f367d1f7f303c3f4f2962ebaf265fd7ff260fc98f24e026ef22dc195f21bf636f2010226f1e406f9f1ce1097f195bf85f159b8eaf1411580f0e4bccef0d81ed1f0be3d76f0857a5ff0799319f05e0487f04110b8f0210b71efc142ddefae6c75efae69a2efa783c3efa703a7efa3059bef95be8def335fc1ef2e9b0fef144759eee3a9eaeeca28f2eec3a4a3eeb4623aeea663e9eea09446ee985603ee459ecd
  | 7, 46 => 0xf98630cef978651ff9611aa0f9552142f947aac1f93a5051f92dd199f91f3fb8f913e60bf9091736f9072933f8ea7c35f8e676a3f8dbc959f8d86693f8b7daf9f8b07366f86c0bf7f8677c43f85e0625f8561392f84a8b11f8456696f8356f53f82ca004f82530ccf80b64f7f8019784f800cd8ff7de38b0f7ddd509f7a149c7f7a095e2f7940a2df7712f20f7568747f74c0217f7428814f721c153f6f0fbb0f6d62584f6d558cff6c05a35f6a9cb55f67ab570f63f1f25f63b5758f6309935f62f3c0af626349af61cbe91f61649e1f60e6587f5e55e02f5e05daef5c1194ff5b82fb1f5ad2c0ef587c478f58760f8f580aa02f57ec026f573db8df5651698
  | 7, 47 => 0xff9ff7b5ff58e3f3ff57afedff570128ff516a1bff3d1588ff123350ff118bebff0eb918ff0402b5febb539efe6faf54fe69f639fe236c5afe17ffddfdfa76aafdf307a1fdf0164bfdd8b0defdb4251dfdaefc54fd8bbf97fd6c394efd6ada13fd64ca16fd2c6199fd285ee8fcfb7006fcfad091fcecae0dfcbd4b15fcac7d7dfc510e04fc4c8d18fc457a60fc434d62fbfc5ed1fbf5559cfbd43f20fbc7748afbc1bc8dfbbcb1d0fba57992fb88fb78fb81b1b6fb77b89bfb731057fb6b568bfb2e4632fafe1eddfad797fbfad3ffe0fabc2d41fab36ce9fa9e4a52fa554296fa48e47efa45a830fa262a84fa11d0d1fa094766f9f779d9f9c37331f992dd4a
  | 7, 48 => 0xfffe1ab8fffc633cfff30633ffe4f2f3ffc7aef9ffae985c
  | 8, 0 => 0x132f5a021321916912fd05a512c7ac7e128177ed126f593f1234acde11f546a611c9fc59116093e1111d5c611106cdc710dfc44d10bcd6ce108a8de80f970d4b0f88aeee0f1c517e0f1633bb0ed133ec0ecd7e060e532e160de1f81f0d2c2e290cda57470cd4669f0cd29d6b0c9500f20c041eab0bedd9ed0b8daa5b0b8bbf6b0b203b970af2840f0aeb16150a5133e10a4a180909d69a7109703723092808eb08719fb8085dcf4707f0d02407e6419707a389060790ca2a07852a5a076fb91e0769545207540f080700687905c078cc0544cdf604be9b5d0499b2c10426a54103e572760346c6ec03343bea03320e780327c54501c0cf2f00f26ece002f4827
  | 8, 1 => 0x24ba3ed6249d63ef24923197248349f2244d7067241a19e7240e55d523d4986c2373bfe122f2b390226d9e5f220a9a9b2205790021d460ea214b2741212bd53220bd10b4204508b51feab86f1f96edc61f8bbb851f505e561f28e87e1eb180c41e21c84f1da3c2791d42c60e1d0c61251c91f0b51c8d2d2f1c7f660e1b9b06e31b5f5bff1b54b30e1ae554351ae156291a01f53119edd2a919e4b47719b15e681983ef5b196926bf194d07b418ed5c0818097fbf1803566017c2485d17c028151773f915175be9b21742223f174164871734dff0172371541703b38d169f5cd9155b070714f312d414c25be7144456111439cce4140ddc3213b478a2133606d9
  | 8, 2 => 0x3cc117773c79d3023c5cd0913c394efb3bcc4b8e3aa5adab3a49496139c3735238ebe293384956683818317e380b1a5e37fc88ca3797b31a377463e7375c328c36aa157736209e1535db239335a833393578c84e356a86a3352b3a5933c0c90033ac494933740dd13361156032db8bcc32c96d1e327c9e7a3265f79931c32ec331b30d7c315f0dca3116eaad30a941483092a0e2307f0a6530452eee300d39e92ff1212a2ff00c9c2f1583e82ee5f83b2ea7d59d2dbb214e2d7c3bfb2d6782ad2c33b3742aa950482a9cb8fe2a339e29292e66d9292c0d9728f2496d27d93e0027928aca2733a62a26c74c0626b6092925e008592547379b24c639ab24c4815c
  | 8, 3 => 0x51903a3d5164663951529dc450c1bb7d50ba5f8b506e3a1a4fc5f4ae4f85907a4f4e6d214f1c75a54f01e97c4d2f3c8a4d2e4be94cae6cf64c50a0f34c4e66fc4c26f1244bba97004b43cfa04a258bc54a1cb69d4a0c99e048a30f48482cc71147e5621747aec13b4749554c4716cec6470ecdb246ce9687465f78f845d1eda1455fb1d0452bb7f6440fed9243cb072843a4cbbe4353d3214307780a42a809fe42694ba641cd32dd417604ab414c6349411da5b7410be4d8408d44063ff1a89f3fd89f2f3fd242ec3f643da43f521ef63eca17bc3eb72f933e518b853e0800243da3a9703da141243d9f9c853d9cd9ed3d41059b3d0bb5b13d084ce73ce83b32
  | 8, 4 => 0x6716b47367108e52664b1a33664a2e4d6608c413655e0be164ede01564bb1a686438425e63ff7f4763e020e463d8096f630363cc62a89ff762a0b64a62125aeb620d6f8d61b0ce8d611f665760965ffb608a602b604bbc7e6013f4555fecffb25faaa4325f938c875f6ce3e65e6214035e471a635dfdbd4f5c6ed33a5c6c86d75b8a9b545a910ab55a5fb9955a4482815a24f22f58bcfd2358871ddb58652e3d57c4634856cff38d56a65876567ab1f4564cc3ef562852a05619d07f55e7a0d655b00d5b5516b86d5514da2a54bb116253fc1e2653ebb6ee53d94335538ed0be533d435d532b31af5310cae852eda10b52b23514526f455b52652dd551bbbb75
  | 8, 5 => 0x7cc8e7197c1b05047bdc910e7b84bff87b4367897ac3e1087a98c0657a7938dc7a5ac63379ff8fe978e4f5a27723946b76e1ad9c7673e45e7663a7c6764d3db576374ac775a33707759045d874e1c74f742c1b037414985b72f58c2c7278be2071e3fb21719204c570821968706ffaba700149d46f36b6b86f321f156f1f7e7a6ebd78496dbfad186d97aec66d6ed5cb6cd46e566cb455396c96dad26c8deaf36c8cdfa26c50279c6bf88c416bf5ec266bf2d3266bd02c766bbf6b7e6b3d020a6af4746f6aeac5db6a9da52b6a866f276a20792e6a0e5a8069904ec96977dba8690b0d3968f8c50e685bd80f67e36ec267a3692b679e3ab8679b211f67360e8c
  | 8, 6 => 0x94ea21509492ddb294213f9092bd460992a93537923c767591ebe8bb915ed340913e368f911bcb6190dec3a290016c728faa1b9f8f9730f68f0252678ed4acb68ea1b5b78e349d828e3118c78dbf9f568d4f66ca8cb80d3c8cac4f718ca877188ca1ca418b3625d88b1d15ca8add29228ac1d32889e60ac889b75f9f895198f18911bc2488f2ca4188c8f8608888a3fa87abe572878389bf8765a6d086bb27768646d6de861b4d8585db428985cf5b4384fccbd184d2c17584d0ab2d841693fa84013fe7836cb1a683490ab082fc963682f7f5b3824f20f6824ebd7681d287038128f3f3801c3ae37fbb0c1d7f2d59fd7f1e4fa97dcefbd27db0481d7d57e2b5
  | 8, 7 => 0xa70cc526a61c3eeda5dd0329a5cfa42ba57263d1a54e664ba549f6c7a4c9dd97a4a77657a42a80b8a3dc3944a38fee89a304b735a2878a77a2729855a203df1fa1f4e361a185d949a12a23a9a04f7c21a039bc459f574e1a9f36c9de9ee8568d9e34edaf9df24a1a9deb9d439dc6e8679d3b975e9c08a19f9bea8a5f9bca85189ba44aeb9b4c7f429b2fddca9b237b579a7af97c99f9d8c399d4553f99d276fc9946354f991cda3d98fd6fd798e639c898e1de9b98c8770b989ed46797e8ce8197de4ccf97a2ad889794217297941ecf9790a9e09763186297181da9966e67f0964fc4fc960bbbd995f9626495cb9afe95a7016595546bd09542aab194ffe11f
  | 8, 8 => 0xbab4727aba6f74b5ba53eca2ba322c81b9c192a0b940c30cb8db3bf4b8285278b806c79fb7f96484b7c3fbc4b7794bf6b6e02c80b6b375dab64fa197b5f481dbb5e0fc76b535655eb51da5ecb41a71fab40dd47bb3c7f7b0b35ff266b275c1e6b25ec8e9b22b6cb2b19e29acb1838f47b158ad0fb15805aab14a7c74b141b29ab110084db0bd8805b0b62913b0b06ff8b040f069affa9edcaff87daeafabcd08af1d0a4eaf0a244eae6ff2a8ae08364cadf473f8adb8d1c0ada97aa9ad1f9a1cacf9e6a8ac584a90aba7945fab8e1314ab1ee052aabb0592aa7319c3aa6baa8ba99d0106a96bd003a9536d8da92e1f67a8fdcabba8f48ae1a7de7870a7420870
  | 8, 9 => 0xd1e2be24d175aa0ed0ab1f49cff609b7cf64937bcf54f589cee4c42bcedaf033ce904c00ce63f497ce16f6e3ce00b9e2cd9702facd79adfbcd10f587cca5cfb7cbd6d1cbcb78c448cb694c08cacb121ccab0ad57ca5896e9ca1e5d15c9ad816cc98e47ffc92fe007c90dcec6c8f91191c7fd48dcc7abb727c77d5d96c753aa54c6dc9e7ac66c1ee5c6579413c634e73dc613a061c5ca4838c5742e9cc52d073fc5164b1ec4cca2acc3e57ed0c3827a75c2d474bfc242cba7c2157f87c11b76cfc0edcc81c060a091c026c9e4c02126d4c016ba9bbfd6d0e9bfa320febf942fc8bf51c55bbe769f18be2c3e52bd95ab3dbd541193bd4e9e51bb67486ebb5f66ff
  | 8, 10 => 0xe9b88a37e9877a69e8a9e5dbe892c0b4e88d9bf5e84d8b5be7311744e7303527e72b167be7125d9fe62388c3e5f93c5de5685c65e50d18f3e4ee680be47a7377e414eaece2f28a81e2848539e2760958e2182b15e1f09bdde1df1b87e0b0bd65e07b3ab3e010dfbadffd34dddf5c7d15df1b03fddf0b1436de9c7c68de33e284de2570bcddce86eeddb2f137ddae2572dc851221dc5b1b28dbff73e2db7c6105dab6ff36da1ba67fda067d68da025fd3d99ad6ebd992242bd982c8fbd916e5cfd7c1c93cd7593a2fd676da41d6363344d58f793dd544585fd5053b33d4c65289d48d31c6d45050ead4034cd6d3ba0645d35f5289d358ca24d2c7c583d277431e
  | 8, 11 => 0xfe09dc14fdf4a2a0fd210eb2fc4e4806fbcfa734fbadfa39fb3c38d9fa5ed6e4fa359d84f8ec2452f8dc5f91f8350b36f8037aa5f7fa7a3ef7af6be0f78cfa2ef71c65bbf6b22f67f63e7977f63b5758f5380deef4da989ff4c886ecf4643038f452118af44d6af7f42e45c1f3daa720f303c3f4f2f404dcf29f8f19f29bf981f2894adcf26d989ff1dccc71f198da04f179c596f0a9d6b2f05ab396efdc7d24efb5a3deeecba126eeca28f2ee9b0dd6ee18b783ed03ec8bece124ddec9f0221ec85e6b5ec663512ec58a0dbec4ae460ebeba476ebc5bbfbeb7d2b56eb781bb7eb6b0ca8eb500845eb406b8feaac3b0bea8d40fdea483678ea36d74ae9e3dfc4
  | 8, 12 => 0xff652815ff33d146ff257e59febb539efe96364f
  | 9, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c68acfd0c43bc065c02871debc1d1430b40748eeb03b1c5fa4234630a0e187959437159c8ff96af669904ec96356820c5d017f514e31041e46d9577144efaef63ef2c9303d084ce7358f846f242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x12000008510480c006082a0318080158325013044ca880b192800000000000001bb26202c62a00000c9531013000000000000007d91001610501000ac1928098000148511013000000000000004005254c404c000000182201008000000000005000002a90040600000c110080800ca20264982764c0058c1400001b2a42026020052544404c02024c988202007644005841400ec9880b18a808000004121480c00c422a60980f64c0058c14048090a648808000061115304c040080828649800014c52101300
  | 1 => 0x30a6480c6000051016324c10000d22a201820000045480201000140b2026080032416214c00000000042881800c130006304000008081440200000000000280000000030810018131040300000140b2026000026544324c0000000004208080095404c43000000060902402000000000000400000aa05100800000010d103000000000420600214c9018c00004a99262180000000000000700000420804020000000000010008c82c649820000021484201000008a9824020061141324c0000000004008180059058c9300
  | 2 => 0x82040000000100408000000003080800d54048530000034a219260000650c9008c000080a88649800000005006204002320a01c60800650c1018c00006480403180000853244030400000001822040021416324c10000000007081800000180220400000070044000032501214c00000302c64982001944048530400308609806080000014028804000010203100801010280e304000000001420e0046414038c0000a2a88649820000040402201000000000c2060032544304c10000002c8090000002058c9300
  | 3 => 0x2a0a00c60800610c9008c10004c82c649800000020480201003286480c608000000010440c008c828031820008551101300000008a81440200404c9008c00006482c80980001011500230000000608184080000000100404000000000005800020180e3040000064980400000014840480400c2192071820000035440201000006480840800604c9018c000000192011020000000101102001326a0046000000094018804002c82c809800009905901300000000a80c4080010440038c100000000050818000605901300
  | 4 => 0x3086a902608000010120480400609800518200000058c12010022a64880608000180a038c100000004051008000000084102002020b1926000010440038c00000000403100001843040a304000348a9806080000084008804002002c80980001012140e300001326200c6000046440018c10008080c07180000003040c2000000c0b1926000000144404804000000000006000d905901300000006080c4020006895310c000080a8264980000d531040304000040501c6080040544304c10004280c071800000040402204
  | 5 => 0x344a9886080046540324c00004a9922018200189314c4300000004201440200214c9018c1000ca9922018000185204063000000c0b2026080016416304c1000002884090080002058c9304000000b19240000000d5200804000702c80982000000100a20400000050044080003816404c00000002c421008010121440300000000100c40200000c1210804000d288609820001a510c9304001920100c6080000084018804004a80407182000004040c20000000648044000000115100804006202c629820000045440204
  | 6 => 0xa4a024020030016304c10004c988201820010132402304002322001460800404c9018c0000808140718000000000000000012a6298860800610c9008c00000020203100801455110130400000609004020040402018c10006298801180000000180a20100202a219260800354d4018c0000649aa42980000060280e3000010aa219260000001443248100000182011008010150085300000008a8084080025501104c00000002c809020018435481300001920b202608000000030442400a2a88649800000010440201
  | 7 => 0x348a88060000650c9214c0000c21826018000101058c930400132620046080026544324c100080a8860980000d92140e30000192a218260000610c9038c000000202421008019532406300002880b19260000604c9008c00000002c809008004005841304000000100c40800610c1038c1000000000108100085324403000010aa21826000016416324c10000a98203180800c53100a30400202648806000000000028408000000009081800020180a30400082648806000032485008c0000c218201182000000080a200
  | 8 => 0x308608146000026454008c00008c98003182001191000e3040008264880608000014c404800004ca886098000095314c430000000608144020032541214c00000018242900801190588530400232a010a6000000148404808000a8280318000141500c9304000008a80c40200454c9300c00008080405182000950180e304000004280c4020040540324c0000001828090080085510c93040000003004402005354c404c000062a88649820011532440300000000201c408000000e008810004282c649800019432406300
  | 9 => 0x82200146080065085008c00006480c07180000c9214023040010a0b2026000065501214c0000000a801102000991040e30000182a01926000051544404c0000ca9882018200059058c1300000008080840800264c4008c000062988011820010121402300002020100c600005354c404c10004a80407180000c4058c53000022a649806080040545324c0000a0a806498000000214402000012a648806000000101204810000000000006800000508520400000010144080021402018c0000000040710000119500c9304
  | 10 => 0xb10a400000005400880400001020110080000525012000018a809886080060495310c00000000000004001943040630400308a6a026080026441100c000080804051800000040402200000000101c4080010016104c0000c218207180000c5510c9300001920b10a60800604c4100c10000100c051800000001802200000000a80c40200464c0028c1000caa026498000095324c4304001928081c600000001432481000000000908100184504c9304000008090a4020052544304c000080804071820009931006304
  | 11 => 0x302428046000006944304c00006098005180000c5214c4300002022001460000324d4214c00000008203100800d535006304002820b1926000045485300c000000000050808011930006300002020101c60000354c4100c00004280407180000020180e3000022a428806000046440018c00000029880902000000100220400000050044000000101304810000aa0203180000002040a20100282a21926000030485300c000060980031800010110006300001b2428046000032501018c000064a024298200099058c9304
  | 12 => 0x428044020025501310c1000c429a80982000003000a20400000409084020000101028810000020260900801011000e300002b264a026000040406028c10006298805180000000584020400308608046000030016304c0000c4982601800000000006107001aa809026000000014324800008c980051800009931040300001822a0046020000040008810006c90203180000020280e3000000064a024080046440028c0000002020610200000524c1201000008080c4080031501310c000064a0203182000954040e304
  | 13 => 0x18220e0025485310c00002088005180000d92040e30000202030146000032402038c00000002807102000002540620100318a2a02600000010103881000ca9882018000145058c930000202620806000040406038c1000002908090000085504c930000000a22024000000085028804000000a20102000954040e300002020a80c600006114d404c00002090a20180001853240230000000a41824020046414018c0000000286290200000250022010010a8080c6000025406038c0000ca99220980001191000e300
  | 14 => 0x2a01c4000000000038410000020207100000003240620000000609804080000085018800000002c6090200000000c1101000008099240800000c9404800000022a60102000002540e204000000020220200000c130080000002886090000000514812000000080982400000000a03880000000822010000000254c4200000002080c40800000c5310810000012a031000000000041101000004a98840800000c9304800000022a20100000003240620400000208804080000101314800000012a0710000000514c9204
  | 15 => 0x6090a4000000095104810000018203100000000280e204000006498840800000c002880000000006008200000514c9200000008090a40000000c53108000000192429020000021402204000004281c40000000c100881000001a80110000000454c020000000a2a0240800000002004040000000428808000021440204000008088040000000c40188100000000010800000000002101000002a01c40800001443248000000192209020000040406200000000301440000000d4018800000018a01102000004040a200
  | 16 => 0x64980408000001620480000001922010000000504c9200000000a80c40000000001044100000102011020000031002200000000301c4080000000204404000019262900000003040a20000000a099240800000d510480000000800710200000300062040000062814400000004001880000001020710200000000c0100000000a00c4000000041008800000028860902000000180a20400000a210240800000850088000000292809020000005881204000004a98040800000060388000000182071020000032485200
  | 17 => 0x808824080000081018800000012a03102000001000a200000000b18a4080000000404410000018a0310200000500c9204000000b19240800000951048000000280649000000005841200000002080440200000d50188000000000010820000030402200000006000c400000014131081000001aa201020000053501200000006201440800000810188100000192071000000015002200000000018220000000d40188100000000028808000031406200000002081440800000d5214800000010a03102000003240e204
  | 18 => 0x6200c4000000145404800000018a05102000003100220400000a6a0240800000d510481000001aa031020000000004101000006488040800000410088100000202649000000031402200000008090a408000001630480000002926090000000324c4200000004a880408000004103881000000800310200000354812000000060882402000010120480000001a8011020000032441200000006081c4000000149314800000008003100800003140e200000000008020800000c9314810000018820102000000500e200
  | 19 => 0x14208000008510480000000820310000000324c1204000000a00c40200000c1018810000000040880000001000a20100000208144020000054028804000018820100000002040e20000000001022080000016314800000018a07102000003100a20000000a090a4000000101310810000028a6090080000154c0204000008098a40800001011048040000080051020000050484201000004281c4080000101310800000010a60100000001000e200000006a9024080000144404810000028a8090080000254c0200
  | 20 => 0x1922000000000324410000000003080000002000620100000000182000000144304804000002c20900800000000c104000000008220000000951008000000082071000000035085200000006290a40000000810088000000280429000000000004100000000000c208000014131080000000aa6010000000354402000000020814400000000030441000001aa429020000005841204000006081440800001442048000000000200800000000004104000002a90040200000853108000000202209000000005885204
  | 21 => 0x85100000000018a2000000000214410000000062882000000000e1000000000014200000000031040000000008088000000000c4104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x48020441001c020180f02c0b03803024050180d030050140b028090200501c060140400c0200400
  | 5, 1 => 0x74160141c06c1703c05008020001a010050000f02c0502c1900c02060170040e058150501302c0f
  | 5, 2 => 0x1e
  | 6, 0 => 0xd8350d0330c823044310c02f0682e0b42c0ac2a068290a02709825068240681a08c220841a0801f
  | 6, 1 => 0x944c12c1a0b84a0f0491204710c431184510c4410c42104400fc3e0f4210f03b0683a0e4380dc1a
  | 6, 2 => 0x18c3518824184311805f1785d1701316c5a1645815c561545414c11104521442c1401a1404f1384d
  | 6, 3 => 0x1e4781dc761d47407c731c8711c0660686f1b8431b40d16c531a46c1ac681a8691a0671982f19464
  | 6, 4 => 0x23c8e2348c1984822c8a1d48922087218212141a2104320c82204801fc7e1f47c1ec2e1e81d04443
  | 6, 5 => 0xe49c0689b2681a090991a09808c1a07c9718492094431846c16096254940842024c0d2482124490
  | 6, 6 => 0x2b8251dc772b4ac2acaa2a4a8104a7068a60680f294a428c570c8a208ca10c0352802427c9e2741a
  | 6, 7 => 0x2f8b5084680f41f2f4332ec612f0bb0e4ba2e4b82dc712d8b52d0872cc2b2c8b12bcb007caf10482
  | 6, 8 => 0x68c70dcc63142e200a6228932485003cb33101a0acc307c92308832783930428068c007c2e2fc0e
  | 6, 9 => 0x70d421821184cb2d4511a42134c651b864348d1340ab33cce134cd330cb0d861068403288c324c8
  | 6, 10 => 0xe4512dce4228e3304e2384e00e4d8254df07cde110dd10cdc068db090da364d8184d7144d63542b
  | 6, 11 => 0x3c81a3c49a038d1084c33c0393bc61200ee3b4a33b01a3ace6398ea068e93a01f1e82b068e7398e5
  | 6, 12 => 0x408ad404aa400ab3fc93264fe0d4d53f40f0ecfc3ec693e8f910cd6068d23e0f73d8f53d0cf1dcf3
  | 6, 13 => 0x3245e42d0a4241f05c1a3947c288392cc1e2bc311c4ae3bc1a090e20150841cdc419054110240c36
  | 6, 14 => 0x448dd068d82d03a4443c4402b0e10f4388705cb30682c07c69198574342e3f8cf0690c140240acd0
  | 6, 15 => 0x14c3f1f0541f817464610e453380fc21c2206918040d03411706916271151e869200c04511308445
  | 6, 16 => 0x4905d0a92306811488c14846d480ad45d17288c247c1a0441a478614742b0681a4711b07c230ed1a
  | 6, 17 => 0x708416c2e1640f1552e434664b41a1987b14d2c4ac1a0ac9a4a85a1e4594a42e2492849d2649470
  | 6, 18 => 0x48c264e0b13d41f1f80d4dc7b2c8614d9354d0990183c1b8683c4c54cc804c931138434c01a4bc0e
  | 6, 19 => 0xe4392d4b510cd81d49f468172742d36102110531ed3c3b8af360212d01a3402b4ec603413a1d939
  | 6, 20 => 0x50c2b2b1420812f068360e541500234fca90ac060c53e1542c1c4ed4b53d14c2135421358e545c8b
  | 6, 21 => 0x52c1f22424529491b8760794807d0b51cbd424e6518ba07c97130d53fce207d4520144460370d4ea
  | 6, 22 => 0x1a15206828308a30ac1a545155401a0681a10c101c4370dcc02c41020d4f044325394d2d54c4842b
  | 6, 23 => 0xe43952c1a0695e4c8235055d1455c32c230e55b2281a04c2256959560be2ed57559550695406953
  | 6, 24 => 0x5808a388390ad4d26428384cb57c1f36043068de1b833424d84a48a1846c05c1a0b8cf068662a006
  | 6, 25 => 0x55421574ac590370e4e3408b20d42b05c170d5630687a3582d3b4ea5881f3a070584b5169532006d
  | 6, 26 => 0x14c0f184e71896a56ca7295692d5323e87e55cc13a81f3083c0acf154c615a04305567598b428965
  | 6, 27 => 0x10d6f3dcf65b80e10c8a1048e2443904cfa2d56d1441a0ad3c4096c4043914ccf3c96b361053b021
  | 6, 28 => 0x684045d04069102a89b3e9000f01a0d42e0684d50d0c3605505c135c41a5852d5c0aa2006606900
  | 6, 29 => 0x682e2997846c9a200430a0921f887428892701a069770e5765d574451325cc2106821374115c82e
  | 6, 30 => 0x68c20a4e41f8360d4e65c0802fd7a14d0843c870882c068612acae4c42043979578b120c2b0ac79
  | 6, 31 => 0x6013c0c57f5057e0b4775790f324062a83a10c0f2986c2a960530390e4393117d1997c08c170e57b
  | 6, 32 => 0x49c39084113c42a5347b348b555135184b52ec6e43d830685d3558228d5e21c1f0c861605731f823
  | 6, 33 => 0x138f50b01c03c24140424241316cdc2d0550f98861c4f5b58661413564db0685907cfb271840ac66
  | 6, 34 => 0x14c7606869104d8360912d54029d3f0dca53d4521f4d362ce53786e629891854c08c0d2704b1e825
  | 6, 35 => 0x619210c4306948644d56401a1f0a263c1f6041a5501a1a1806394428c21084ea340390e42e6358c
  | 6, 36 => 0x65c1a5316b5182020d961b8926542808c1a6506121ce61fd8853d1743d4e0819308cf11d47306851
  | 6, 37 => 0x3550d55013670321f03966d9a28c1a6641a17444560f56600f1c0770c82b3d41a094430e4b3090c0
  | 6, 38 => 0x294e405d60360cb5c0a13983967d9302d500e4710942e6799d2b4ad098282aca80682d098940e417
  | 6, 39 => 0x2643e4743566cb6308061e996689a1044a1305a05ac390951c260c91b043198a805cab29cbe068af
  | 6, 40 => 0x11c216a9a9085a8068d6200d069cdf260ea6309c32c5e1a1a6694aa0681a23c4157929091a4265a3
  | 6, 41 => 0x2d4fa1c42d3404d38c2d38830678ec675201842959cd66b8ad149ad5883d08c6e4adac3b4ad189ab
  | 6, 42 => 0x7ce7340d70ac830ac2805c1f14cc00d8b32ddb045cc96bc605ac2e3542b178241841e1846c0dd17
  | 6, 43 => 0x1a01f264393940e0e4e4494f12c861270f730d096d0753cdb3144a23084f0081a10db26c5900ac2b
  | 6, 44 => 0x4c5b86dc0e3c178268110acee6205350501068d622036400396d8376d4540841a2c8df1dc5304c28
  | 6, 45 => 0x13c101841a6ecb317810528313ed021c0391f90a6e8e103c442fd08468406e461410f40ac36564ad
  | 6, 46 => 0x3c41a67dbf0e4064f1086f81a394f523dbd6c849394396f068
  | 7, 0 => 0x7442e5d5d005c5d1a5cf05dce73472485cc6682e72c1a05dca725c871ce6719c5711c30d9c2705c0
  | 7, 1 => 0x76c1705dda61dd9761cd7610910cca75dd60b9c41bc310c5d53141348c5d10c280b9d4099d374817
  | 7, 2 => 0xc5e61841a0c5e52641f791e3788e01a013784f1761df3541778024735df711de774ca0ac1a77153
  | 7, 3 => 0xd41f7c1f01c9ef730350c5ee3081a0c4e070ded068957b1eb5d5ea200d87a41f04c6337de8329e7
  | 7, 4 => 0x6e01f7c817799f7184a360de4069d37d9f57b8390d521175f4761f37c8266bdf1771e6068685d575
  | 7, 5 => 0x7f2007c5d56704405c137fc177f9fd799e77f0a304dfb7803605c5d790177e8397e5090f1547e1c4
  | 7, 6 => 0x54dd6360ed0b9e648d538017576dcb7220681604255fc7320309a0214de604c174e443801548045d
  | 7, 7 => 0x798b38304110cc21ea0b761f473dcd72dc572013820317520a12426825ed718170ba080d6077d841
  | 7, 8 => 0x7601384575380317a2106d8d04a15483e0e72605795dd0b1b61a20d28dfc04c1a4e417761e376d21
  | 7, 9 => 0x5c2e0be180b81704d217685307d537941a106177306114df10b87285a1585208328a30da1384975
  | 7, 10 => 0x8741a7f1e07382e3be0809a1c7f1eb05cb360e0986c7c21cca0461a06a000c5237bc2b3141757a19
  | 7, 11 => 0x756227d817085f545e09765e68841388153105e33bd9a0b8ed87c3c82061185837c21e57c1782417
  | 7, 12 => 0x7cc2b54c398a22704dd360e2604c1f808951a5e88941f891d72d4171741a7ddd879895730d088c1a
  | 7, 13 => 0x54c618ac2b07ca374cca6d83c05c178a62a74db607c532ce0005c5e829ec10c891a4363b629729e3
  | 7, 14 => 0x360990addd5516d7c83505e30381c5708418be2e8b46c0e4a3550663b4e606a2c45c2b855c7360b3
  | 7, 15 => 0x18e140b9395d428484393401a299f5781c17e2330681374c6832a1816072825e680a320b9218c5c7
  | 7, 16 => 0x85c6972a363801705ca054c288883904de905c1307c17175ce8d4133286f8d183068138b02e75c21
  | 7, 17 => 0x710ca1745d32a32750281602b5d5f00b81f0a02e4e5dd2c8ef098688dc135d4170b9d288c5380041
  | 7, 18 => 0x2cc2e85c268723a0681a8a5d38e4177b417711ca7d42675cb32881a802383bc6161e234e41745caa
  | 7, 19 => 0xa217728d876a0a70c310e63e174398f4177a0ca85cc5671d35d43909a042ce3c069d38edd80da20
  | 7, 20 => 0x329e806a397712673a430681a1a0ca07deb908ef08e027a06190640760177623f8643121dfc771f5
  | 7, 21 => 0xc41a3b4ca3622891e179181705c1a7addc3bc137464548e3908e098fd210acca2782e3be4431523
  | 7, 22 => 0xac1304dc805c2b05c391c83705dd6380d82ad53824ef361d904e4a761e4925e69211a0d9d26e417
  | 7, 23 => 0x4260904e4c1a4310b9d190a02758176d9cd92c2e0e5538f4171a575129dc739f5774994e64285e0f
  | 7, 24 => 0x5d5eb069c066a513bc4308c2e941dc2d42c7b5e704ca054c8093c69706000d5e8885ee938117a24d
  | 7, 25 => 0x7125510c370861117620691f6184e6720177ce540ac17829fa1e8311c609809d294c28792520e42e
  | 7, 26 => 0x960a314c694841f755d50b8ef60c690d9cd714137ba173295e0c6577381305c1706a562a82e48417
  | 7, 27 => 0x96c2e8ca20068957f0179681f965dc7a5f5174b5499c30e4218899a04c610c6318582e758d51742e
  | 7, 28 => 0x76df05d5c5314245d4a074c177a9758dc6806a47360433981a0c4411a5dd61e3707e380ae5c745f8
  | 7, 29 => 0x78c131757504e5f711837501395421175d428c17938377f25e3d5217265d7a109069cb7123776216
  | 7, 30 => 0x79dce7f9e279637748538c5b60b8ed98413770d805c2b9502b939eb746067c4d874d6871dfb9816d
  | 7, 31 => 0x975d196df00c5e89420761c43790c505c1a105234e5d374e659906370e5d8bcd57aa637726210de4
  | 7, 32 => 0x78dcd05de47a41348dc40981a7cdb60e4958f8ed99817771f605e590681361e09314177c923799c8
  | 7, 33 => 0x42417069fc9541a05c178595e0b9fe54cca7f06f0c5d309843799fb07db60d81f45de809a168dc1f
  | 7, 34 => 0x39a0405c138ea6a2803128c179a6030d41f7601704e687102182267069ca4e65c7a01a751530c49c
  | 7, 35 => 0x175e8068ca7520960de04841a7d8809acab3620791017175b948dc5928130c4804861907dca9ac1f
  | 7, 36 => 0x1e81f7302e05c178fc2e8341a7f217755e61ca6c05e3e281d181a4c3bdc304c630e4283bc43710d8
  | 7, 37 => 0x3241f05e6d07c698a1c742dc361d837e1c4361e6105e805c1379868752383d461288c50992366821
  | 7, 38 => 0x8261607ce07701a1845d200ab7e5531741f3bdc87c02b068691863a7a01f71c31821d305c687b469
  | 7, 39 => 0x57dd78381385e0028c3505de88ae06719ee098959b9e45d5c386e268208792817798c504e5b6e600
  | 7, 40 => 0x4ca3484397349c4541730258855db70d7588df904c1f0d81a6d82e3b417729c804de32ce2a0b9b6
  | 7, 41 => 0x8a01a28def76cd01865521cc99c1d8068ca8c4313623174c283bc1a0981a04c2e099e67a1e39bc69
  | 7, 42 => 0x9ce7205c1f801836be717e1ca7ac958dc587a1f63615410cd8799e77561d7b05d78c175d41760c35
  | 7, 43 => 0x97d758de3f2701f04e4f8ec3c1467480a2e04c2e8b4267d5e079a1d71c6980a6e5d5fa8ac1780a4d
  | 7, 44 => 0x54e2917a710a2570ba770ac170ae7661c617301f1046328c238b028784d8315173805d7da7517608
  | 7, 45 => 0x7b602999e77a01a8315328e6e3997532a340ba5005ddd54e409e2716bddd254668c4175d5c814e37
  | 7, 46 => 0x7a64d28c3176279104171e8ca8a59a178ef8201a8b4f1068612ccca0d87280c2e760179241306a22
  | 7, 47 => 0x7e02c54c178d4132566778e4984639551c805cd817cc5799c785d230c42b9521c61c17068ef8a123
  | 7, 48 => 0x186168c0613be3d71e166681705c1714ddd1c81a7a01a7b81779c1760e54271530685d3822e7281a
  | 7, 49 => 0x60e7a11017328a384cf190a4307d23395f310df40d9d505e020e4b3962219e8ca7b59c71c2e04e57
  | 7, 50 => 0x728b3791c5084d58da3c254a22003782575771c77a1870b8e054d54485e0841c13bc177a1536d9e4
  | 7, 51 => 0x8201a04daf7a1d685d879f1d848ddd0d89586dda05d21090ca730138707a0c62905e569f27b06a17
  | 7, 52 => 0x1120674c698081a201f976e7d8184132a4d8f41a0681a1c8951c61f07e3d734171a41a0c543728ca
  | 7, 53 => 0x6d94b835ce28c17970ef9001a771ce9a47a71e027999a93d0970616328e008621939db0c5d63567e
  | 7, 54 => 0x2cddf1f25e0686192280301cc7d6709fe570442304e0277013551dc7dc5d7d463499e43b4175d5d5
  | 7, 55 => 0xc56d77e098265b1a41376d549483783036820729ac2ea083573469a05f53297597c398721677e3d
  | 7, 56 => 0x95a5009dce05c2e70dd617413969d87612179a742801f72217931e8729c50d5d6381e805e3077638
  | 7, 57 => 0x85e8528c2e106281f1c405c5d3b666750ca044135d6091768406a312d6360d4ca8ddf5a0e387d81a
  | 7, 58 => 0x361ee1a0e074c1f14c173165d7487a05c1705e5952e1e1c8417f01a10e56981eb0d6695743674c72
  | 7, 59 => 0x54ddc9782e176430d4616d82804dc37048a85c1705c21265f0745f57a41705c130ae861b02e2ad5c
  | 7, 60 => 0xa1c173265398c5304e02a217509831745ee34237785e481a74739d89e93904d53069fd05de3a1dd5
  | 7, 61 => 0x746591b1f490e6b262596b81774e306d817755cd0689548cc905c13671237a1798de8978216669e8
  | 7, 62 => 0x69f698a8a381c58dc1773de0361e334217264170f03954dd65b41a18637762629f0537442b2c9c6
  | 7, 63 => 0x7981a05c5d06a0da2e6492e6928cd894e097b5ed3bc2673121271dd76e130981f04c2e74a547f117
  | 7, 64 => 0x1a4b28392804dc405e8c782898dc1305c1748d53069ed32a2007dce864390981a5a82b314173c4a0
  | 7, 65 => 0x6681a6d82e9c02b0b9218a9c4801f00d9f5175f49b1ee04e3105cd80901aa35c53b67d858ef04c5d
  | 7, 66 => 0x86ce6329d104cef145d21c81a0c6081768e0c68c329fc266857ac9204def0c46e04e49845ca7302b
  | 7, 67 => 0xe62607c950e4262828154e0920013871d804c1a70deb280350d813920ca7f24994c69202058745e
  | 7, 68 => 0x1a42e74de685de805de871121a3e62309e6340172adf0091d457c1f0c41a05e0074c5f5d4317101a
  | 7, 69 => 0xc4d8750390d9e10681f669e6068131a426715f505e911b9d176df604dc4571d8764d83981aa401a
  | 7, 70 => 0x3142ea19c307dc70adfc04dc979868361e682c3605c1705c5d28cef14e17939837107254c5d04c5d
  | 7, 71 => 0x739750681a09a7109a848c41745e93a1c580b9c58506128e2470e7d05dc68de117b81721e927a095
  | 7, 72 => 0x730398ae00824e01046876202762376d9f67986961de174c430b8a3711797ae33068d870c2e18521
  | 7, 73 => 0x80463708238de8127095185fc8701f05de6394433604479a268564806a678048a734a0a501a161e1
  | 7, 74 => 0xb9238dc5e280c50b8a3086630e5c4821755d5750c6097441a54dd31a01f731d885a05751dd175b6
  | 7, 75 => 0x4c5d79ced0d5f47e01a79853821c8774f13bd4b7ca3770c377007a0add85a813858a632a1d7c092
  | 7, 76 => 0xac9584523760b38423c04cb50b9540685d7f1750e4617252107df3824d828c1f0ade6808ab8026a
  | 7, 77 => 0xc66c60c2e820430d5ca328130442b2cd53a20438026761249a59d31a5b6831d17691aa568b068b5
  | 7, 78 => 0x4dd33bc419ea08328177c24187cc55d4d8111d3281e87741f822727d82605c2605c1754c807a080
  | 7, 79 => 0x3bc170681707dd3a14983bcd872036176967f0e00c4170e5c77dde9820ca7981a28c36068e60d42e
  | 7, 80 => 0x8d4b37b81360c1704e560b9c1069e69f1ea70e12175ca2542e07d260681f7f01f5d65c1b2973c617
  | 7, 81 => 0x179837b843722181a48007c1a104ca4686886de405e9960d23a60537f19a0add37a22a801f8255dc
  | 7, 82 => 0x71c172cc1a354d87eca20adc783c177ba8b1741704cca8dc951a1d805c137564d8f60271c697a05e
  | 7, 83 => 0x551f55d417758d83141a61e081841f084a00de5c871d8184172cca37601a0681771c9904c1704e80
  | 7, 84 => 0x329b614c6971039930177760174c8789a9274e47751ce710ef2ce800c6573c4633297575c5d32863
  | 7, 85 => 0xa686905cc57712305c410681779ddc099da3bd21300a28c831280ca9dde605c17174e004c1728cb3
  | 7, 86 => 0xac1a5d5c70b8723285d174728dc130d9dc809f57385d76d835d4170d8e605dd81856a07dc30a139
  | 7, 87 => 0x69c13966357dcb32ae177929279a4805dd30c4690c42b7719c04c2e54c87202367066f098ef85e3b
  | 7, 88 => 0x955dd0e4687a0957e4171785d068536e63b8a5d14e5877316d300139042e0ac437981a9566274c95
  | 7, 89 => 0x8341a6e5c105dd6a20d878cd87b62c068ef05e37a5687a341754d9f90d757a01a76264201cd81869
  | 7, 90 => 0x57217866108dd5328c1785dfc48d7579154315ed8bc1748cc996a8985c537703128c5d2ac17185e8
  | 7, 91 => 0x7002e069397ac6f04e1307de0068610699a1b23134121104318de17770e078813744170ac138ae59
  | 7, 92 => 0xe4317b60810dd57481305e1f04c2609841a6c68a3839755fc7495c9a49c05c315a99a7589946a37
  | 7, 93 => 0x4863778c1a8595399dca6d9db05de904d2185c1707cb28f42190e225d480a702b74c1a05dcca4a35
  | 7, 94 => 0x99c42cc1f069e8069757f644a55237b6184a03582e09710179b89574e8573061956245d4c0068b3
  | 7, 95 => 0x1f1ed17431855e385de409a027b85d85c2e880d504de8825dc7a07a0ba320e41a175c19605d3b4b2
  | 7, 96 => 0x7801f28d83068c5
  | 8, 0 => 0xa8a9e90de99e68fa281704ea17781789e9e831d30baa0a7de905e97a7413778d8a7a3a04e9d86a9d
  | 8, 1 => 0x8c69e175f906a8f8ea8f7a01aa968a86a8fa168f04e16a7aa49fd75a3e797a61aa7c1377a7905ea3
  | 8, 2 => 0xa86a09fdd8a7e430b9e80ba3105e27830720ba977a63a722a0a7a1a858177b61aa745d86a798c6a0
  | 8, 3 => 0xa7aa89e6275d6a490c2e8e9e905c1aa9e8504c135d6271caa609a730baa3a8831a3e7336231779e9
  | 8, 4 => 0xa8ea57e5de05ea89e4177e64389e7fa76a4a9ea4069e905de80ba8505ddea782e9fea2a7aa5a2aa4
  | 8, 5 => 0x77a737a4d8a7685a85d3a7df98c68fa16a18e826a5c5da923109a8aa9ea6a74318e8177e413a79e9
  | 8, 6 => 0xa96a27a29faa29f9cc2ea84138c6a577a9fa929da9a3105e73a5c3690c5d07c1f9cdf9a96a29fc36
  | 8, 7 => 0xa7c2e04dde7a6a0a9817a5de883013a79dea769e0baa60ba7304e1a77aa704deda76a8a3c13a927f
  | 8, 8 => 0x9e631a881709aa3099f905c1faa1eea802ea74d8a8817a7c2e8c6a7a9aa4a3c2e5d6a1a28d8a8df9
  | 8, 9 => 0xa9e8f8581704e8f9ce31a3e7f7a42e0ba8f05c17a282677817a5e0c8c42ea16a6779ee77817a3e9f
  | 8, 10 => 0xa8017a82a59e63177a3aa929e0ba3177aa50ba9f90c2ea781705e1a09a9e5d5e8868178305d7a61a
  | 8, 11 => 0x7e41aa1417a8017a92a50b8138c69e7a60c7a02ea29e9aa21a9e63189ea4a3e9e06aa08c6a71c8d8
  | 8, 12 => 0xa3ea67a69f9cea00b9dea5e27778268c42e5d4139fc13a767904e8a9fc179fe27a9c1790ea2aa2a4
  | 8, 13 => 0x8c69d0c4131768aa79d804c268c42e8681fa167fa92a8a29c817575a3ea205e43a923a176a18ea73
  | 8, 14 => 0x7de8a8643a969d05e9f762278c5ed05ea58582e85aa5360d8a5e3a90c13a2aa0a91e97229f05cd8
  | 8, 15 => 0xa3ea677a9f722a5a8aa405dde09a9f77aa10ba8583072a7ddea8e9e90e97a7aa27a42ea3c31a75e9
  | 8, 16 => 0xa3c130b9de74e9fa7413a7c137a627a3e977ba9d7a4d8a8e9d77a9d0b8179fdf9a3e3105ea6a3ea6
  | 8, 17 => 0x7a6a08302e07e8fa8dd389e9e05ea8362a7a7a730ba8f05ea286aa606a9da7a3a0baa377aa1a9297
  | 8, 18 => 0x9e61a8c69e7b42e05ea8a98137b8267a69fa902ea142e89e9da969717413a869e7b5f9a3df983013
  | 8, 19 => 0x7a57589ea68c6a704e7fa9a9e8c67f90e0c7602eaa1dea281305e9e9cdf95d631a1413a9ea38c472
  | 8, 20 => 0xa9ea8a3df90b82e5d413a901305e797e68504cd877817aa2737e69f0d82e0ba438c417a91e9a9e9e
  | 8, 21 => 0xa2aa4a928a7629f3602ea76a09cc177a5de722a5a7a9e0b82e9cc5d05e1a831de7baa40ba9da823a
  | 8, 22 => 0x8328fa3e9790c31361de05e3104e9d8c6797a2a80ba310baa57781305c17a28318c426a7dc89cc17
  | 8, 23 => 0x7a68f3629fa928fa81d30ba318e81a77aa2a7685a79e9a2817a861a7a01790e31a7e9f04ea690c26
  | 8, 24 => 0x20c09a4305e9f
  | 9, 0 => 0x36026360d83602e09826098d8098263602e09826098d8360d80b8260b8d80982609826
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 7 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 8 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 9 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 10 => checkCutEntry dom_58 roots_58 5 s ws hint
  | 11 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 12 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 13 => checkCutEntry dom_43 roots_43 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z5_96 : ∀ i, 96 ≤ i → i < 102 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 102 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_736 : ∀ i, 736 ≤ i → i < 748 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 736 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 748 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 (range_split z6_192 z6_208)) (range_split z6_224 (range_split z6_240 z6_256))) (range_split (range_split z6_272 (range_split z6_288 z6_304)) (range_split z6_320 (range_split z6_336 z6_352))))) (range_split (range_split (range_split (range_split z6_368 (range_split z6_384 z6_400)) (range_split z6_416 (range_split z6_432 z6_448))) (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split z6_512 (range_split z6_528 z6_544)))) (range_split (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640))) (range_split (range_split z6_656 (range_split z6_672 z6_688)) (range_split z6_704 (range_split z6_720 z6_736))))))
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
private theorem z7_864 : ∀ i, 864 ≤ i → i < 875 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 864 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 875 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304))) (range_split (range_split z7_320 (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416))))) (range_split (range_split (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 z7_528))) (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split (range_split z7_592 z7_608) (range_split z7_624 z7_640)))) (range_split (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752))) (range_split (range_split z7_768 (range_split z7_784 z7_800)) (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864))))))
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
private theorem z8_208 : ∀ i, 208 ≤ i → i < 213 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 5 208 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 213 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208))))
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

def target (x : Fin 6 → Bool) : Bool := (8394556299731214378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129546__k11_aux

theorem PEqualNP.Outside.V_meta_129546__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8394556299731214378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8394556299731214378 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129546__k11_aux.upper, PEqualNP.Outside.V_meta_129546__k11_aux.lower⟩
