import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126938__k11_aux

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

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0xccccccccaaaaaaaaccccccccaaaaaaaaccccccccaaaaaaaaccccccccaaaaaaaa
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xccccccccff00ff00ccccccccff00ff00ccccccccff00ff00ccccccccff00ff00
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x7722ffaa7722ffaa7722ffaa7722ffaa7722ffaa7722ffaa7722ffaa7722ffaa
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xececececaaaaaaaaececececaaaaaaaaececececaaaaaaaaececececaaaaaaaa
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xccccccccffaaffaaccccccccffaaffaaccccccccffaaffaaccccccccffaaffaa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x4444cccc2222aaaa4444cccc2222aaaa4444cccc2222aaaa4444cccc2222aaaa
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a00a0aaaaa0000a0a00a0aaaaa0000a0a00a0aaaaa0000a0a00a0aaaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5f0affaa5f0affaa5f0affaa5f0affaa5f0affaa5f0affaa5f0affaa5f0affaa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xfcccfcccff00ff00fcccfcccff00ff00fcccfcccff00ff00fcccfcccff00ff00
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x5702ffaa5702ffaa5702ffaa5702ffaa5702ffaa5702ffaa5702ffaa5702ffaa
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xfcecfcecffaaffaafcecfcecffaaffaafcecfcecffaaffaafcecfcecffaaffaa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x4444ecec0202aaaa4444ecec0202aaaa4444ecec0202aaaa4444ecec0202aaaa
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x4444cccc7722ffaa4444cccc7722ffaa4444cccc7722ffaa4444cccc7722ffaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5000f0a05f0affaa5000f0a05f0affaa5000f0a05f0affaa5000f0a05f0affaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x5444fcec5702ffaa5444fcec5702ffaa5444fcec5702ffaa5444fcec5702ffaa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_35
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (2, 34), (32, 34), (33, 35)]
def r1sG : List Nat := [0, 33, 2, 2, 32, 33]
def r2sG : List Nat := [1, 1, 3, 34, 34, 35]
def mpG : Nat := 0x3f
def pool6G : List Nat := [36426171351297]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32322
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f27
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

def isoMv_42 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_42 : Lower dom_42 roots_42 goal_42 4 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (2, 3), (2, 10), (19, 3), (27, 11), (16, 17), (16, 24), (19, 17), (18, 26), (27, 25), (27, 26)]
def r1sG : List Nat := [0, 0, 2, 2, 19, 27, 16, 16, 19, 18, 27, 27]
def r2sG : List Nat := [1, 8, 3, 10, 3, 11, 17, 24, 17, 26, 25, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x9844555f
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000c0c0c0cf000f00c0c0000a0a0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3cc20f30d30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc0a3ceaaa00575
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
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

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

theorem low_39 : Lower dom_39 roots_39 goal_39 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f0, 33, 37)] (by decide +kernel) (by decide +kernel) low_35

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a00000a0a, 0, 1)] (by decide +kernel) (by decide +kernel) low_42

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (2, 34), (19, 3), (16, 17), (19, 17), (49, 17), (18, 50), (32, 34), (33, 35), (51, 35), (48, 50), (51, 50)]
def r1sG : List Nat := [0, 33, 2, 2, 19, 16, 19, 49, 18, 32, 33, 51, 48, 51]
def r2sG : List Nat := [1, 1, 3, 34, 3, 17, 17, 17, 50, 34, 35, 35, 50, 50]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 30
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6f188c5ea4023ace48ad369dcde0887dada81c5cc3cd03ac68e4ed4c5df4773bc9cac43b6e75c00b2508c7eb18ccb369e9958d1983bd00a979fbf149251d7797316d6a06f25c3506ce79cf1649ff77851c4a6e3416b76d541107ce13bb626923b26845029f3e54e23965c872368236322cc126d0d830ce7
  | 5, 0 => 0xe49a92e5dc4a32a1cc3cd03aa20b34f19e9958d19e4f78d698af60407edf20c857b2db944ae3d7b647c8ff9c4213af592e5ade2929c5ac2a26366b082368236318e3986409463f3009277e36
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0000000f00005000500050005f0003000f0003c000c000c000cf000f00000000a000a000a000aa0000000a00003000300030003
  | 0, 1 => 0xf000f000a000a0000a0000000ac000c000c0000c000c00000000c0000000c00000000f0000000f00000000f000ff0005000f0005
  | 0, 2 => 0xc000c00080008f000f000800080000c0000000ce000e00000000a000a00000000f000f000c000ce000e000e000e8000800080008
  | 0, 3 => 0xf000a000f000af000f000f0000f000c000f000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x19440419026419e30478c8141904e419da241b1624191664388094190ca42082941a08241a086419c864194824188204
  | 4, 0, 1 => 0x19ee2422c494209494b1c8241905543904943d0824390c941ac4041880a479c93491d82419c40419cc04
  | 5, 0, 0 => 0x19c823280671010672304a019041478ce4128ce41417233904a019162400c82520cf1209403390483c1c82500ce4320ce414d4672092a3390405
  | 5, 0, 1 => 0x486720947a3904a0390494
  | 6, 0, 0 => 0x19c824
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
  | 0, 0 => 0xe7c132dffce95cfa0acd2a3416a3
  | 0, 1 => 0xfb48402a542800a54060f05f7bfd
  | 0, 2 => 0xa143ed20032c82b20bfdeb77a850
  | 0, 3 => 0x3df2ffcb9fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc783308c78ff1cfc20cf703800e3
  | 0, 1 => 0xfffcc17fc23f08c400e1f03df3e8
  | 0, 2 => 0xfc73f1c3873f083003f1cfffcc14
  | 0, 3 => 0x3df7ffa3ffc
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
  | 4 => 13
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9ab9915cc90d529ad55f64698af604084f4c75359dd67cc587818bd574cc84f564b80b047c8ff9c4213af5929c5ac2a1f36c275
  | 5, 0 => 0x9c3a668177ee62684b5405dd459eb59a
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
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 30 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 14 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 30 → Z 4 i = true := (range_split z4_0 z4_16)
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
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (4, 5), (21, 5), (16, 17), (21, 17), (49, 17), (33, 37), (36, 37), (53, 37)]
def r1sG : List Nat := [0, 33, 4, 21, 16, 21, 49, 33, 36, 53]
def r2sG : List Nat := [1, 1, 5, 5, 17, 17, 17, 37, 37, 37]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd6ebbf24d1a155d89f0353f577ec0a5764bf8056531db19e4ba19a124b6d74314b506e330617c059
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x800080008000833003300000000880000008800000000000330033cc000000cc000300030003000308800880088008a2002200000000
  | 0, 1 => 0x3000300030003c0000000c0000110011001100110000cc000000cf3003300300030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x631c462b14632a462194832146321463174621543214432104
  | 5, 0, 0 => 0x63214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8a3c29a03d9e32cbaac2
  | 0, 1 => 0xd38a11561fee
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe33801c07f1c38cfff80
  | 0, 1 => 0x7300000e3f8c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_46 : List (Nat × Nat) := [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

theorem low_31 : Lower dom_31 roots_31 goal_31 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 17, 19)] (by decide +kernel) (by decide +kernel) low_29

theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa0000aaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_46

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (33, 1), (2, 3), (2, 34), (19, 3), (4, 5), (21, 5), (6, 7), (6, 38), (23, 7), (16, 17), (19, 17), (21, 17), (49, 17), (18, 50), (22, 54), (32, 34), (33, 35), (33, 37), (51, 35), (36, 37), (36, 38), (53, 37), (55, 39), (48, 50), (51, 50), (52, 54), (55, 54)]
def r1sG : List Nat := [0, 33, 2, 2, 19, 4, 21, 6, 6, 23, 16, 19, 21, 49, 18, 22, 32, 33, 33, 51, 36, 36, 53, 55, 48, 51, 52, 55]
def r2sG : List Nat := [1, 1, 3, 34, 3, 5, 5, 7, 38, 7, 17, 17, 17, 17, 50, 54, 34, 35, 37, 35, 37, 38, 37, 39, 50, 50, 54, 54]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 22
  | 5 => 165
  | 6 => 153
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbbe5e61ddb100bedd903dd7db2e8edbd683fad8cfbbcf90ce0aa7e8c9a59dd0c630be57be83ea07a07c89bda004e9df9d07aa44955ad5f492ace3bb801a48b87afdd63e798b189c56f134a54a973ae62847869e2809f6a0
  | 5, 0 => 0x5f4b4a6a5e1d9f875b9cbdc15aa8c00e581ce0765699af9752fbebbe518c533e511048d850020ec14f81e8c74c358ce54baf03664b68e9c74aa7bd6e4a88acde49a574a349037d5a48af5d53488a7201428ec60541f758e940fbfabc38beb257372c2e6635897bd9356a32e534d9ae4a345eddf332c7244e30ea6cfe30d2d2b9304642882f5244d52b29f6f3282ad8bf27a5708526413505262538e42502796723c6cd72235805f5230c78d221dc2aed21c92a14212208cd209040812058882d1e674b741ce7e8bb1b0ce9d918c88e0218ba3fef1816d9c114c7870c13478ea81205513210d7a64f101bad780ee284900d751e1b0d62c6d60b6da517019e40ac
  | 5, 1 => 0xd661de87d647c573d4d0f88ad48ecddad0fce35bcfa1ef83cd62e453cad0e089c722ba15c2bdaffdc16f853cbf48d084bf0963b6bc713771ba92212fb79bfc34b73485e8b59fecddb59c0c79b43c02efb3d7163ab36a1ddab10a804cab49fdafaaa30485aa8ad83ba680ae8ba655bdbca54fca6fa4501de19bcc3edc96190a03956c00ba942510a28fc0068a8f3d52218cc8a9828c4b27118c48f8f2849e52c182cf751180cf00267fc925a97eef005c7e5258c07e102e107cbfd4cf7c3c4dbb7c030c487a7e439179325ae5785acab778257242781fdceb765cb82774e5eb3e6e62d0816d6cc1456b6c3f1268ce9569669a4d42641ab4a7637a109f60f5bed6
  | 5, 2 => 0xff276191fdb93c9ffda9df5bfcd45d86fc60e444fbb28218fba6b2a3f8c52118f8b95f8cf88ff6e7f831d32af79fc622f58ef53ef30c835bedd1758feb78b91fea680634ea5fdeefe9e6352ee7f1136fe793b512e5fad4d7e5e89c68e5812b16e461ef04e3f56fcde293d7ffe285f55ee20c4b9de1839250e1626cf8de0eb2d7dded8d7fdd754211d9a8ae12d835f070d6a85004
  | 6, 0 => 0x74c71c5274afd82073a322927323910271523cd96ebff4bb6beba39968c866b268111a2b66643a24655387396413816563f25c0d63cc237f63069edd62457c06602887c15f214d135c4907235acf0d6c5a3bd4ed56baafed566a035454cfd6d553083dc552f523db5246f923511544f24dd5ab314ae1062c45e4ebd6454d9f12416dcc4a3f9a6a393e3a45a53d08c2323c2019e53c111c863c031f573a140ce93993e2b9355327d8326207382f7892332c7c9cd62afc17e62a78abc325dd97ca25cd91e921ce839f216887d120c65b701df3a8581617511114a6b23412bc9db9124ff59f10aca41e0ffabc5e0eb15ea20b0410e402faf5b5029f703e00d1709f
  | 6, 1 => 0xce7d3e72cb3f5396ca21c25cc9d9e863c97b5766c7ca741dc5933e73c53e9485c4dc379ec224e873c16b656ac0aa4293c01d9fcdbe4f6e8cbde63789bc45387bb9c2216cb9319cd1b8d05902b5571363b437223bb3aa335cb04c9815afbb20acac3a71beaa84bb06a655bdbca52812d9a46c1a02a1b333609553c75a954c8cce9519b073941ee1eb93679564928aab7391f62c13910e8eb590aa02728ffdd16b8f028b4c8d251d198b8dabd38a3b609887ac813384d010b882112b268202ddc981b750a67fcce0a17fc925a97e36a1b87df95a5e7dac210e7c89c1b17be4219c7a847ae57a37419579d197a0792c266a78d1490b7824b79976e44489765cb827
  | 6, 2 => 0xfea998f5fc6a46dffc39995ffaeab9ccfa7716b0f93dd9c5f7cab43ee9a5e9c5e540dfade2e69821e1cc0034e0ba0062e0ad8e9cde1e2226dc488484d9c7a2bed8d3a50bd7dd32b9d647c573d49ae56cd3806238d32be2dfd126d0bbcfb70366cf4fe8d5
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67d8f9f269bf98b147ba2e0454a3f876e667d0cec25ed8739955bbd1f43ed5279027b801ee2352f7d61fde185d1249c6e811927a610ed4e76f003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000000000fff000f000f000f0cc00cc00cc00ccaa00aa00aa00aaff000000ff0000ee00ee00ee00eeee00ee00000000a800a800a800a8
  | 0, 1 => 0xaa000000aa0000fc000000fc0000ff00ff00a800a8ff00ff0000000011001100ff00ff55005500550055fc00fc00fc00fcee000000ee0000
  | 0, 2 => 0x5700570057005711001100110011a8000000a8000003000300030003aa00aa0055005500000000ff00ff0000ff000000ff55005500aa00aa
  | 0, 3 => 0xff00fc00f000f00000aa000000aaf500f500f500f5ff000000ff005533003300330033cc00cc00880088ff005500ff0055aa005500aa0055
  | 0, 4 => 0x5500ff005500ffff00ff00aa00aaaa00aa00000000f000f000f000fffc00a800fc00a8fe000000fe0000ff00ff00ff0000ff000000000000
  | 0, 5 => 0x55005500000000ff000000aa0000cc00cc00ff00fff100f100f100f1aa00aa00880088ee00ee00cc00cccc00cc00cc000002000200020002
  | 0, 6 => 0xff00ff00110011ff000000fc0000fe00fe00fe00fe00005500000055ff00aa00ff00aaf000f000f500f5ff000300ff0003ff00ff00550055
  | 0, 7 => 0xfff500f500f000f0ff00fc00fc00fc55000000550000ff000000ff00ff00000000ff0000ff00fc00ff00fcff00ee00000000
  | 0, 8 => 0xcc00cc00880000000000005500550000ff000000aacc00cc00cc00ffee00cc00ee00ccaa000000ff0000ff00ff00fc00fcfc00fc00000000
  | 0, 9 => 0xfc00fc00fc000000000000ee00ee33003300220022fd00fd00fd00fdfe00fe000000000000ee000000eeff005500ff000055005500ff00ff
  | 0, 10 => 0xaa00aa00ff00ff00000000aa00aaf000f500f000f5f500f000f500f00000fc000000fc0300ff000300ff33003300330000cc00cc00dd00dd
  | 0, 11 => 0xff00ff00ee00eeff00cc00ff00ccff00ff00ff00cc0000ff00000000aa008800aa0088ff001100ff0011fc00fc00a800a8ff00f000f000f0
  | 0, 12 => 0xff00aa00000000ff00ff00ff00aaaa00aa00aa0000ff00cc00cc00ccff00ff00aa0000ff00ff00cc00ccff00aa00aa00aaff00ee00ff00ee
  | 0, 13 => 0xff00cc00000000ff00aa00ff00000000330000003300000000330033dd00dd00dd00dd
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60801241808011418087804183810041204211406182904120420f4123808441a0c100418084004062420b4062408a4120440440e1828440604200406080804
  | 4, 0, 1 => 0x18182984180c1174180c0164180801540604214406182934
  | 5, 0, 0 => 0x18742841ea981890a9546034814228c068c2845188848508a850090a11461f061422830c682125181821b3ca1821b224946033a10da8c0c682115187030508a1820f3649460634107a990c142125
  | 5, 0, 1 => 0x181840514a304851e29462e0c6822860a10f125182470514a0ce85084941895a10928c06b028454c0c30556a30189541140031204220c3a142115428032908a0c482021146030a11428c0c1538a5
  | 5, 0, 2 => 0x761828474a31c8e0a115c030c1422b70618284518d848508a30c86146d46036a14028c32242845062428a24a303044e6d46060a3da28c662428f5180d90508a3048514454631121422b006182af5
  | 5, 0, 3 => 0x18242843ca24284224943080a1092890a107925321828a24b041c00a11448e0a1092a00c1423f5180c48108a301be0a1153030c692a80180c10040c1422724a31e830a1146190c15e28c06082005
  | 5, 0, 4 => 0x181828494a324860a1146090420228c3a1451154c0c30590a30189040146060a3c528c3a1478a5181a3841ea0c3054b1946060a122a8c06145145180ce8a36a3018688114603130c22860a121125
  | 5, 0, 5 => 0x180c35008a0c2842849460508508a8c322428a5180e78508a302841e5146401c14228c1c14214518242844ea0c305093946190c14228c061824d51864e8508a301cc0a11419d0a28928396242845
  | 5, 0, 6 => 0x4c3018500a850060a2943011014228c07542845180ea0514a30485094d46090a12928c5c1821b5180c304a2a34185080146037c14528c0c1421e51a0c48508a301895a1146031208528c5c1828a5
  | 5, 0, 7 => 0x183828400a30c860a2946193a14528c073028a5192430514a981864a6d4658061452a1401821b5062410424a30482084557060a10928c120820f5180c32914a0c305af5946030a00528c12381045
  | 5, 0, 8 => 0x181948422a0c28400494606146c8a8c62142145180ec8508a32c03086d460652107a8c0c3c51b5181420022a983054a454605083c02a60c1528f518261841ea0c305082d41860214528c06242165
  | 5, 0, 9 => 0xc042841ea1828a224946030410a2d80614212518b848508a1828f1449465a0c14228c0614217518142002aa30485085546190c10da8c321828f5061948424a0c30a364946030c68528c661879b5
  | 5, 0, 10 => 0x602142115661828f24a997060a9546060a28f2830c682255
  | 6, 0, 0 => 0x6181050849af8c0618284618181050845908c062428461818105083d865e061828a6ba301860a1186060a1089e6003018508514603401828a618182842371860312142126180c305096d86030cb4284618e41890a1186030c142466
  | 6, 0, 1 => 0xbc0c3050849800c5c182845180c4850851865e0c142116181a185083d863b061828460680305084986036a2428461978305083d86030c142166180c3050959b10c061828a619841860a11866006182846423018652118603401821b6
  | 6, 0, 2 => 0xcc301860a11802140182845180c305ae11b1030c142126180c30508fd8633061828a6c430305084586030c142656180c3050921b10c0c1420f6061828424e98664061828464c301860a29b18c06182846180c4c00a11800c06241045
  | 6, 0, 3 => 0x4c30305084586060a1078a6180c3680a118603402428464c30305083d86190618284618cc186086d86030c1451160030186146d46030c1051b6180c3051e29800c0614200500981860a954667061828464c30186086d93030c142256
  | 6, 0, 4 => 0xc3010a114186040428460030c860a1140030c145125180c304364586330c14211606182841449800c661828f5180c3041e6d86330c1420f60030305144553030c142126180c30508bd86060a1051160032c030a11400c0c1478a5
  | 6, 0, 5 => 0x180c30509a981860a108926000c304364946030c1425c64c301860a95930c5c18284606182841e4986031214200600303043645508c4018284600303041e6d580c06182846180c30509a581865a142126660c305084986030ca82846
  | 6, 0, 6 => 0x180c30508d186330624284618182844a3d800c062428a5061828425598603121420a64c301890a1186030c042846180c305144986030c1129b60030305087940060a108925003019d0a1140060a107925180c3054a2986030c1421e6
  | 6, 0, 7 => 0x19ac1860a11860312142116180c3680a29800c0c14227582301890a118603121420f6180c30514f18619061828a6c630305083d86030d0c2846180c304364981860a112926180c48e0a11908c061828a6760c305084986060a112916
  | 6, 0, 8 => 0x4c301863411908c0c1420f660301860a2980031214212506182d70849800c1214211500303080a11400c121420f518181080a11800c321828a518643050829908c061821b618182842249800c1238284518182841e4986030c1452f6
  | 6, 0, 9 => 0x6030c1422b6c4981860a11866c06182846003019d0a2946030c0828a6180ce850829860312142256420c3050849908c0c142116
  | 7, 0, 0 => 0x4c301860a11b10c0618284619781860a11860340182846180c3020a11908c0618284600301890a1146030c142126180c305089580030c14212500303050845400c0c1420f5180c3050845800c061821b5180c305083d863306182846
  | 7, 0, 1 => 0x301860a2946030c1420a6
  | 8, 0, 0 => 0xc06182845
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
  | 0, 0 => 0xfc821adcf093e0a88cb9cace3a52fc8fe50acefbdeace2002ac81a50
  | 0, 1 => 0xac83a50ec8da50fff3a52fff2002531dffd531c5adef8dbfcac8fa50
  | 0, 2 => 0x537e5af5310421ac81a501072403acee5af000dffd03701af5311a50
  | 0, 3 => 0xff8b3e00060002df1d7edfc8fffd5773463a880a10ff9fffdaf93bfd
  | 0, 4 => 0x537c5affff3a52ace2002cf093edec8da50ec8fa50ffffe52fc82000
  | 0, 5 => 0x5310000fc83a50a88dffddf197e1ace2a12aceeb9ea88ca100062002
  | 0, 6 => 0xfff2423fc8fa50efefbfe03101adfcefe52cf0d7edfcffe53fffe5af
  | 0, 7 => 0x1addf193e0ff8fbfc500c400fc8fffd000de50ff8fffcfce2002
  | 0, 8 => 0xa880a10000c5ad0370002a88cbbdac8fbdcac8fe50ffffbfeef80000
  | 0, 9 => 0xef8da50000dbdc5773042ff9dffdefe2002006018eff9fe50531dffd
  | 0, 10 => 0xaceffff0001a50cf193eddf0d7e003001ac13725af5773442a88cfbd
  | 0, 11 => 0xffffbdefc8ffdcfffffde0370002ac83a50ff9fe71ef81a50ff8b3e0
  | 0, 12 => 0xfce2002ffffe52ace3a52fc8eb9cfff3a52fffeb9efce3a52fceffde
  | 0, 13 => 0xfc82000fcefe5203700230001461fb9cfbd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00c2f7cf483e0fabc39c0de3ef7f00fc00ffffffffffc1080de02f4
  | 0, 1 => 0x3c00f00c000fffc3fcfffc1080003ef7f21c108fffc3fcf00fc00
  | 0, 2 => 0xf21fd0b000000000000000003c030de00000003ef70ff03fff21ffff
  | 0, 3 => 0xfffc3e80de02f7ff5c3e8f00fc000543c63fabc39cf21fd080213d08
  | 0, 4 => 0xfffc3fffffffff0de0000cf483f7fdec2f4f00fc00ffffd08f00c000
  | 0, 5 => 0xf21c108f00fc00fabffffcf483e00de0294fffc39cfabc1080003c03
  | 0, 6 => 0xfffc108f00c000fffffff0210108fdefef7cf483e0f00fc03fffc108
  | 0, 7 => 0x2f7ff5c3e8fffc3fcf00c000f00fef70003c00ffffffcfffc108
  | 0, 8 => 0xfabc10800000000ff03fffabc3fffabff9c0003c00fffc3fcfffc108
  | 0, 9 => 0xfffc1080003ef70543c63fffc3fcfffc1080ff03fff21fd08f21ffff
  | 0, 10 => 0xde3ef70003ef7cf583e8ff4c3e00ff03fc0ff3fff0543c00fabc39c
  | 0, 11 => 0xffffffffabff9cfffff9c0ff010808a3e94f00fc00fffc3fcff4c3e0
  | 0, 12 => 0xfdec000fffffff0de3c00fabc39cffffd08fffc39cfdefef7fffffff
  | 0, 13 => 0xfabc108fdefc0005400630003c63fabc39c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 109 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 109 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 109 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 109 then wireAt i else 0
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
  | 4 => 10
  | 5 => 176
  | 6 => 208
  | 7 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd25831f4857cca2f7858e33c73f3d924707ef9ab68d2255b4d0268033cfb1f0f2a68840c230c78d2
  | 5, 0 => 0x50b01b5950a428ad4ee082824c5d22124bd3dee14b6ba3094a680053480e07c247f817fa47642cf345773634448338814231847d3f9a6a393e6c27083e4624383d20050d3cd664313c3457d83b7902e13aacdd54390146ef343037f5325587ae3217f7b03022aab127f4980827b801ee27a9260b25dff1a223e0024c23ac06d52352f7d622b25769226e183f2254cbd521821e132180509a2106a6d91fde185d1f3d77f01ee0c0671ec068cf1a5b5eb716e67f3e14aae80714a9551b11927a6110f49e4710f1d9f4109eab7a0f60a4d10e242cbb0e1cb8e90c8ccfdc0c6c00250afb9ab909b7aed10917f063089ae142080fd4eb0786bb4006fb43220642cf58
  | 5, 1 => 0xbc1b317dbaf06e4dbad3905db1913521b0e96bdcb0de8765af4377c3aed68da0abce984aab56b055a824ae4fa5e2e6eba46c1a029ee8d345992d3a149685af1d96013c2a92bd2f6c8d2949888a2849c8885206a2864426f9826a125a81b750a67fe9b5387f47ebde7e7337d27dff89157c0696927b64a89e7af1d1cd7a36fdbb77a18c7a76c21e42742cad0170b27d536b693e6168768046681c07a1678ad31164898cfa6411762e63d5f167638cc47f6325c8f96243048961039b11609c96b5601e2a465fb0e9805f932acd5ed873995aedabc05804153057830d645751e74e571f52dd56c63b885629b3f454d8108b53d20a0353458c9a512c1e6d50f30c7e
  | 5, 2 => 0xff541501ff419536fd536a39fc6543ccfc6186b5fbc0e648faeab9ccf96e662cf93b1d44f75bdc30f683c839f4995834f4679f0ff4545574f3e6fcb7f369ed96f0df75fbee1ca843ed66e41ceaf0c5dae79e3ee7e771acb6e65ea7fde5b5b80ee59b5ebbe40a2998e30ca29ee2c63db0e17ca09de085f5a2df97c325df20a3d3dcab91a3dadc5238d9f00b22d9c7a2bed818a8f8d68de46bd3b39ee0d2764d4dd1707197d14c2529d03ebf67cfc314dbcc7ec2d7c9d9e863c02c59b9bd24aec9
  | 6, 0 => 0x5996289b57227ddb568436f956438df555bbd1f4551d18f75496adee53a251f44f3d47dc4e181c254bc8686349a9e3904973cb5a47cf14f844a985df446534ef40c6c3393d22f5d73cdfb9a43c61b92138ecd9a837b848e4379e153f36a95e29362910ed342935c632cbe8e731d366d83135faf82e91394b2b4844bd2acabcd62aa13bac2932dee3284bd6bb27170f2326930a922182bb761c0f70781b3fc826183709d6180b7bd41760dd5a1570480013e4127213d1ffbe13a671bc1379cf5c12c3ee3b128b312f1249c6e8110375451085cab8105d2045103192430fe011240fa80a5c066ea6de05c2aad8046f0bf603de45710211824901e5f44700804d26
  | 6, 1 => 0x990c6155970843d39553dd5094a79c2991ef7f17917273a58ffb421a8fd40b788f3cef368f1cbef18d8b89ce8c5f2bff8c479de68c44f85a8bf2a1508b2f61f28a68fb878a5d2de1869f6fdc863cd9078603f16f84f7d11f828f11f681ac4a31811e803b8092c707802b286e7fbddc4a7fb17ead7dc654b37d1de78e7cd87af279ebcb45790761c8788e3df5783eeb3e75a9ceb274e14ff7744373fa7325903172c2b7ec6fbbb0286f149ea96ed249926ec086196e98fec86e01e2966de3f2776ddf7d246d263ee76b56a6106b4ba6a06adaf0ae688ac3ec67e1c697663d2296659c91b364ee17b563a473315fd736de5f12804e5ed935a35cee039459a155e6
  | 6, 2 => 0xeff69d78edb8bde4ece08e9decb5009bec090fb3eb919360e9d907e1e81cb3e7e7e4b306e758b1cae6a16543e5b5b80ee55b1352e3e3d251e25e28a0e2286b91e114841cdd1e0fa6dbfaeb30d891550bd887ca38d54afb05d3461684d1707197d071de20cfc39190cc65f649ca88070fc8be71d0c635aae5c4a0223fc1d0a0cdbe98f3a0be5bc154bc5f6c20bb2ae187ba154586b8d0b775b842626ab710b62fb4d44326b14e5d99b024425faff00714af4f0081ae08dd4bab07f9e6aa4601dca912d827a82ef62ba6a2efcea5e2e6eba542467ea3c9ec13a32e1055a13b8999a0dd3c66a0550c9a9e3895129d685ced9ceb4dcc9adf2fac997e9dea996aad23
  | 6, 3 => 0xff793b59ff3c613eff1c5b1cfd561c90fcc6ecd0fc045be0fb295814fab4a6aefa5cabccfa317b8ff8c743faf861e2b8f4ed033ff365db08f0ed9ce9f0447a19
  | 7, 0 => 0xf150752eede69525d1cd36f1bef1a836a5e2e6eb9661eed3963660d182092a6e7af1d1cd6e21827544608fe22932dee32659db28236d2b7b0893e0840322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42028003880000030803240e20064814400c92008021060900000000020301c4000000000502071001040e200030144000000000102051001040a2004000c400c90188000001080204802000010020241200801a020900240402002001c4004002880100201002104020020004400d11008012020900000c0101
  | 1 => 0x4080c4000010440192011003040e2000881c4000031040102011003040a20020804400c101880182011000000610100000006001004060864900244022000101c4010430480004051000000e10140004400c12008000005080848802000100c4000021040592641000004010008014400c13008001407100000c5101
  | 2 => 0x2044000042880000c9100001902000030440000600800000a1000018a20000200400000708034480200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4880e182840608080
  | 5, 0 => 0x42849203058f9e3c74e1b3460c97305cb152450992224078e1a3058a
  | 5, 1 => 0x4e016ac16acb2a52a058b3060f984e98f9200892800060b2148611a2
  | 5, 2 => 0x2678798245c4ac244d90c526090f302d8923e9800124252b060bd70c
  | 5, 3 => 0x6a6091224b148116c0c121aa1a16122d98b3eb09003048f9d2e8c921
  | 5, 4 => 0x30340323ef1dba4ee5c3744b15184a0148b58cd4961ad85b22460099
  | 5, 5 => 0x32258405ebc68c7eb493e2c615bd
  | 6, 0 => 0x3a746968cf8b2c830468d8b122188862242870a1122c361168274e92
  | 6, 1 => 0x3a4a1968258b4188621492c7cb0d8326444851cc412c60c162c60b41
  | 6, 2 => 0x1af8b0d2d18eac8304c1d5260b161a7620b305a1122458c161b20b0d
  | 6, 3 => 0x8c4a2492c58c448e749422460e9882f8b1689061127d10b423f2a10d
  | 6, 4 => 0x902e2983061f462458592010d6162d0549283105968908942247cc16
  | 6, 5 => 0x587468d30a638b9510e969109496307cb121b2a08d303631630b0fa9
  | 6, 6 => 0x884a2168308b0d2476544845a0c5
  | 7, 0 => 0x2c4891224489122458b162448912
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 3 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 22 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 22 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 165 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 165 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 153 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 153 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (33, 1), (2, 3), (2, 10), (2, 34), (19, 3), (40, 8), (41, 9), (27, 11), (16, 17), (16, 24), (19, 17), (49, 17), (18, 26), (18, 50), (56, 24), (27, 25), (57, 25), (27, 26), (32, 34), (33, 35), (51, 35), (40, 42), (41, 43), (59, 43), (48, 50), (51, 50), (56, 58), (59, 58)]
def r1sG : List Nat := [0, 0, 33, 2, 2, 2, 19, 40, 41, 27, 16, 16, 19, 49, 18, 18, 56, 27, 57, 27, 32, 33, 51, 40, 41, 59, 48, 51, 56, 59]
def r2sG : List Nat := [1, 8, 1, 3, 10, 34, 3, 8, 9, 11, 17, 24, 17, 17, 26, 50, 24, 25, 25, 26, 34, 35, 35, 42, 43, 43, 50, 50, 58, 58]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 49
  | 5 => 303
  | 6 => 208
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfa7d6e65f3d0012ce336cc89e0b3ff75e043d588d7c05570d5b565dcd215797bcee4d7fbc9fcd9d9c84ffa7dc42c764ab8ae0592b85f676cb0a41c3db0342442ad4b77f4a81b2ba7a11cdc1a9bfca3ad981016f79534fe519406b3a38656c94e82becb2d7dd2e6377007a4256fa56d696f55892a6af1358b5f52965e5c896bb25b3e2b1a5a49709255683ca94f93f8594c3694a74aeb92b24685e6a0424c3af233bb6f472f47b3be2cf1215a2c8d81c523cbeb191f819a0a125051050f8c3ba107320037
  | 5, 0 => 0x3e4e3f733d709a493d1d08663c9cdc5e39ad2d203804c3bb379f340136fa4f7035f56ada35ae4cb333a9b2a9338cdc5c329e8b6831a6c42531086a742f54ba462ed6b0932db525152d57eb102c4756df2b49df1829ba930f29036ed628dd58ee2834717e2762237c25ace166255e59782500938e24e8c20422396a892078eecd1be0fe1c192b55281878fb9b15d2c020158675921496e27b13ce8bb213b8406912aa598711baa60d118e5d3d114fb1eb0fdc1fe00ec24c770d4100500d211e790c78b82e0c59bdf90bb75ff10a213a2409b3117e09a2140a07b8aba607a910090739858c05bb7c0805a73e8d053ff4f802d7667a02b6be6902674e41023176c5
  | 5, 1 => 0x7b82994a7a7a9f8c7a238b6579f8f8eb78a3b3ab789a77847788de6776ade56076ac53f075c1ae4b7532675f74ed7689736d5709726ee21671addf6070b5cffc704288986ecc44b66e7577b76dd88cd36dd3b6446d0a4dd96bfedd6d6b80ad7a6b296d666a5d5bd868e515a665d5e21b6587b1f4646cdcb0643cafff6349de9962d23bd961d7a7e65ffd09795f6f19685ee924b45e3129865cca211e5b794efd5a8a9c4d5864abc3573cfb2e5638fbf3560dd1c25573caa254d1932853a54344522708744f4e51d14ee71cfd4e678a744de777ad4c5b2bd94c1250dc4b80b7674a526bcd467d0f2c43a7a7e942c4259441f2b24a41b5917140eee42f409155b5
  | 5, 2 => 0xae8bad07ae861b9ead891cd1ac95cda9ab4b065ba9a95316a96f1a36a7d46140a6a9f408a5a91367a3a17829a2011058a1eb4ba3a17edefaa07b4c549fe9a6e79fa7e69b9ecadd549dd476c09dcfa0319d892c919d8118699b22d6049a9713e89a84959d982e03399681c3b1967b719a9653187f95dfbc9394b85f89946bd66d9406b3a39373003292949db791715b7690a62f5c8f08ccf88ee50ea18ea71d378e9e9b018d5b6e428cbcebaf8abe7be98a6d2ada8958c17288a6a677881bd95c88097840860129d885ccaa0184e5d0f2844252d8841845538363d7d48350325180e7a3d380d624957fb0b2837daeae6a7cccb8c47c1c17347bf4df697bbb8700
  | 5, 3 => 0xdce6b5e4dc0d00b1dae24f48d9ecd8eed95b2205d91be07fd88c9257d88aa6dfd71e9f47d60bc787d542beb4d5379bccd4962a07d25e1dc5d1ff22dfd1bf08dbd0cc87dfcf1d69f9ce3ea273cdbce5a4ccc2bc33cc334545cbde72e2ca6bb9e6ca2ef6d2c7c64d91c6d0d737c69c9541c68a05b6c6681df5c56ea528c409d63bc4029d90c3ff8f77c3e75581c3e5d254c3599fc2c2ea0354c16c48f4c0a51e88bfc65702bf938d20bea30724bbc3b8cbbb3fa1acba6df967b894c06bb7e765a7b72ea906b64cacb1b5842af3b54dc0fab51a6e1cb40706ceb34c1c3eb33a1feab305a89eb0f07877b0eba1e8b0e38dc0b0c9d09db09d1a20b033f87aaff72a6b
  | 5, 4 => 0xffd729c2ff8948d5fedac6a6fda14dd9fbc799b6fac360dbfa29b269fa051cc2f945d06af923814bf86d28c7f59eef20f547ea35f508459ff4d6245ef4a4be17f42597fdf3f2451ff223f341f0415244efbb64c3ef9ada85ef5132ccef290268ef068329eed2c783edfbad0cecbb280bec6a3905ea8e91b8ea5b3edaea0025f7e97dba26e95a9ab9e865245fe82395fee7942bf0e778ff23e702f250e6fad97de5ba2c87e5729e56e53b066de504ed88e34df726e1a117cae0d8e75b
  | 6, 0 => 0x3efdfeb33dbfdf083cfbeaba3c55fb053983e33f38c9eb16371b54c136b68c023428d8c333a9b2a933765fcb31ca18e831a80ded2f4793972f46b81a2f3f7f6f2ed54d782e16c95f2c4877812c18e5692b0bc35a2aa5a5c72aa0cf3829dfe9032975b70c28402ab724076732235c0748205d02071f67255c1ef85bda1c311d641c2d5a561c2b91e01c2883c71b70da591afd6b9b1a7060ed19c88ee618da662217bf90de17a94e0315502880151cd5a21518b70314ecd21f13d1fcd7134e83c412edf1a31240e39610e5f5460fd568ce0e6d31dd0d4100500bb75ff10b95e683093102920911589f090c821008ebf7d207e169e406b4a1570657c98501b641ac
  | 6, 1 => 0x8bdf46858b8e71108aab8d5f8a06ed4981729c49810f99d2801570617f60166a7e891f7a7cf787ec7bb056417b1901bf7a238b65795292f678c15956775551be74c3f4f9734caeea71f5bb5270e4206c7010d4096d380ad06b7825c16b26dd0e69e39a5d696d0a1367047b95669ed06c643641ee641c84cb61422f3f60dbd0ff5ffd09795dd032dd5cf4d2525cc48cba5af908cd5a1c09195777458f54a8fd2553f5649553f08e0653de0391533c5b15519c681a51272aee5122545f50d3cc974ee5a14d4ddcc4a94b74362b4a5987c149ce25c849a5ccad480b13b747e10776467770444505fc7644c40fa4425b81264237c2cf41b5917141a37f503f647938
  | 6, 2 => 0xea01995be8c92918e63fe7e1e5f13f96e52f902fe3d75963e3671ea8e22964c1e0fe902ae021f484dd53badddd36efa1dd0d473ddceac13fdc502ae6dc3b20a1d83b7632d7f7b97cd6572792d0c36bd4cdef792acdeaa29bcc7e0956ca1aedeac9f14586c7dcca54c75c9e4cc59e75ecc1d8da44bf00110bbefa30b4bb78fa15b81bfaa1b6097297b3e83135b2273fe4b1857134b038cdb0af39fffdaea3e454ad57d0f0ab97bb5daa1a58f5a828d88ca60b8ae6a576a76fa3f04d9fa30e18f1a30732c0a2d8a1e6a15648f7a00ddc399d6962a09d1f6fec9ab47a21961dd61195eb042e93cbbcd992e607d591eb94d1903d756d8fff02ad8f5fb4df8f12cb98
  | 6, 3 => 0xffa8b84cfdd207b7fd1d9b12f7ca0fc7f637d331f61500dbf508459ff33df63bf1474e22f1098be0f06fbc94efef908cefa8af33eee77627ec490353ebaf3b12
  | 7, 0 => 0xe4fac21be292339ddf9b2bafdd329d31cf7e460ec093b47ebc640ccdbc5f363ebb341e12a967b5099d544d899374a8b290a66f0b89a9dbc07d6da2187d43f9b478f12a1a6ecbae43638b81de5bafac8c4638bc033d562263104786800d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050f0f05050f0fc0c0c0c0c0c0c0ca0a00000a0a000000000000f0a0f0af0f0f0f00000000f0a0f0a0f0a0f0aa0a02020a0a0202303030303030303
  | 0, 1 => 0xf000f000f000f00a0a0a0a0a0a0a0ab0b00000b0b0000b0b03030b0b030380800000808000000000000f0f0f0fc0c0c0c08080000f0f0f0f0f0a0f0a
  | 0, 2 => 0x5000f0a05000f0aa0f00050a0f0005f000f000f0a0f0a005000500050005f0f0f0f0c0c0c0cf0f00000f0f0000a0a0a0a05050505f0f000000000f0f
  | 0, 3 => 0xf0e0f0e0f0e0f0ec080c080c080c08c0c0c0c08080808f0f0f0f00050005f0e0f0e00000000c0c0c0c00000000f0e0f0e0f0a0f0af0a0f0a00000000
  | 0, 4 => 0xf0f0f0f0c080c08c0c0c0c0c0c0000f0f0f0f0f000f00c0c00000c0c00003030303000000009090909090909094040c0c04040c0cc0c0c0c0c080c08
  | 0, 5 => 0xf0f00000f0ff080f080f080f08f030f030f000f00f0f03030f0f0303505050505050505000000000050005c0c0c0c03030303c0c03030c0c0303
  | 0, 6 => 0xf0f0f0f0a0a0a0af0f0c0c0f0f0c0cf0f0f0f0f0c0f0cc0c0c0c0c000c000000c0c00000c0c5050505050005000050005000f000ff0f01010f0f0101
  | 0, 7 => 0xf0f0c0c0f0f0000303030303030f0fb0b0b0b0b0b0b0bf0f05050f0f0505f0f00000f0f0505f0a0f000f0a0f00f0f00000f0a0000f0f0f0f08080808
  | 0, 8 => 0xf0f0f000f000f000000000000f000ff0f0f0f0f080f08f0a00000f0a0000f0f00000a0a00000000e0e00000e0e0030003000f000ff000f0f0f000f00
  | 0, 9 => 0xc0c0c0c0d0d0d0de0e0e0e0e0e0e0ee0e0e0e0a0a0a0a808080808080808b0b0b0b0a0a0a0af0c0f0c0f000f00f0f0f0f0c0c0000f0f04040f0f0404
  | 0, 10 => 0xf0c0f0c0f080f08f0f00050f0f0005000030300000303007000700070007303030307070707a0a0a0a0a000a003030303030300000000f0a00000f0a
  | 0, 11 => 0xf0f0f0f0f0f0a0af020f020f020f02c0c04040c0c0404f0f0f0f0f0f00003030f0f03030f0ff0f00000f0f0303f0f00000c0c0000a0a0a0a00000000
  | 0, 12 => 0xe0e00000e0e0000f0f0f0f0a0a0000000000005050505404040404040404101010101010101f0a0f0a0f000f00f0f02020f0f0202c0c0c0c0c0c0808
  | 0, 13 => 0xe0e0c0c0e0e0c0cc0c000008080000a0a0f0f0a0a0a0a00000000303030300000000707070730300000303000000000000a0a0a0a0000f0f00000c0c
  | 0, 14 => 0xf0f0f0f0f0f0f00f0f00000f0000003030303020202020000a0a00000a0ac0c0c0c0c0c0c00f050f050f000f00f0f0f0f0f0a0f00f0f0a0a0f0f0a0a
  | 0, 15 => 0xf0f000000000000000000000000f0f202020202020202a0a0a0a0a0f0a0ff0f0f0a0f0f0f0af0f0c0c00000000f0f00000f0c0000f0f05050f0f0000
  | 1, 0 => 0xf0f0f0f0f0f0c0c00000000f0f0000e0e0e0e0c0c0c0c00000000c0c0c0c0000f0f00000a0af0f03030f0f0000c0c0c0c0c0c0f0ff0f0f0f03030303
  | 1, 1 => 0xf0f0c0c0c0c0c0c0000f0f00000000f0f0f0f0e0e0e0ef0f0e0e0f0f0e0e505050500000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x306161440206070a41506050a4030500144081306054120f06114030207004100f060e403020d00403020c0040803060b40205000a4030209054080306074030605044030201004
  | 4, 0, 1 => 0x31f1e05413021a05403021d05403060b1441c03060540803060541b020605403021a0b403060714403190605402060b0a406050a0440818060540605140a403020b004030206174
  | 4, 0, 2 => 0x806050a4120f290e40803050040302060c4030f280e42702060540302061640306160e408032005403022605425240e23408031d05403120f224030206214030616054030220054
  | 4, 0, 3 => 0x306052a4
  | 5, 0, 0 => 0x350312340e5130f1a0e055030f060e3352513060e2f50312060e325030f1d0e2f52513060e0550312060e315030f1d0e05503300f060e5130302060550f062b2f0a50f06052b0a503122e0e00503122d0e005032c0f2b005
  | 5, 0, 1 => 0x30f060e21503123a0e00508370306055122e060e0a5080339060e538120f1d0e50312060e2a52503062b2f537030f060b503360206055030f26240e5250306052b5000302060b4130f1a0e2f5030f240e0050812060e0a5
  | 5, 0, 2 => 0x302440e005080343060e5030f240e235123a060e0a5030f060e42525120e000a50312060e4150312060e0450340060e2f5033f0f240e50302180605503120f0e3e5031202063d5033c0f2b005033b0f060e503120f262b5
  | 5, 0, 3 => 0x490f1a240e5034a06240e512020e000a538120f0e005254906240e53c0f062b0a537033a060551312060e465030f260e2f503480f062b503120f1d0e5030f260e0550347120e0050306240e46513370f06055453812060e5
  | 5, 0, 4 => 0x30f4d0605503120f0e5150302060e505450312060e503120f4f0e503124a062b5120f4e4c0a5030f060c0e503120f4d4c525033c062b503120f4b00513124a060e50244060e0a5032c0f0e00525120e002350312062b465
  | 5, 0, 5 => 0x38120f1a0e5034a060e2f503120f260e5034a060e055080306240e5253812060e50356060e145030f240e5552503124e4c5030f0e003350312060e54503120f0e53503060e2f465080312065252c0f060e0a503060e05465
  | 5, 0, 6 => 0x35a0f060e5251359060e537120f1d585080312064c5080312062b50f240e000a5031257060e50f060e330a5251312340e50344060e1451215060e0a5250334240e503120e00145033c0f0e005081312060e525032c060e5
  | 5, 0, 7 => 0x2503240e0050302061e05537030f060552503060e33512060e140a55c0302060553c0f060e0a5031f0206055032c02060e503024e0605503480f060e5030f0e5b00513590f1a0e5030f0e010050312023d00508250306055
  | 5, 0, 8 => 0xf060e5b0a525033c060e50312020664503120f4c635081218060e5080302060550312620e0050803060e2f50803060e0552513120e00503610f0e00503120f600e55f030f0605503125e0e005120f2b000a5030f065d2b5
  | 5, 0, 9 => 0x80306054120f1d0e0a5120f06586550f0e002f0a50312571d0e50f0e05000a50302240e005080312060552506240e0a50302060e33549120f1a0e5030f090e0552503122b005031219060e512060e0a045254912060e5
  | 5, 0, 10 => 0x121b02060e537030f1d0550312024c0050312022b0052512062b0a525030e05005030f1a0e5b50f06050a695030f0d0e005030f0c0e0052503060e5b537120f5800503590f0e005030f060e685030f670e00566030206055
  | 5, 0, 11 => 0x30206050a51c0312060e5030f0e07005030f1d6e0e5120f1a0e6c5030f066d2f5590f060e0a50f67060e0a52512060e6c503020605005120f060e6b50206240e0a52503121d0e52c0f0e000a5032c0f0e6a525030e002f5
  | 5, 0, 12 => 0x3120f090e5250367060e5032c0f062b50312021d0e503021a240e503430f1d0e503020e002f5250312200e525060e2f0a51202064c0a51202062b0a503020e0500503700f0500525060e050a503026f0605525032c0e005
  | 5, 0, 13 => 0x3020500402060e050a5250312730e5700f06050a5032c020e005030f060565503121f1e0e50f060e070a5120f260e0a5032c0f240e503120205005031272062b5030f065d0e51312021a0e57103060e055250359060e5
  | 5, 0, 14 => 0x770376060e52503060e075250312260e5030f242b00503120e00465030f062b3350302061a0550306240e1450312062b325030f0e0b00537030f05005031202200e503120f0e75502060e2f0a5030f0e007450312021a4c5
  | 5, 0, 15 => 0x37b020605503430f0e0050f060e0b0a5370f06050a50312064c145360f240e0a503124a0e0050f060e740a5000206050a4037a0f240e5250379060e503780f062b5035602060e5250370060550803121d0e5120206050a5
  | 5, 1, 0 => 0x80120f0e2357f0f060e7e52503060e0b52537030605508371206585250336240e503120f3d7d52503060e7450312067c0e5251306240e5250339060e5030f1d240e5710312060e5080312200e5031202260e50f06242b0a5
  | 5, 1, 1 => 0x251312062b503120f1d2b5030f1a242b5030f2b002f503120f810e5030f052b00503020605145250306242b5430f060e0a5271202060e503060e142f5030f1a0e0b5033a0e0500503060e0514513120f1d0e5130f1a240e5
  | 5, 1, 2 => 0x3a060e050a500030605144080344060e5250343060e537030206055030f060e835031206051450803120e00513120f1a2b55c7f0f260e537030f060750003020607403820f0e005032c0f060e55c7f0f0e005
  | 6, 0, 0 => 0x3120f85060e6250312060e526030f060e0500603120f060e6c6120f060e0a84600030f240e00500030f060e33525130312060e636120f060e0a603120f0e4c00603120f0e2b006031202060e14603120f240e00603120f062b0a603120f060e33625370312060e6
  | 6, 0, 1 => 0x120f060e4c0a60003120f2b005120f060e2b0a6030f6f060e056120f06240e0a613120f061a0e6030f060e050a6000312060e14500033c0f060e525033612060e603120f061d0e6030f061a240e637031202060e6120f060e0a8663703430f060e6030f060e002f6
  | 6, 0, 2 => 0x250306240e503120f1a240e603120f0e002f66603120f060e603361202060e6250312060e4c6250312060e2b603120f0e0500625031206240e600030f060e5b503120f061a2b6032c0f060e006000f06240e0a58703120f060e613031202060e6030f060e2f0a6
  | 6, 0, 3 => 0x3120218060e600250312062b5120f060e050a6032c120f0e006030f061a0e2f60013120f1a0e5030f061a0e05600031262060e500251312060e50003120f1d0e500030f1a240e508370312060e600030f0e002f500120f062b0a503120f1a0e4c600030f0e05005
  | 6, 0, 4 => 0x13030f06240e6250312060e2f6250312060e0561337120f060e60037120f065850003590f060e500030f67060e503120f6f060e6030f4e67060e637030f06240e6000f060e2f0a5000f060e050a500030206240e500032c0f0e00503120f06260e6120f060e2f0a6
  | 6, 0, 5 => 0x3120f260e51303120f062b65c03120f0e006250312060e46603360f06240e603120f4e0e006033f120f060e68003120f060e63703120f064c63703120f062b603120f062b886002503060e2f503120f060e7e600031202064c500031202062b5002503060e055
  | 6, 0, 6 => 0x3703120f0605613030f060e2f6000312020605513030f060e0565c120f060e0a6120f4e060e0a603120f4d060e60389120f060e60336120f062b637030f060e2f637030f060e056000302060e2f5000302060e0550003700f060555c03120f260e600030f060e075
  | 6, 0, 7 => 0x3124a060e503120f060e55625031276060e608250312060e603120f0e007d600030f06242b5000312060e46503360f060e2f65c250312060e603360f060e0562503124e060e600030f060e0b50037030f060550003360f240e500030f060e7450000030206054
  | 6, 0, 8 => 0x8a03120f060e649030f06240e68003120f0e00600033a060e05508031202060e6120f060e000a677250312060e65f03120f060e625031206340e6031202061e0e603120f0e000a65c031202060e603120f063d0e603121f02060e60003430f060e50312024e060e6
  | 6, 0, 9 => 0x3703120f1d0e60003122e060e5120f060e0a69635250312060e603120f062b64603120f1a0e006038c120f060e603120f060e84600080312060e5250312060e00603120f0e00236005c7f0f060e503120f060e63600030f062b2f5030f060e2f8b600030f06052b5
  | 6, 0, 10 => 0x33c0f062b51303590f060e603120f0e580065c03120f062b603120f4e064c603120f4e062b60003123a060e50370120f0e006002503120e005031202060e0a63803120f060e603127f0f0e0065c030f06240e6030f4e06240e6031202060e00600120f0e000a5
  | 6, 0, 11 => 0x1303120f0e00603120f0e006a65c030f060e2f600034712060e5031202061a0e65c030f060e056030f4e060e2f600030244060e5030f4e060e0563703120f0e006000312020e00570120f060e0a6002512060e0a503120f3d0e006030f060e2f33603120f060e656
  | 6, 0, 12 => 0x66030f060e05603120f062b00613120f060e0a6030f06240e0a6037b1202060e60336120f0e00600032c0f060e537120f060e0a64903120f060e603120f060e646001202060e0a50038120f060e5032c120f060e6030f06240e0060003120f4e4c525037012060e6
  | 7, 0, 0 => 0x3120f06240e60336120f060e61303120f060e63703120f060e600031202060e503120f060e5860370120f060e600250312060e503127f0f060e600120f060e0a503120f061a0e60003120f0e00503120f060e0a603120f060e0065c03120f060e603120f4e060e6
  | 7, 0, 1 => 0x30f060e2f500030f060e05503120f060e2f603120f060e0560003120f062b500030f06240e503120f060e4c603120f060e2b6
  | 8, 0, 0 => 0x3120f060e5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x56c736fea4ad278a938c90000a1240ffd48613bef33c4adb8cd115b52d87
  | 0, 1 => 0xce3c0e02b6e3344f93cf903fff3fc7a928490000ade7ba9284903fff33c4
  | 0, 2 => 0x46840612e5efe7bce3c4f00410cc3bffffcff3e4ffe40ad93b4ffe45203b
  | 0, 3 => 0xefbfcff2a4a1240a9284903ff5edbfef948612a400000efbccf13be52184
  | 0, 4 => 0xfffccf12a4ad240fffc8e12a4ad24056d48613edb1ec3000300e2a4a1240
  | 0, 5 => 0x6c006ffbcf13c0defc8e13fffffc7524732ec000cc3ba900300ebfad3c7
  | 0, 6 => 0xfffccf13e4ffe78ffffcff2a4a0200000000e14910080104371efedffec3
  | 0, 7 => 0xf93ff9015b52dbffffcff1fedffefbf93ff9efbcf33c0f93cc903fff33c4
  | 0, 8 => 0xff3c8e00000dc7bfffccf13a4f3240f93cc900120013c10c3f1ff3bf0384
  | 0, 9 => 0xa92b79eeb6ef37cadb8cd12a4a1240fffccf13bcf0380ffffcf13e4ffe78
  | 0, 10 => 0xef3c4f03e5ffe7b06c0061c430ec3f56d7b6feb6e230456d4b6101a00184
  | 0, 11 => 0xffffff133af2384a92b49e3fffffc456d4b6ffe4ffe43f93fc902b642104
  | 0, 12 => 0xa93bc903fff33c4000330ec000c0385244320fbef2384fdbffd12a4ad240
  | 0, 13 => 0xa93bc9e2a4a1240aff8cf100000c03000330ed4052c00002849001b001bc
  | 0, 14 => 0xffffff13e4f220056d486101200104a92b490379f0380fffccf13f6fff44
  | 0, 15 => 0xf9148000000003b04908412b6eff7fffbfff13e452000f93fc903edffec0
  | 1, 0 => 0xfffffff000ade40adbbcdf000ad27806c00613fffffc4a92b49efff52d87
  | 1, 1 => 0x3e4ff27806c00613ffff3fcfdbffdf14910080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe72fffff8c2780018d00000f7fdfffc200833ef7fdf0018d4140073d87
  | 0, 1 => 0xce3d2e48366374d001cf0000073d870000000000f7fdfffc20083fffffff
  | 0, 2 => 0xcfa52f7cc16b420ce3dff7cc108020ffe309e3c0ffc000da5224bc0083df
  | 0, 3 => 0xffffffff3e84258ffc209a3ff08020ffc20083ff08020ffffffff3e00000
  | 0, 4 => 0xffe309e3ff8c020ffff2ecbc08c000000000003610acaffe309e3ff8c278
  | 0, 5 => 0xfc00fff3ef4bdace3d2e4bc0ffd87f26722c80000000ffdef69fc08c187
  | 0, 6 => 0xffdaddb7ffffe78ffff2febff8c2300fc009e3c99c8b23042d1b7c0ffc82
  | 0, 7 => 0xfffff0800073fdf0d9cff3fc9ffcb2f03ff24b38f7f92f03ff003ff08268
  | 0, 8 => 0xfe3f2e48000344dffff2feb00f7c00f01ad0003f0037d0000d1373ff4bb2
  | 0, 9 => 0xffe72bebffef77dffdaddb436002480d98dd37fffcbb2ffe30083c9ffc30
  | 0, 10 => 0xffff2febc1ffc200000061cc10b425003df65c3660300001cf0003e003df
  | 0, 11 => 0xfffffdb738f7f97f26300c3ffffc200fdcffffc0ffd87f02300003600000
  | 0, 12 => 0xf03bd003ff6b4200025224bc98c0300004220b3ef4b92f03ff417ff8c268
  | 0, 13 => 0xfffbd9e3c0080000fd8ddb40073d87003df65c0073c000018dd343f00278
  | 0, 14 => 0xfffffecbc0fc8000018d414360034dffe308c3f9fcbb2fffffecbf6fff4d
  | 0, 15 => 0xf002000000003df0018d414366374dffbfff7fff08020f03f2003c9ffc20
  | 1, 0 => 0xfffff9e000f7c00ffe309e000842580fc00db7c0ffc00ffe30fffff7bda7
  | 1, 1 => 0x3ff8c2780fc00083ffef77dfffffdf7c908020
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 141 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 141 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 141 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 141 then wireAt i else 0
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
  | 4 => 14
  | 5 => 263
  | 6 => 253
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff8948d5f6572f45e29a67ecded3d635d71e9f47c4029d90ba84b465b7a67343a614ae91775551be671450c561562777102afef60fdc1fe0
  | 5, 0 => 0x4723da8345ba8d1f458c22a644349e3340bcb1ae4085bbec3def1dab3d8a7e9e3b94e7133af292933acdc65f39ce784a393d3eaa3894aa5b38803de0327020ef32145ac02e41d05d2a3a5d1529cce6dd28402ab727882bf8271f8c4f271ab5c026a86377266c515825c196442551b650251f9d7a24b6fdd124b2274223870f16230ab1c321f6dcda21982d672157b6531fc687291f25662d1e57799b1e00ff0c1d5df8ab1b25cea619e3579417cbe56317bf90de170f2802166a718615c7fb3812a67e2d11713968115190701145c8b11103c33010848eec0f0260ba0caeed630a7c89740a465ee50a21b2010886f90b03211e5b02b87eb202b3a82302743702
  | 5, 1 => 0x8f5284d98ef468288dda91ff8dc8e47a8cf9eeaa8c01d3f88999457a8928a02e88d5920587ee7bba866d038785c3ef4d7f24ddea7f17b7687e49a33f7e0f5d1a7d43f9b47b67e0d578c159567804588c775551be7719ca28768557eb7625c621735915f87201151571939edd718251106eecf4856ecbae436e5a87dc6ded11a469af20d468a4bde0679ac65b667e7f5464ecc989646e8468643641ee640c727f62843b0b6089c18d5f82a40b5f53c9ff5f26cc2d5ec293d35cdbcc015bafac8c5b42a7935a4cfabb59df8483585fa45857e81b3157a9373751272aee4fdb9a334dd749cb4c9fa6d14c7765ce4c170be74a10b81449a5ccad480b13b747ee1cb3
  | 5, 2 => 0xc6d5942dc5e7f1edc46d05afc437d1f1c3fa3775c3cf2b97c3c715fac37f636fc378b108c2e197adc24164b4c1890163c093b47ebfd8d636bf4bf194bd3dcbf3bc8877fabc0ddd38bbe9a0f7badb6f9fb9811279b9607f29b81f3f3db80fbec2b5bb3732b5a6d0e1b587e454b3b99276b1591820b15103f8b0e096f2b06b75e0b0534596ae3b9192ad57d0f0aa51af40a9e43908a70b8410a66d24eaa33e7db9a2aa20a4a2a54a15a2766ab7a26e8690a1b7f8c5a180e450a1366c63a12646a2a022b85da00ddc399e6558579e3d16699dda571799d115679975d77499639f2f98b1c47e97b1984c9782935a967fd98b93501530933fad5490a66f0b8f5fb4df
  | 5, 3 => 0xfb5f798cfaf6a147fad2dddffa6567a7f90edd25f8d513adf7327156f441985df1fcccc4f1e317ebf1d1601cf1c9c3bbf03f58b4efef908ceebdb5b1ececff89eba8940eeaec3cf1e8bc100be89edf8ee847dfc6e6365110e62e0954e5cff3aee4fac21be4c1ab10e2ed5588e292339de27fdf50e27845f8e266222de20e8e02e1441b1ee0ff092fdfdebdeade0c5c57dd97ab8bdba1b3fada917609d9564b76d85a42ffd83b7632d7798dcbd642a772d6146af8d3226381d2ded1a8d25132a4d1a92454d070b1cdcf7e460ecf4b6945cd363325cc930956cbdfaa51cbd96cc3cbb75136cb723419cb49dafecaad909aca2b79edca1c9840c9af2208c7790d20
  | 5, 4 => 0xff8a7c76ff4efec5fd4cf349fd2a8648fcbd1010fc350feefb64177f
  | 6, 0 => 0x3d45a29b3ce606333cd82c633b3b2f843aeb8cb53a9ef4f8396d0f6e385ec8e5378eeb7936af15f834c5507734996d143483af6e3416765830d9886e3060454f305ed37a2f0c0d762efef5dc2da41d8f2d2ec19c2cc19fda2c72e1272bb463682b7939922b11d46e2a827dde293946c128a459e9287aadd2274abf1725991dde24bd8a78249d61082476f5f622e0944b214ab403213b33881f65d2121e44300c1cde1e181bc5544f19c45e54175bcfd6170178b315ba0beb15a12d8a15862d3b12a67e2d125ffa721036f8d60fa2f1830f0260ba0e7b5f980e5af45c0e310d2b0bbb60490b4dea1106a72c5f0620e99a0447e24703eea65d02ba013b029e0a34
  | 6, 1 => 0x67821226670c46a464a3b826640fd9c6636b1eaa61acb038613f3a005fa23d215f90f1ee5f5742815f4ab62b5f4421ba5edd3ff35ed6ab825ebcee5f5e63dae35e119dbf5d6d0d235d39aea35d0e41fb5d06a59a5b7c3a9358f63c6558550ce0563736fb545ec2f5541ee3ac53660379523241d6518fca9750fd74fb501b71054fe008f64ee98b7b4db527d74db2e2874d0b67864c80fcfd4c2eb4744bc13e3c4b7aca9c4aa2d9084a25c1144a002b7b495a244b494e4b3549493e3648d48d6a47979cfd4638bc034446364143e5a6ea4370c8e142ab7d4b42ab3da942a53907417c960d4042af2b3e7591563e70bac73e081b1e3e03448f3de9876c3d562263
  | 6, 2 => 0xbb2aee5ab960281ab8ac1506b5238496b47a54fdb32afe92b2dd30a4b15e0708b112bc66b0a5462eb0895a51ac2d6267a62f7472a5a38837a5240f61a4a5e337a3954a7ca2c94220a2965c22a01711039f150c9a9dae82859d513c9f9d42d0d79c1bdd469aae45cd93621e3d92cc13e3925c6e2e92590b099257979f912c7f73907948c58ff3dfb08fef09218feb42498f97c61e8f8041d08ef468288ec3f0f58be91fc38a001e7389809145895ee1208902944a883e11d28715e09a8114018c7f95e64c7eb9f2877cdff2217bd558587bb003667b0a16d17753fbaf7738fc96766ca3b675b96b537493c4e073f2fc8a7361c2ea6df560916df08a0268420393
  | 6, 3 => 0xff7f26a1ff11b069fd61eb87fc9147a8fb02aea3fab971d8fa95386bfa4cc9e4f7eb74baf55d50b7f0dd32ccf0dc2aa3ef6113a7ea138bede9732949e7ec2142e732c314e5c2d51de59d0667e3a77b58e06867a9e0633eb1df9b2bafddc13115dcc9ce55da90f8f0d9ec5d2dd9518d6cd929f383d8ba77a3d7735298d6dc53aed57ca830d579ca03d50c53cbd471e80fd3d117a3d3113b85d2dbdfc6d2a3c54dd2502e8fd1cd1ad8d0b1d339ce7882d4ce10085dcdf7ec3ecc7c29d1cb4886e5c84a408cc6d05b76c51c6662c3c051f7c354cf67c1a9de74c0b515ecbffd4df6bf94ae4dbf8fd7bebf67a6ecbf414ff6bc5f363e
  | 7, 0 => 0xff8168a2ff13f26aebb17d13b5f0be629113e5437a230fa4771306257407ca1a6cb2dc4843cbfcf30f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x420050028801202010024406200688804000a03880082201002100e20009100400812008000002080000000040301c400910088000407100324c820001014400002004000403100000000020001c2010830480000000018000000042004400c12008010001100000c41024000c40080038800004088180000001
  | 1 => 0x620800008110000190200003244000020080000c5100001082000010440000600800008510000014200000184010a421000400a20082192400c130080210629002404120000098204c53108020860900310842000301440000304400244210021006200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x144000083001002040040
  | 5, 0 => 0x24b24000824e00d2090053092ca2490002000000001c0006
  | 5, 1 => 0x10c09400725300000000948301140024f00000c000140001
  | 5, 2 => 0x2000083d839714011300925359200000054024030c249241
  | 5, 3 => 0x81f01e00000968908024974920901239c00c45b00c01a640
  | 5, 4 => 0x1008a100c00e00025810024924e00d01230005224c004209
  | 5, 5 => 0x6800982417003970086001009c126624020c94c923443200
  | 5, 6 => 0x492c100d25f240249011509200444009a80a40009028009
  | 5, 7 => 0xb0000000c01f04004044c30901a0025806805c200026b
  | 5, 8 => 0x1350c7401ad
  | 6, 0 => 0x300d4920cd333a2bce20bce22c030020ec80c40c0c7c9bee
  | 6, 1 => 0xcc800039f02e7c002e7c021f2490097c8db3c0c24ccc0273
  | 6, 2 => 0x24924ebc9bae2ce02f00824038b2742c9bf324ed5f00002e
  | 6, 3 => 0xcef3b302f00002f2ce2c024800c009009200cf700021f02f
  | 6, 4 => 0xb800093327c9bc93af30024b30c01f00000c7c9e09000008
  | 6, 5 => 0x22e30930920ccf325f02ec482c9d00000033249300036009
  | 6, 6 => 0x3082c8bef24b38038030920830b30bb80b8cbee7f57ee39f
  | 6, 7 => 0x3801f237240e4cccb7cc2ccb8c3b92cc3afb8024b300
  | 7, 0 => 0x8208208208208208
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 4 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 49 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 49 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_288 : ∀ i, 288 ≤ i → i < 303 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 288 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 303 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 (range_split z5_192 z5_208))) (range_split (range_split z5_224 z5_240) (range_split z5_256 (range_split z5_272 z5_288)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 208 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (33, 1), (4, 5), (4, 12), (21, 5), (40, 8), (41, 9), (29, 13), (16, 17), (16, 24), (21, 17), (49, 17), (20, 28), (56, 24), (29, 25), (57, 25), (29, 28), (33, 37), (36, 37), (36, 44), (53, 37), (40, 44), (41, 45), (61, 45), (52, 60), (56, 60), (61, 60)]
def r1sG : List Nat := [0, 0, 33, 4, 4, 21, 40, 41, 29, 16, 16, 21, 49, 20, 56, 29, 57, 29, 33, 36, 36, 53, 40, 41, 61, 52, 56, 61]
def r2sG : List Nat := [1, 8, 1, 5, 12, 5, 8, 9, 13, 17, 24, 17, 17, 28, 24, 25, 25, 28, 37, 37, 44, 37, 44, 45, 45, 60, 60, 60]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 9
  | 5 => 57
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xce258382c6f9d113be6693beaa0568c55a7f75a3535f21b833a0bf79209cfc3b057eb756
  | 5, 0 => 0xffc93267fdda1512fd4e01b3f71871dff6b9c127f68c5e80f67f1223f62dadc8f5f2fec4f4bed769f432c40ae4509285e0457f2ccd763e3bbfcd2f2fb5d9203ba4dc200492a54065920be0a9904ba5ef8ed0f6788d6b1da88b84ec7a8b4a3d768aeb8cbe89a3bf4e892b520488f0a30076b882507430f06f6b9766d06b0b537161c1332d5cad112c5829674156aa287846cfb62345a0ae9d4294d34c41b06599406737c33d0b225c34871b0930fbdb2925a9ce3521bc99d51ef1044d18b992351893965f16d8fd21149baa760f6bc1ad0d5c65d20724355605b1ee880182928b0003e16b
  | 6, 0 => 0xed0bf776e3c1d732e335c3d3e054aec2dda09adccc9e836fc50133acb9bca21da323d1d6938a29817f4ea5b8788d0285782e51cd77f3a2c97633680f6921a5eb66c80b75390efd9136487f011944d73e
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccd111333311113333cc88cc88cc88cc8b322332200000000cccccccc000000030303030303030308888000088880000011001100110011
  | 0, 1 => 0xc080c080c080c083300330033003300c0c00000c0c000022222222222222220c0c0c0c000000003030303030303038080000080800003333333330303030
  | 0, 2 => 0xcc880000cc8800030303030303000000000c0c00000c0c3333030333330303cccc4444cccc4445111111111111111cccc0000cccc0003333222233332222
  | 0, 3 => 0xcccc0000c0c000032323232323232328080808080808083333333320202020ccccc0c0ccccc0c3030303020202020c8c80000c8c80000000000003030303
  | 0, 4 => 0xcccccccc88888888303333303033333ccccccccc0c00000000333300003333000088880000888b333000022220000cc80cc80cc80cc83322330033223300
  | 0, 5 => 0x3333333333330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc53c1438d30b40c504a40c50894205081414204740c5086414408140c20404
  | 5, 0, 0 => 0xd108c015c44e08c50d114205436ce34c50d139a314339908c544e08c614315708c50d1396314338231550d438231434ce092520e08c05434453cc50d0382054e08c0475
  | 5, 0, 1 => 0xd1142754e08d30750c508d314338232350e2382314338205250ce301294344e48a521f382315114408c50ce08c254346108c50d180231437ce08c50d139e75400c50814
  | 5, 0, 2 => 0xce08d494338d30a544e30a2d4338230650e008c0543382326594e08d316544e08c520e08c914844508c520e08d31434ce08c50d438c294e08c90750c508c91511423075
  | 5, 0, 3 => 0x31423015211382494844e30a50ce092915138248750ce30a9143445092544e30a1d4344530a5
  | 6, 0, 0 => 0xd1382301620344e08c60db44e08c6a0344e08c60d138231260d138230a600844e08c50033823245011382307500344508c500338234c50d138232460d138234c60d044e08c60d138231d69c344e08c6
  | 6, 0, 1 => 0x3382301500344e092500344e30a50d139e08c6
  | 7, 0, 0 => 0x344e08c5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2af3b6dc66dfde7d9e4de550c4ffd50c4b3aa9389239920218261b
  | 0, 1 => 0x9228920dc3c1c0b22a9209a799a44c550c44c556c79228920ffff9fc
  | 0, 2 => 0xd23d920b3aa9200180018fe7ffe7f7bff7b658665bf23ff20fa7ffa4
  | 0, 3 => 0xf23f920bbfb9bc9228920fffd9e4f3bff38b3a8920b23b9200000603
  | 0, 4 => 0xfffd9e44dd56dfffff9e40dc00df0840084f23d920de3c9e0de3d9e0
  | 0, 5 => 0xfffffe4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffffe65fffffffffffc0000ffc0000ffe21380019a000000000
  | 0, 1 => 0xffe2138fd3e5d2e0220001ad9bad0000000001dec70000000ffe2138
  | 0, 2 => 0xe03fe00ffe20001fc0138e03fec7e53fe52e526452e03fe00fafffad
  | 0, 3 => 0xe022000fffbbbd1ac0128ffc0128fffff38ffc0128e03ba00001dec7
  | 0, 4 => 0xffd9bad1fddfffffe20001fc01ff1ac01ade019a00fffe5fafd3ffd2
  | 0, 5 => 0xffffe00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
  | 4 => 2
  | 5 => 17
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd179e674406737c3
  | 5, 0 => 0xf802be2cb8c06905af7648c1aeea356295d93b74848fb5f97b74785070d14beb6a00ee966651368a653667d859e07bb94b0317474441741443e2c35c41e7d99e1464aace
  | 6, 0 => 0xe8865fd0d3b21256c7ac3e4dc57e2f84c2be4c71c2a4578bb479dde18cff9f0a6888f6dc653667d8433ec29130ead9672f8f293226460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61010000100000c51010a1010e1018410102101c410080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0x298717778765432
  | 6, 0 => 0x888787888878887
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 8 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 := S_61.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (33, 1), (2, 3), (2, 10), (2, 34), (19, 3), (4, 5), (4, 12), (21, 5), (6, 7), (6, 14), (6, 38), (23, 7), (40, 8), (41, 9), (27, 11), (29, 13), (31, 15), (16, 17), (16, 24), (19, 17), (21, 17), (49, 17), (18, 26), (18, 50), (20, 28), (22, 30), (22, 54), (56, 24), (27, 25), (29, 25), (57, 25), (27, 26), (29, 28), (31, 30), (32, 34), (33, 35), (33, 37), (51, 35), (36, 37), (36, 38), (36, 44), (53, 37), (55, 39), (40, 42), (40, 44), (41, 43), (41, 45), (59, 43), (61, 45), (63, 47), (48, 50), (51, 50), (52, 54), (52, 60), (55, 54), (56, 58), (56, 60), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 0, 33, 2, 2, 2, 19, 4, 4, 21, 6, 6, 6, 23, 40, 41, 27, 29, 31, 16, 16, 19, 21, 49, 18, 18, 20, 22, 22, 56, 27, 29, 57, 27, 29, 31, 32, 33, 33, 51, 36, 36, 36, 53, 55, 40, 40, 41, 41, 59, 61, 63, 48, 51, 52, 52, 55, 56, 56, 59, 61, 63]
def r2sG : List Nat := [1, 8, 1, 3, 10, 34, 3, 5, 12, 5, 7, 14, 38, 7, 8, 9, 11, 13, 15, 17, 24, 17, 17, 17, 26, 50, 28, 30, 54, 24, 25, 25, 25, 26, 28, 30, 34, 35, 37, 35, 37, 38, 44, 37, 39, 42, 44, 43, 45, 43, 45, 47, 50, 50, 54, 60, 54, 58, 60, 58, 60, 62]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 23
  | 5 => 305
  | 6 => 1286
  | 7 => 1204
  | 8 => 271
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf07a79ceefb76bccedbacd1cbec0d352b2f55f44ac91025b961c1a73825dcf8a816823506977edee567168294aaa810f43dfb7fb4085959737c3cda0359a46d327e7344e1d3f31bb178d5c0e11bbba441065fa5d0fab81b10843f878
  | 5, 0 => 0x3a278c683a132bf9388318d73847c5b23641126c3588ad36356a836a3564137e34770eb1346e9bba32eb7ddc32c8973f31ee33ff3124687b302287dc2f5fad232d2a94d82cd4f46c2c7fac1d2bcfef962a8f0ea127978ec02734ec3d26f05861253247e6214376c620f0c2a81fd9e0871f7ebb6e1f08c0fb1e7324461e41fb951e267cd81ded34741cd6c6901c499d791ab2bad81a9aa82c19f4d97f199f6918192f672618b7b58716f2fa2f11eee8f51121741e10f86d900e968af40c08bb320b6d18e00b47c24509feaf2309f261d4098c73d80938be23087e870906ecddef0658fb0b05f731b504943fb304911c6f0445c24803ee8861035e9c250151c3ac
  | 5, 1 => 0x7073e9316fe0d0926ea35b936e96abed6d047b0f6cba4cf36c36f8d86c2d03c16bf5116b6b8ea82c6aa3614d6a6848696a204bbc6861408c68506c4466eb781f6403262861a03d60609a7f3a5f4d48575f318f6b5e152eb55da2ff595c544d235c091b845b7587575b60d86a590df756554363115310f52553072e3752d0b2ba5176d0a3514272df510bf76250fd657750f623f550ec3d0250655e434f8cd8b24d468e954d21f3d54c885a5d49ad752749804c2348aa49d84839fa1a482d407f47ea646147e8b9cf47da8c6146e0c84d46bf0c99466885274526949743d3a4c5434fe1b742f4940542da08e4421987c44210b28840947d613f7966e43b773f1b
  | 5, 2 => 0xa3310869a2623e05a2012525a169a8d1a0aaefa09fa6980b9cc100429c2ee0e69c1c6a739ae907da99bd0b2a99a4d846990ac9a397cd13609600b85695fa7fae944f13d6940f181d934059019229c8ad918d2b069158820e9109a7ea90d1103a907ba2c58f4176b68e24dd088e0eea5c8d7a4af48d3943c08c4a2f048c38b6fc8b8874638b6165a38a20e845888a0719871fef78841e5ec6840f7ed882f2e53d81e0f62581d6848780c745e180b53f858040a1a67ef0842d7ea37ca47e03baf07d4921c57d31756a7ccb71197cbb7af77c8fdbd57c5502237af6bf9f79fcaa7b786d8b1477bade637719bcf17624659a740f0698740bbd8e73a6c3b870e349a7
  | 5, 3 => 0xd46a23c2d3d746a3d3ccd505d3778ec5d371ae7fd2f5c72cd2839d5ecf8c1d7dcf398f74cec90db5cea53ea0ce9603a3ce84b7b3ce4e3c36cbdb72e8cb9c29d2cb91b834ca88d369c9a44119c8f55cecc8561b49c7c287c4c5aba8a3c514a3fcc4dc5b1ac457eadfc41394ddc3aac9fbc367edddc2fe9d6ec268d96bc241d815c08cc7b2bf52f75cbebbc47dbd32f593bcbbabb8bc52dc05bae7f28cba9367fcb9bbd580b950e705b7bad9f3b611333eb4c000e9b2a58317b1af1f6ab08eac93afc79935af51f296aed225ebae8bacaeac7642b3ab4e5a71aad4add1aac361e1a81f4beea684a179a65a9096a613181fa60f135ba5297922a4a0fc33a493cc14
  | 5, 4 => 0xffdb7f98fe3cb2b4fdf00b46fb9a022cfada2200fa73ba3efa5b7838fa548acaf86b10eaf74fbe59f7155103f65ad857f37ce37ef36113cdf325d217f29e8bbef17da98ff1301fadeef34f1eeeac517dee8629aeee83ca36edce1c0aec6e657beae5fc8eea5d541aea37aa65e9e86727e89898c2e7fa288ee776916be6b9fba2e5cb1e06e45df88ce3bb0b71e1f65019e067d8c0dfb7bee5df73231bdf1f52d7dcfafcf7dc74d26cdbcbb282db70de6bd98d742dd871732fd666c272d5d62fd8d5d1a6c0
  | 6, 0 => 0xb5678010b51386f0b264f680a8c64520a8775170a6569ea0a3b0b7c09ae54ea09a36244098c73d809362fc7090193c008ce5eaf08811ef408705ddb0818197a0756f65b074d639307366afa071f8fff071406a206f786ca065f0edf061ec7a905e4340405ccbd8d05bcd55d05a453be05923b0305565446054f4b4a05444dea04fa3d9704f5ccde04da047c04d5d37e04d08f6604cfb00b04569edd04561dd903861d36037f929203604083035d1444032c55170304a0000301199b02d5c56502c9331902a64c7c027280a40202217501d8302a01a22167018a0d820162117e011eea3a0114ea6c01110a0d00e5d6ed0075d2b0005c6d9600598859003ca43e
  | 6, 1 => 0x1a5a354a1a432ddc1a3d01241a3a664e193d9a75193c86db18d3c2de1839ada018319dc417a6e0e4177ce9bd17567c40174cb5521728dbcc171639d516be7d8a169d365016249274161a7b1915ec5d4815e7a95c15d4b86315bc57be156f795a155415d7153bab101531c41d152baa97152137ad14aae55e14a728891342c042132f02c313117ea0130f1b7b12e591b512bb9c9012b7be2111e1815f11a640981178092a1164c340115444441126d81810c7c561101782c8100483140fe185400fdaf8b30fd165370fcdb8440fb71aff0fa53f230f77baca0f435a690ef542660e9ac6e20e6b53410df2fc420da752290d1b33590c7f81350c72c79a0c2f804d
  | 6, 2 => 0x282d00c6280fc0ca27fecd9e27d24852275f9c6926e8110226c78dea26c1ab8c2675e9362652374d2628bd8a25f6d21c25c7d273259f0935259033c32576e00d2407c95f23f3dd0d23d1dbc2239cd56a2350ab0e2329397622b4ef6f225ab5d02168edf5214be3ae213a198121117d1a20c9f23f2099d43e20824303206cba952050e3be201bf51c1ff1e3f51fdfe31e1fd9e57b1fb809501e5739c41e563b971e55a8b51e08e4c21df9e5511dcbab2c1db525791cf069121ceb1ece1ce17dde1cd878031cd06c621cbca1981cbc525e1c47a89d1c1dcdc11c182ca51be35a7d1b1df2601b199f421b0871d31af1884b1addbb141aaa2ddd1aa99b051a6a643c
  | 6, 3 => 0x37f1c98537ec4ad3379b93a8372f7c2036e6981435c836cf358b9c6e35395efc3519bc6334c8577134ba49e434b9704c3491dbf4344e3dbd343eb648340e454533f5e53b33d1d7f933bf6f8233194a0632e8e2ae32dec13332a3cdec3209c3cc31ff522e31715ec3314a022a313b3dab30728adc304efedd3034f1e72fd641362f7787a32f01e3332ee950c02e9b9c592e65d2d72e4a05ef2d4072032d3c75902ce72c902be407502bd5eb3d2b87d10f2b6e9e6129ee69b929c388f629b8878729b56a2129ab8d9b29a3eaab29921373298ced3d29895f8a29300a982922da79290ad31b28f9add228ebeb2e28e2398328bb337228a8611b28834cf02873d73b
  | 6, 4 => 0x4541037d450cccfc4504cc9844e3af0a4412136c43d3a4c543401140432e44104301d59042c2fa3b4224ddfd41f0796041ef4c6d41db520441d826a4418d45a54158540141321245412e5a2d4126cadd410b60834101021240f2061a40f1a388408984f04069fb254056839e4038c02a3fbd8c973fb9c1a73f7542aa3f2a9de83f082ffe3ece06903e9e68a43e66b3763e4231963d478a9f3ceb43a83caf31aa3c3ddf903c10c21e3b7b4cfe3b42d3a23b353bd23b1949413af0e5d03ad080d83abc37383ab60b583a4fbd713a2604873a13ab733a1297d939f8e53439c04bcb39b684dd39a5664939949a13391d77bd38d4a3b2389f90273826274937fdc3b1
  | 6, 5 => 0x51eaeaaa51bfd20f5187acc1515dcd5c514f93ba513f3af95130d22a51250fdb512202ac50f6f9a650a4fb1e507bdd2c503549dc4fdb14534fa6ecbe4fa4fd2b4f73da644f490b0e4f1097324ed746a54e5b285d4e334f7e4e15b8354e045b5b4df890984df1a09a4de0de6e4dd5ba2d4dc4a2ff4dad455d4dacc4594ce8f0c84ce317564cc9953f4cb19c2c4c60a9c64b6576934b53be214b1586ac4af193184adda6c64ad881684ab729ca4a9110eb4a82c7324a6a63ac4a138d1f49c6c4e449742633496814764886f96e4803ca674750e1274705bed54701a2b446e4750c46e0e89f4668f82b462fd8d9461c0ba2460c4aac45fc9efd45e87e6b45be32a9
  | 6, 6 => 0x5fb4db715f7479a25f5b7aec5f3894ed5f132a055ef29ea45ed03a4c5ec27ced5e6a35095e3235305dedc05c5dc913975d506a215d5050be5d03c01c5d017a425d0081945cedad0b5cb200885c6210205c0700345b9a15b35b8cce675af80efe5abe5d3e5a8f2c0a59898ca1597de0cd597a57ca59790c905977a76159628bb758f1483058d230f958949af158549f3857e675ac57c40e83579fe6fe5792a04d573a977e5738c8965724d8b35712abc357041c0156010aee5552b23955460293551f2bda54323a78542a3bbc541b2be253d84dea53cd093a53995ca5535a7082533a4c6253344d05531098e052e6be0452e64f7e52a46811527c3024523dfed2
  | 6, 7 => 0x6b1197286afbdd256acdb56c6ac7a0ab6abed57e6aa7ef636a29daf96a0153b269e23a4969d4070c69ca6352699f7f91699977f8698fb10a697cd363697bbfc96962744268f3835168c1f05d686fcfa0684b2643681d7ef167ff5376678bee40677ea6c86774bfd567734ea9676b56366764962b67615906675572c366a7c5206698a410667b89e26646ac40661467a165dadd9665d0a81265cad37665bc40d065b1cf3265af2fec659fdad36580b6a564f5f720648b642e63f1937c63ae613c6375300e6366d2976350b78e630458c962d2c5a062acf793627668bf622cd82461b9c62d619901c36106875d60e83c3b60d6b30360c6f5da60b759fc6018d6b9
  | 6, 8 => 0x75cf37c075c096bc752fa3b974f227fc74d433ae74be410274557c5b740d205073e89a66736ae86173687264735528d97306cfd372f985aa72ef6dca72e80da272dc676972d133c972c7156b729e056b725f96f7725ef0d4724d3c61723ff3427225a4b871d470157132b8b970ea38eb70c1d57770c17bf1709a357c706e568c705b2e0a70490f5c70311ce3701f1c0c6ff105d76fd013966f750af36f4c67876f08e8fc6eff00b96efd1a1f6eec627f6ea99b346e6855f96e42e57d6dce3ec56dc803d66dad24f26d9c9fa26d8a2b476d70c3686d27a7276d20b6cc6d19a2926cb83af36ca7518e6ca0fbac6c5307fc6c246f6c6bee96516be933226bd74e57
  | 6, 9 => 0x83eb43fb8393586c837a8c6f8345771083299a0982cbc11982bb8fb482b5834b827f19ab8242fefd81d6848781ba835b81985e808178f5c38146d22b8073565a80542eec7fe1dbb17fc72ce47f5388fd7ef3c0877e7c6a067e6961eb7e5dc07f7dcaccc77dbc891e7d966e207d4d2b4b7d2109dc7ccf4d287cb00efc7c133aa27c09f3c07bb425637bac9f4d7b1c7c2b7afabe2f7afaaa617ae495a97ab6d2f37a55699b7a1b27d479ef549b79e055687965f9dd7901dfa078d51f7378a44247786c39b4785b082d781a9be377f1bf3477f0223277efbb2077d828c677b8fe9077b4e07c7746096a772af96b76b2f31776867cda75fcadb875f4a68575f143ba
  | 6, 10 => 0x90bf073390acaaee90474b1a9020fa038ffc27458ff8c2168fd73f4f8fa2409b8f9441ad8f4176b68f2e3f608efcb8c98ef4228a8edda1928ecea2948e8f081c8e551fef8e45aeb18d88f12e8d09e73c8ce864d58cbe6a018c92b9298c818bba8c6acf998c067dd08bd8cfc88b84ee4b8b5052d98b4322ba8b15042f8af32bff8aa13e2d8a76bb528a653d7589f5bdcb89e188d689e07528898e15dd8946aeee8921e235891194ab88e14fe788c3ef5388a1ef3088938429885a7020883090f187f0616c87f0511687b91a7b8744cd6f86f95fa7868497f9866ecc06866ded6e8609eb99856b869a852bde66847f1d3c8446379f844379378433e4b783fbc684
  | 6, 11 => 0x9cc100429c2ee0e69c1dcea69bffcc7f9be37dac9bdd1e419bdbf1b59bb928259b8208949b7b31979b6f6d719b3464769b1d89c59ac3ed139ab666669a36b5bb9a1bb6f399f0a35499bd0b2a997bc63b9954d9bd9948ba8d98a56488988802aa9850ec64984b286398125c2097c536c697be79ce9783ff35977439e39744f7c3973a34a59732d915968a9c1096866d0b95fd6b9795817c91957bf27495521fb294bb23f194ba105794b1cd8f945a8d2194353f03942b39d794141dbd93a204ac937af0cb934e5c3b933cd1b5933c6743933501d293259959930e94d092ca3ece92a9604392a665489293c351926d80b991e1f38191c0ff419177abeb9158fd05
  | 6, 12 => 0xa99be037a983b0fea96564baa9614ca6a930811ea92cc8b6a9183011a8f14a55a8f12ebba8a89607a8a4874da8711726a86b0790a843ae10a83e1f11a800928ca77120e6a75aa8f7a707d3f6a703e494a6967d4fa5b8b6a0a5b3e515a560a985a5595201a54c68c3a5230b69a4639731a425ea97a3e292d5a3accdbaa3aa8a42a397cf60a36b025ea30232aba2d109faa2b58b3da21e100ba20645e4a1c4cd68a18ecca8a1142096a10e95b1a0f2cb3ca0ca1f21a0b8604ea04227279fed50bc9f8ae0a09f41c93d9edb88ed9ec1f27f9ea6c2f29e7f16619e3d6de39e3c3eec9e2e777d9e2dbe589dcb5ebc9d9dd79f9d8c22929d46c3ec9ce677719cdd57e4
  | 6, 13 => 0xb66d692fb5b50be0b5a515e4b58e00f9b578645bb55ec4a4b5455a49b4ff5fc1b4d20eb1b47d0632b41d19a3b4127841b36b5573b33a583ab32eb1fab2d16de8b2a00218b27ac326b248686cb2410edab22f0e03b21eab3bb213a325b1d27a5ab1c2e887b1b9b452b180fb1cb1382a0fb1062ec8b0d9a06ab09a41dcb09745dfb0819fd5b062ad09b00bb5cfafef75c9afa4b392af701678af68795daf4a33eeaf30a8c3aee38c26aea2db35ae71de6aae4cf411ae284b91ade99545ad91d40dad702f98ad6e61b2acd4bb1baca1f1f7ac5aff49abd87a7dabc3faa2ab8cc55aab8bb1c0ab486c56aaf85fbaaabdc1d6aa297164aa174483a9adf414a9a43c5f
  | 6, 14 => 0xc57c34abc5767f7ac52afea3c527379cc51e1032c4fd7ae0c4fd79f0c4b52875c4406f72c4232d73c3aac9fbc39461c7c367edddc35954dac3564fe8c345fb1bc2f2092cc2de3bf5c29e29c2c264fb50c1eef0a1c1a4e93bc193a6e9c0b68154c0aebd6ec06e26c4bfdf8947bf9bbfc5bf521f87bf3881dcbecf8a79beb94159be9a11e5bdd5c701bdabd147bd8e3c04bd279bb1bcaf9bc1bc9073e0bc8ea093bc80fd66bc63a85abc3455f8bb3fdecbbac90f2dbac16888bab4343eba7c2babba753dc8ba692b3dba2630fcba1bf220b9cee9f8b8ef78e6b8eac0d8b8cbbd3ab86175a4b841e606b7a3cf19b76b5932b73c469db6cdee30b6b20d57b68300ad
  | 6, 15 => 0xce96fad3ce84b7b3ce7c3670ce644780ce4e3c36ce4cef78ce0f5a88ce0de806cdfbc958cdc9abd4cdbaac63cd871ec3cd1050a3cd0a2ee1cd05e84eccc9087fccc40e24cc99d92ecc370e00cc1e7d54cc1b0ff5cc10cefacc0cd522cc0503e2cbf6b0dccbaafe81cb7229c1cb412cf6cb237d64cb06e7d3cac3037dcab8e3d1cab24f5dca9e8226ca7a46caca6af4efca6a6217ca1f8e56ca1c26acca05c1f8c9b7ce07c9890522c971a381c95ec20cc8d6a38ac8a94395c8a63997c8a5a6bfc87e0921c860a0d2c8437500c84106a0c81d5d9ac8173992c790d436c7135854c6ad0d62c6a89629c667158bc6536b2ec62279c1c5bc4240c581faa7c57cc783
  | 6, 16 => 0xd998a256d96fbea0d955fb9dd952da85d93e0fe3d90874f4d8cf3627d8acb240d880f797d84ac334d83572c8d8035d24d7df7653d7a0038ad79ebb6bd749f185d70a7acfd6eb58c7d6a3a6bad699bfc7d67a1abdd6524316d61f1dfdd5ace93ed5a47930d58ae2c2d589a8ead55ba823d4a3da80d47d72b0d43e90c7d3f250b1d3c6276ad3be84d4d37c6f9fd359ef35d3443281d3225edfd31dbc21d2ffdc7fd2f6bc70d2d7e2f3d2a4e1f8d298f985d232360fd1c4cda7d1a10cebd14c0bc3d1260529d10caac0d0ed9389d0bc9dfad0b64bc4d097bdcdd08e0618d06d7ab7d04b165fd00e1f32d009e38ccf54d149cf47ef68cf16e621cf0df42ecef6e619
  | 6, 17 => 0xe7a1f8e8e7796d93e7491f5ae739b0a3e7092c8ae5e8878ae5a20c76e588fde1e5519088e5480b80e5298d9fe50d3a86e4e617b2e4a39c5ce49f61ece47f20c0e4558150e3acd882e39ebe9fe38c0dc1e37ba031e37a3d99e34e4816e312ece6e2f3729ee269019be2320dbee21a3b07e1f20331e1f00fbfe1ce3c1de19835f3e18978a6e0dfec1ce071d0c3e00e92dadff5b8f9dfbb56c0dfb2db1edf0ddb82def841f3dee02f47de3efc03de2a810fde0c0325dde4f033dd9381b5dd74ee41dd374fa9dd2e1ae6dcfd3ca2dc8a4533dc734a8bdc488e5ddc45b6bedc447f56dc28ccfedbc42739dbb38176db64ddeddae0771bdaa430d8d9d528bdd9cf881a
  | 6, 18 => 0xf4b39367f4a4761cf4a12340f49eacd3f473ced4f3e26c51f3978a77f386a2daf33269f8f325ba52f31620bff2fa98b3f2b811d8f2839d4ef216ff64f1d2cf1ff19c1916f109580ff0a1b87af02f249eefd305d7ef94ad7def5eb6d8ef2a65e7ef022395eed617bdeed2b255eea2ad8cee94a076ee90bd61eddbf94cedcff225ed0851b1ecd95ec9ecba3d91ec3f5ef3ebf1e86aebe74499eb88605beb439659eb407315eafe0066ea7af987ea667b91ea562b55ea5557d8ea3445b6e9dbd2e5e987f37be97a5218e977cf01e928f3b2e8f082a0e8cd5146e8956ac4e86f8a5ee85990b0e81a2445e80b78ade80808dae8011a52e7ee74b8e7d32e12e7aa8d3d
  | 6, 19 => 0xfe617ebcfe58b314fe28ce33fd9c48a2fd59e929fd49224afd08e7b6fceeb038fc32c901fbf027dffbdedbeffbc752c0fba8cb56fb6a49a5fb2a9b67fb07f0e7fa869987fa841a07fa7f243cfa78dec1fa73ba3efa5eea1efa438e44fa28eb83fa210620f9fa6138f9ce3451f9b95d60f9b00a85f9a99a99f94d2868f94acfaef92deb93f8aefee6f8ae9760f89e9358f89e3f9bf892f2a4f87d5b26f8729721f83fcb7af8390473f7a692e6f76c71def7560a7bf73104f7f70e1e5af6ce374cf6c269c6f68e69a8f666e8d5f61ae40ef6163552f5e6a2a9f5ca33a0f5a0b63ef59588a4f58ba1b1f5851674f55ddee4f5340408f502f796f4f5730af4bea8a3
  | 6, 20 => 0xffbcc636ff9cf290ff8d0854fee21423fedc536afeb3fdee
  | 7, 0 => 0xd16ec7b0cec1ba70cd686810c5f52d20c4e5fdb0b9668420b84a54b0b66943c0b49b0210a7a42450a668a080a51d1c70a5133e10a4c2c100a2632930a200d4a09baeccb097f4255097a53e0094a53b3091a04a808934d01081c4a8007cb813407c0d3c00784074c074a9e19074491b0070277c70701c2c60670b57b06675ff6065b88aa0636007b061ec7a905779960055e9a9004fa6d9d047b01d204715e160446c58204196d86040313b203d7f99c03bac9c503afd081036321e00361e5ad02c7e1c602c256eb02ac3a91027a6b3d02436c3d0230f3600202217501eb76ea01dd1e5601dd076b01b7c87901a10c58018d11ba0130cac300e9bcf400bcc889
  | 7, 1 => 0x1ac426e21a812e9f1a59482819b9c8681999832f1979c0cd1964b2f5195e483818f4e10a18d6b6df18c44d6818aea8d4185ae1601817af5717e0543f17c41037177fd37d16e4f069168597dc1672636b165a2db315d9a9df15d111ca15c5698315613a2614e8740b14c6440913c8b1df13b6ff7f138bc72e13019b7b12f5bc5712dd98a112d14cd912b7be2112935df6123727b5122f0e7f121b414812102817108dfb001082e40b1067de2d1002d8c10ff89f480fdf613e0fd2311f0fb19ba80fb0fbd70f99453c0f27162b0f232de10efcb0e50ef87a470edabba70eb9f0bf0e25de390da37dfd0d9767a80d705e4c0d52fdb80d3e88bd0d2e8f990d223ba4
  | 7, 2 => 0x293e105d293b7e3b28ebeb2e28de75a028c6e80f28acc3f32841347c283c9c4b283bdc1f282ec36b27bab7292769357d26dbc0be26c5f5d226b85e482675e936262b00a12624995025d9f48e259da416257d5d36251c3a1e24fce11724f3d6142458a6c124579327239a9a4e237e1c082345d1712336074322eeaa6222ed363622e4e37422a940eb223ec96b21c06e8b2174776e2171d801215485e02122d54a211ae7c320cb0c8a20c9f23f20a83bda205f91de2014b8841fbbe0da1f601c511f4ee6cd1f4574cb1f1122261e878d9a1e3510101d7fe65b1d7987dd1d4256e41c71cf231c7054b81c54452b1c47a89d1c0377111bde7d8b1b5236211b086a1c
  | 7, 3 => 0x35075c9234d3ac5d34b3dda734b3b20134a7e73e34a0b525348ee9a3348e9677348510d3340e40b1340c055d33d5225933bf6f8233bc261333b3dc6c3380e31e334f6f943331e99a3310bcf432e17c9532b9d0193278a3aa326ca84c32008a2931f3ad7631b64a833120f069310a344830ec4ec230c2e3c530b4684030988f1730341d6c301c9a442fa0d4092f571e432f4cd03b2eee210f2eb3210d2e80ed852e19b6e22dbf2a542da7fb5d2d903f452d4072032cfd4cb22cb2a4352c75f9d82c621bba2c002f4b2be9b75c2bb4233e2bac739c2ba6e0212b6d142c2abf74ef2a861a0b2a6115a22a2064b12a1fbbbc29f7564d29ef67e629979e4e29671ec1
  | 7, 4 => 0x43e12dec43546aa64336437e42c2d49842881f14426ac36b42496c59423d3c4e417af1b1416690f740c8f7b6409f8ab4409b99ae4013f7ca3ff9ac7e3fbcee743f6203463f3b4be43ee60e733e9af0b63e8110d03e6100763e4585ef3e3f28e83e0296363d7093d53d10b9f73cfa499c3cbbf3fa3cbbaf823c32dd7e3bfff8103bfa67973bf742e43bd23dc43b47c2843b27d3a13b1949413b0fb5c53aefec363acc03f53ab60b583a87e35f3a76f99e3a36cad53a14bedb39ecf7dc39752ad43918d83838f9f1d038df448338a186a6389b0376380d24023799ffed371fff313709d18b3648c2b73631bdba35a4da9635a3ba78355a85df354c0f9d35265444
  | 7, 5 => 0x51ccfdab51c18d9f51c0edce5181ac0051790cd0512202ac51086c3e50fc017750d9319f50c712d550b056b450ad8bb9508168074f968dac4f2cf1304f09552f4e3b44e64e270ff14e226b744dafbf8b4cefaf374cc3be474ca38ea54c8a343c4ba266b94b8f344c4b5a26174b50da444aee95694a4f72b44a2c3c774a058ddf49ffafd249ca78f449c27018498b71824988577f497952d4495c4e3949473550493835df4894d02c4891aa7f4887d501488371ca4819470e4804f0f947ef597b47989971479792e146f8474e46a5aa9346a106e0467dff06465ec409462fd8d946295f7d461c0ba245e87e6b45e7eb93458c594645834b74446e20cd43ede245
  | 7, 6 => 0x5deba85b5dcb1cfa5da8b8a25c90af7e5c7bdf605c6aa0065bd8ffea5bb9c0fe5ba17ea25b96d7675b8d4f6b5b8a7ede5b7860305b7342755b212d615b04d3015ad0232b5a8e3dc25a85dc805a5f463859d2e09259cb464e59b6267959898ca158fd7ae258fc930758ab8d1058a0143c5896b7bc588e5464587ac61e580aba2257d412c6578258d057712c1d572807ea570a84b056f8660256277a9c55eab2a955ac70c5559bb9255539a68b5516521354f23c2354f2320954d939e754d0640154c7f90d544cbfa35438ec19542a3bbc54201a0e53d6fdcd538571565373c67b535052525339a9a5531f29fd531098e0529decf75282feb152162d285212cab8
  | 7, 7 => 0x6d19a2926ccf66e66cb9423f6c8d3bdf6c89352b6c6caabb6be1a7606b496baf6b2e73e26b1236f96afb3f026aab1d2a6aa7ef636a7461816a61a2966968928469548d24692e70516885db2d6845c133683af29867dd567b676f473c676ea317670a5f74667b89e26668514d664bccff6625159d65b1cf326555e60365448388645e3d00644adac26412f440640c547c63d0608263b2961b638affed63875058637ea3ce632c8d1962e9c1c962ce0a6862cb7f026273fe986245d4796210e5d761e35eba61cbd2d161bfa8be618c4b07612825296106875d60d6c1956098d66d5fb4db715f8fd8525f8476195f6310e05ed1d7c75e7c3cd65e6437225e27b0bb
  | 7, 8 => 0x7d80f6937d6e9ad67d1144557cff47577ccd82057c6360697bf35c2c7bddeb747bba2dba7b483cc37b09e3c77afa5c747a875b9c79f15f8f79c23d6678db4aa878d8d13c789e7b0c786dfc597862d68977b0dc8e776db15b775c019476fba23476e199d17630d8f875f143ba75c117c07571a8db74fd907d74f53ebe74dfc8f774ab750f7450cb7a74107c2073b59d9373a5fcd1736c3eab73609e997330e26073241c62731fcbc6731a263f72dc8f75729b2e07726dd2ac723ff34271ece1b871afb55271686d2e71541dde70ac39d17090df7c7021ff9870176ec06fe1c87b6fc2e2136fa9bfe86f987e2f6f8df3716f1513f36e0cd92a6dc7a70a6d247929
  | 7, 9 => 0x89c1bbc6897085be8964e1e388faaf9088b59c8a88a972778898bcd5888b0dc68845583a87f0511687a221e2874a584a870f8c9a86e3b0dd86d3c06a86d1922f869ca762865f7def8609f05b8604fe9385f11fe385c3ded685b1d8b38574e5528546958084fc086f847ab5628478afce847305c0844d2e4583a19000838cae8a83712288836b655b82de378c82d47fd782b7dc9882b3f4768291901e828c74e7828b485b82771924823c15fd8232e66481cce06b81a30f91819b4b08819ab9cc819a19fb8167be348160c73d80f522dc80d427ae80c1d766808d6ce08073565a7f8565e67f2e03877f07ed267eb7f9e87e9f37be7e534ee17df44e697de22fbb
  | 7, 10 => 0x99b2b20c999b8727985f075a9836ef26981010db97d1cea79768b549974998829677bd2a95c0b758957c051894bb23f194ba105794726a8694412ab393a98caf938411c193757c6c930bf36e92dc81ee92ca3ece929462ef9293c35192536f219241507391d6f49e91cafb8a91a4fefe9155d7be914b6f6991331365910e8f9a90914d199064046f905656159053930590525c3d904a8afd9010a34c9007e3a18faabe7f8f69047f8f53ddf38f2f8aec8ed3aa658e8f081c8e6adda78e5910f58e4b49138e3d634f8e3270a98db72a9c8d23ca148d15c3858cc3903c8befb9a88bd2620f8b4eeeb38b34a47b8af32bff8aee1d448addff2e8a3184f08a1656d2
  | 7, 11 => 0xa5ddbd0ea5daf213a5cb9e60a5c927e6a57ee11fa5411272a50c7df5a4fbd245a468f3e0a45fc2ffa455c670a440ff2ba3f09cc3a3e292d5a3b74bbea3aa8a42a383bf56a34fd1cea30a0e8da2f3526ca2e3ac9ea2dd25e5a24c4c38a241a4fda235e5eea1d908d0a17a2d33a1745b98a15ce8ffa0f9ab16a094262ca06a0ba99fcd5d299fbed9729f9780389ea6c2f29e99c5e79e2dbe589d76ab5a9d4e037f9d3df8079d14bd429c926e6c9c87a5cf9c6f382f9c224ca49c1e4dc19bffcc7f9be75a369be58aa59bce6d3a9b997e989b6f6d719b5d6c9a9b2dce579b2c44b59ae2e1f49acc70499a8d58029a56ee569a1aac199a030f4099fe87bf99e9aee0
  | 7, 12 => 0xb398c0aeb3785f25b32aaabeb31b9ed8b30ab7f0b2e664a6b2bc2bc8b2a00218b29c2d66b2831dfdb2218067b1d2d40ab1cb83f5b1a60c98b1514e89b0f208b0b09f0b2fb09a7092b094df54b084e60eb067750fb0376f85b02ea413b00e18b2afebb45aafcba01eaf8ad50eaf81c9c5af7bd59daf4f6175af2bc6ccaedbeef0ae79ccd1ae448bcfae40f7faae1bfba2adf95653adcd7a96adbb5be8ad7136f2ad125b55ac9f17cbac737897ac5fab60ac2c1e29ac0d8531abf01458abd72b04abcc8859ab7f37beab647f1baaf5111faad28419aa2e0ea5a98d929ba89b086ba84a90f6a7b0650ba7752a14a765d7faa7352dc1a7319a93a721479da6eaefdb
  | 7, 13 => 0xbfcd2c5fbf7e8ccdbf7262babf71c2e9bebe65dcbeb94159be4f5a30be3fe853bdb9d175bdabd147bd63b217bd4cae9ebce41a73bcce74a3bcabe3a9bc8cd216bc7e8b8ebc2fc6b6bbb4f983bbb1f8f9bbab8e3cbb6e382ebad3f0c3ba7dee50ba6ddb7aba606b29ba3b0957ba1bf220ba1aaad3ba11faf3b9a8cac8b954389eb9487eb1b941a993b8b4c543b88ec8b7b87b6d95b8506391b7dd1192b7ae802ab7acd4f3b788427ab777f113b765a26ab763f319b7401fceb73d5cbeb73c469db732dc51b6fa6d05b645a547b622fb0eb5ca4c10b5a38e03b554a760b5340e59b4bd3eacb4ab1ffeb47bed3ab453e18fb4188cf2b3e969ddb3da3498b3bfa749
  | 7, 14 => 0xcf16e621cef97211cea39575ce8e225cce7e9b12ce766a17ce644780cdebb28ecdc18071cdba5a30cd13e5cacd10a458cccd1d36ccbf29a0cc51631ccbf56ef0cb8775b1caf5ba38cac6948aca8e7a80ca538e28ca025c78c9f3d846c99bdb61c99b81d3c93615f1c900de10c8c589dfc8b4fbe8c816b9b0c789b6fac7568777c74a271bc722c4afc71b4c80c6aa6d36c67e5ad2c5f87b2fc5b0e1c9c581147fc553eeacc5333cdfc4c7ce8fc4bb59cbc4a1f4b1c442d85bc3dd718cc3c143e6c3bdc268c3ab3cffc3399bd9c3038754c2a705d7c2834851c2041abec1ff52e4c1fd94bec1d0ef29c189d428c13bbc25c0df4715c09fd083c0825614c0210169
  | 7, 15 => 0xdba4c9b0db6dff49db5b64bfdb5079e6db3dab48db3264eddaba50fadaa59a6dda803c01da61dd2cda46e11dda1a3f7ed9e1c09ed9d510f8d9a61628d9a58b3ed8ac13ecd88225c5d823951fd7899138d78489b0d754a296d73f0427d70a57e3d70123abd69eb6ddd6825c7dd6659f56d636b048d60e0d7ed5ebc7b3d5b41e40d59a8a9ad5856e63d558b3b1d5340983d475a5e5d46ed1acd466f399d440f37ad40168d7d3eac63ed3af67b4d3a9581ed388e184d3833cf2d35d4250d34dedc0d2e04dfdd2b65212d2b0da5cd2b04a79d2a13f10d26feb21d17225bbd155d6b7d10c1a82d0eea763d0eb8f21d0e39c5cd0c92ac9d09cb556cf7ca7eccf1ee104
  | 7, 16 => 0xe7c060b3e7bd6f55e76c1fcde746d5bee70bc43ce7079fc2e7057724e6b6f618e63c5efae5916ac9e57f4c1be55fc3c5e5570435e50d3a86e50cd6afe4c24696e4966ad9e4844c2be458c67ce414a759e3b9be23e3b83e5ce398d376e3518b52e2e21fa7e2a70027e29bc2b2e29557f5e287ab1be25821fce2435519e1c1513be1abb9bde18aa857e1485cf2e0e1b77be0cafb5ae0addcd6e0a9b7dee068b406df6f1cf8df4de9fedf138139deef2220dedd0372deafeb57de9849e3de4dbcd2de2a810fdd5cfbc9dd4c907edd3f41f2dd3dc04edd27ac9bdd1949f9dd10cae8dc798a46dc56894adc447f56dc411175dc34e378dc04b77edbd32fe2dbc270d8
  | 7, 17 => 0xf4a423e9f421cbc3f41c0488f41bc851f3db75ecf3c816c4f3a1c7bcf36d449cf36769d2f2d6ebbff2c80788f2751edcf22bae07f21939acf2040656f1fe0360f1784439f136cbbdf1338859f0bfb9bef0ba83bff0ad2d35f052b8eaf03bca7eefb4257cefb0ea66ef7db586ef57b8faeed2b255ee84594fee67aefdee33f0d4ee28865dee091011ee064d01eddc7a50edc35d48ed3f34eded28112aecd30ed8ecc927e5ec4191a9ec3f5ef3ec1d97a3ebfea1f0ebf3a490ebebe008eba9943deba52384eb2d981deaa78c21ea907015ea69ebfbea2ee938ea00f266e9b07041e9a43147e9851c0be92b2c46e9181f95e8d52fdce8bab8e2e851780de8396428
  | 7, 18 => 0xffff0634ffbea528ffb181ffff89b8c6ff73a40eff6044e6fef815ebfeb905bffea72385fea2a718fe3e6c4ffdeaed64fde62626fdb10607fd90ee05fd380cd7fd242085fca924f9fc2cf7f1fc036c7dfb50f6a5fb2abd33fb26bad0fb157fd0fafec3affab0dfb1fa9321d7fa6aefcffa5536aff9ffdd1ff9e1e603f9be7221f94c3894f90dde8cf8ffd0fff8d7630ff855973ef81a945cf7caf3bef7877d3cf7771c07f72a28c9f6f4507cf690dbe6f66671a5f644d949f635a2a4f55ddee4f51aa9e7f4e8dec8f4d2a7daf4c296b8
  | 8, 0 => 0x36fa74a835b892d334d1c21a34bd92e3335a9b0e32b9d01931c32ec3303ac8283028a97a2f57be142f21b87a2f164a2a2e00a7792d505d862c8995d12aa9504829f7564d2900b4f72595651923937e8522f2b390226879571f601c511dbf2e791db36f6a1c3bd1d81b9b06e31a3039c4189246be186b8f5c179ba5681723715416c885cc15303b8814f312d414e281d51439cce413ec0a3313b478a2131d3b5412d88d1711f546a60f52f7e70dd0f89d0dbed9ef0cda57470cd4669f0cc8f8e50c11c00d0af1fed60ae68dfb0a5133e109efeca509d69a7109c8d28f0670b57b05c078cc05a02dba04e466b6031fab5e02c7e1c601dd076b01737d8800f26ece
  | 8, 1 => 0x6bf5ec266be3cd786afb3f026ad542766a20792e6a0e5a806986998d6983d67d6940e6c4690b8184679b211f67712e0c67360e8c6722ad0067108e526521bac36502a5876438425e608a602b603fd0126013f4556001d5a75e4e7aea5daaf8da5d3edab75c5f40f75c5597f65c4884d65a910ab559bf3e1355fdc57d55e7a0d655da718055c46a9955239fa453fb90b351a2f1b55169512f50d632f74e2dd3f54cfebf194c6125d84afa316848be36e9479295b944333198434d744142de07434298d5fc417604ab409f8ab44038e3474026c4993f1911403eca17bc3d7b1e3a3d4e78a53c5cd0913bcc4b8e3b41294f3afc16493aefec363aef4c653a36cad5
  | 8, 2 => 0xad70b361acd99b96abb1a6e8aa6baa8ba8aceb64a77db8c7a731acbaa6ea9da8a3bebdf8a3ac4ce7a184c90da0bdc985a07a6a939ee8568d9deb9d439dd97e959cee05e09ca6bdbc9bea8a5f9bce994c9b2df4969b0132a199b2998c999e3acc99661cd898fd6fd79790a9e095feb81b959b5dd294e23c7194dbd1b49492ddb2917f8e9790dec3a290943691903af60b8f0950aa8d8425078c0b847c88ac1915881c49d68646d6de85cf5b4385a3bc0f859d96c684fccbd184c7dd2f83490ab0810644fc8077f7197f2d59fd7c3a52057b7c8fb076b73a477500c0a674e1c74f74c9c21073e927a173d320ba71e3fb216f1f7e7a6da913f96d7b8cdc6cb45539
  | 8, 3 => 0xeecba126eeb98278ee18b783ebe13684eb5f51f7eb406b8feb0b7cede95ac8b5e8a202a5e7ea3437e6527f1ce5685c65e5563db7e3412cc1e2ecd0b8e27df1c3e27a972be183f5d5de49087edd09d483db4ac3addb3264eddb0d61ced80e38fad71460e3d70ad8e7d533aff5d304bc80d2eeb599d2b37aa2d11942a1d03a22d3ce8e225cce1b7673cddc3d11c9d81675c87c4895c70cbdc8c66c1ee5c4d9d7b5c3827a75c3753fb4c3101f35c2d474bfc169a7a0c08ae272bfd6d0e9bfb0bb14beb3ccfabd880469bc41653bbbcf9da7ba11faf3b7acf0edb68d3f41b6498d71b4f2b450b141b29ab084e60eb0316723af8e44b8aeaf7316adf62d26ad7136f2
  | 8, 4 => 0xfffdfc59fff6394affb3f673ff0a3806fdf4a2a0f98cef47f8ec2452f8350b36f6c5c63ff6b22f67f604e518f5b49804f3c7c4c5f0ef3257f029aa86
  | 9, 0 => 0xee12c54dc43bc065bc1d1430ba47a138b749d50ab03b1c5f90600b518061f0325df820a75d017f514e31041e46d957713ef2c9303e51fe3b358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0ccccccccccccccccfffffffffca8fca8ffeeffeeffeeffeeffeeffee00000000ffaaffaaffaaffaafca8fca8fca8fca8aaaa0000aaaa0000
  | 0, 1 => 0xffeeffeeccccccccffffffff0000000000110011001100110055005500550055ffffffffffaaffaafcfcfcfcfcfcfcfc00000000ffffffffffaaffaa00550055
  | 0, 2 => 0xa8a80000a8a800000357035703570357aabb0011aabb00115555ffff5555fffff0a0f0a0f5a0ffaa5544ffee5544ffee030303030303030300110011ffffffff
  | 0, 3 => 0xaaaaaaaaaaaaaaaa5500ffaa5500ffaa3333333333333333f0f5f0f5f0f5f0f5aaaa00005555ffff00550055ffaaffaafcfcfcfcfca8fca8ffeeffeeffaaffaa
  | 0, 4 => 0x5555555555555555aaaa000000000000000000005555ffffcccccccc88888888eeeeeeeeeeeeeeeeff00ff00ff00ff00a9a9a9a9a9a9a9a9ffff0000ffff0000
  | 0, 5 => 0x5454fcfc5454fcfceeeecccceeeeccccfcfc0303fcfc0303ffaaffaa00000000aaff0055aaff0055fcfcfca8fcfcfca8cccccccccc88cc88ffaa5500ffaa5500
  | 0, 6 => 0x5555aaaa5555aaaa0303fcfc0303fcfceeeecccccccccccceeee4444eeee4444eeeeeeee00000000abab0303abab03030055aaff0055aaffeeeecccc00000000
  | 0, 7 => 0xffffffffa8a800000055000000550000a8a8a8a8a8a8a8a85555ffff5500ffaaffff00000000fffff0f0f0f0f0f0ffffffeeffeeff00ff00fefefcfcfefefcfc
  | 0, 8 => 0x3333333333330000fcfdfcfdfcfdfcfdcccccccc88880000ffaa0055ffaa0055fefefcfcfcfcfcfcffffffffaaaa0000fafaf0f0f0f0f0f03333333333223322
  | 0, 9 => 0xffff0000aaaa0000aaaaaaaa55555555ff00ffaaff00ffaacccccccccccccc88eeeeeeeeccccccccfcfcfcfca8a80000aaff0000aaaa0000f0f5f0f5f0f0f0f0
  | 0, 10 => 0x1111111111111111fffffffffcfcfcfcfcfcfcfc00000000cccccccccccc00005555ffaa5555ffaacccccccccccc8888fcfcfcfca8a8a8a8abab0000abab0000
  | 0, 11 => 0xccccccccffffffff00ff005500ff0055ffffffff005500550055005500000000f0f0f0f0f0f5f0f5f0f0f0f5f0f0f0f5ffffffff00110011f0f1f0f1f0f1f0f1
  | 0, 12 => 0xffffffffa8a8a8a8aaaa0000ffffffff00000000aaaa000000000000ffeeffeeffffffffaaaaaaaaffaaffaaffffffff00000000ffaaffaaaaff0055aaaa0000
  | 0, 13 => 0xf0f5f0f0f0f5f0f0aaaa5555aaaa5555ffffffffcccccccc0011001100ff00ff11113333333333335757ffff5757ffff1111333311113333eeee0000eeee0000
  | 0, 14 => 0xaaaa0000aaff0055fffefffefffefffe3333333322220000aaff005500550055fca80000fca800003333333322222222aaaa0202aaaa0202fefefcfcf0f0f0f0
  | 0, 15 => 0xccccccccccccffff00550055ffffffffffff0000ffff55555656565656565656fcfcfcfc030303030000ffff0000ffff0000000000550055aaaa0000a8a80000
  | 1, 0 => 0xccccccccddddddddffee0000ffee0000ffeeffccff00ff00ccccccccddddfffff0f0f0f0f5f5f5f5bbbb1111bbbb1111ffa8ffa8ffa8ffa8fcfcfcfcfcfc0000
  | 1, 1 => 0xaaaa0055aaaa0055ffaaffaaff00ff00fffefffe000000004444eeee4444eeeeffaa0000ffaa0000fcfc0000fcfc0000f0f0f0f0f5f5ffffffaaffaacc88cc88
  | 1, 2 => 0xffffffaa00000000fefe0000fcfc0000aaaaaaaa000000000000000055555555ffaaff00ffaaff00ffffffee000000000302030203020302ccccccccccddccdd
  | 1, 3 => 0xffff0000fcfc0000ffffffaaffffffaa33333333333322220000aaaa0000aaaa005500ff005500ff0000ffff5555ffffffffaaaaffffaaaaffff5555ffff5555
  | 1, 4 => 0xababababababababffffffffeeeecccc0000ffff0000aaaa0101ffff0101ffffffaaffaaffaaff0055555555aaaaaaaaffff0055ffff0000ffff0000a8a80000
  | 1, 5 => 0xff02ff02ff02ff02ffff5555ffff00000303ffff0303ffffaaaaa8a8aaaaa8a8aaaabbbbaaaabbbbffff0303ffff03035555000055550000ffff0000ffaa0000
  | 1, 6 => 0x55555555555500000000eeee0000eeeefcfc5454fcfc5454eeeeeeeeececececaaaaffffaaaafffffffffcfcfffffcfcffffffffffff0000ffff000000000000
  | 1, 7 => 0xaaaaaaaaffff0055ffff00550000ffff0000fcfc0000ffaa0000ffaaff00ff00ffaaffaaffffffaaffaaffaaaaaaaaaaa8a8a8a800ff00ff00550055
  | 1, 8 => 0x1111ffff1111ffff0303030303030000eeeeeeeeeeeeccccffff1111ffff1111ffffffeeffffffeefffffffffcfc0000fcfc000000000000aaaaaaaaffffffff
  | 1, 9 => 0xffffccccccccccccffeeccccffeeccccffff0000ffff03030000005500000055ffff0000ffff0055ffaaff88ffaaff88ffaaffa8ffaaffa8ffecffecffecffec
  | 1, 10 => 0xffffeeeeffffeeeecccccccceeeeeeee5555444455554444ffaaff00ff00ff00ffffaaaaaaaaaaaa0000ffffffff0000ffff0000fefe00000055005500ff00ff
  | 1, 11 => 0x55555555ffffffff0000ffff000000000000555500005555ffaaffaaffaa0000cccceeeecccceeee0000fcfc0000fcfc000000000000ffff0101010101010101
  | 1, 12 => 0xffffffff555555555555555500000000ffffffff030303030303030300000000ff00ff00ffaaff00ccddccddccddccddfefefefefefefefeffff5555ffff4444
  | 1, 13 => 0xcfcfcccccfcfccccffffffffffffffaafcfcfcfcfdfdfdfdccccccccffffccccffffccccffffcccc57575757575757575555555555005500ffffffffffeeffee
  | 1, 14 => 0xecec0000ecec0000fefe0000fefe0000fefe0000aaaa000000000000fcfcfcfcffff5757ffff5757fcfc0000a8a80000ffff0000eeee0000ffaacc88ffaacc88
  | 1, 15 => 0xaaaa0000ffffffff0000ffff1111030303030303ffffeeeeececeeeeecec0055ffff0055fffffdfd0000fdfd0000aaffaaffaaaaaaaaffa8ff00ffa8ff00
  | 2, 0 => 0xaaffaaaaaaffaaaaaaaaaaaa88888888ffff0000fffffffffffffcfcffff0000ffffffff0000ffffcecececececececeeeeeeeeeeeee0000aaaaaaaaaaaa0000
  | 2, 1 => 0xffff0202ffff0202fdfd5555fdfd555500000000ffff0000ffffeeeeaaaaaaaaffa80000ffa800000202aaaa0202aaaaffaaff00ffaaffaaffeeffeeffccffcc
  | 2, 2 => 0xaaaa8888aaaa8888fdfdfdfdfdfdfdfdffff0101ffff0101fcfcfcfcfcfca8a85454545454545454ffff5555aaaa0000ffffcccc00000000ffffffffeeeeeeee
  | 2, 3 => 0x57575757ffffffff0000aaaaffffffffffffaaaa030303030202020203030000030300000000ffff0000ffaa0057005700570057aaaaaaaaaaaaffff
  | 2, 4 => 0xffee0000ffeef0f0f0f0f0f0f5f55555ffff00000000ffff5454ffff5454ababababaaaaaaaaffaaffaaaaaa0000aaaaaaaaffffaaaa0000333300003333
  | 2, 5 => 0x5555ffff0000aaaaaaaaaaaaaaffaaffffff0011ffff0011aaaa0000ffff0000ffffffffffffccccffaaffaaffa8ffa8fcfcfffffcfcffffaaaaffffaaaaaaaa
  | 2, 6 => 0xaaaa0000aaaaaaaa00550055005500ff0000ffff0000eeeeff88ff88ffaaffaafcfcfcfcfcfcffffffff555500000000fffe0000fffe0000ffeeffccffeeffcc
  | 2, 7 => 0xffffffffffff0000000003030303ccccccccccccdddd00550077005500770000a8a80000a8a8f0f0f0f0f1f1f1f10303030357575757ffaa0000ffff0000
  | 2, 8 => 0xcccccccccc8800000000ffff0303ffff0000030300000303ff03ff03ff00ff005555ffff0000ffffffffffaaffff0000fefeaaaafefeaaaa0055005500770077
  | 2, 9 => 0x33333333fffffcfcfcfcfcfcf0f0f0f0f0f0f3f3ffff0303ffff0000fffffcfc000000000000fefe0000fefecccccccccc88cc00aaffaaff00550055
  | 2, 10 => 0xfffffffffefefefeddddccccddddccccddddddddddddddddffffffff55550000fefefefeaaaaaaaaaaaa0000ffff55550202020202020202cfcfcfcfcccccccc
  | 2, 11 => 0xffffccccccccffffccccccccffffffffffaa0000ffffffffffaaff00ccccffff00000000ffffcccceeeeccccffffa8a8ffffa8a8fffffffffffffcfc
  | 2, 12 => 0xdddddddd000000000000000000003333fcfca8a8fcfca8a8ffaaffaaff88ff88ffffaaaaffff0000ffffeeeeffffcccc5555555544444444ccccffffccccffff
  | 2, 13 => 0x11111111ffffeeeeffff0000ffffffaaffffff00ffffffffaaaa8888fefefefefcfcfcfc88888888aaaaaaaa00000000eeeeeeee0000000000005555
  | 2, 14 => 0xffff0000ccccffffccccaaaa8888ffffeeeeeeeeeeee00000000ffffaaaa0000111100001111fffffefefffffefeffffffff11111111ffffffffeeee0000
  | 2, 15 => 0xffffaaaa00000000ffff0000cccc0000ffffffffffffeeeecccc0000ffff0000aaaaffff00000000ffffffff00003333ffff0000ffffaaaaddddddddcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x700814154018081414407010021440704c0c0040700814124018080011401028001040583c1400407004000d401828000c40200c020040580c1400402004000940401c0c00402810020040180802004
  | 4, 0, 1 => 0x101c0c1b403818001a407010320040706014004018081417402810140040701000164
  | 5, 0, 0 => 0x1000c040a0028380e2b0e83141c04010282ea0e010a80c005070080e29002838500a0309d40407030984aa0e0101c0c1550101c480004a80c04070305141c071200018a0e0108c0011507080440610a88008030087d41c070f8783aa020e01800095
  | 5, 0, 1 => 0x703c040a002838041c030ad41c040500400a0e100043e0d5070081433002838040a030c941c070309c62a0e010286000507008140617a808142e0002541c0a1700018a021601c480050701c56000ea838442d0307d440030507c18a0b1601c52005
  | 5, 0, 2 => 0x1000c040a1ea8380407030f141c02030002ca3b110e80c1f51000c041f08a83840390f845440020507c20a0e0e018561f50700870060ba80814060a02541c22050186ea0e110183e365070280c14062838040a1a80141620078283ea0e1102868275
  | 5, 0, 3 => 0x38183e1e04a90804072289941c44038183ea0e05018281e507008740600283804430300148402050184ca0e01104001d5070a014060fa83804070010141c021700022a3f010280c0050701c0c2b1f28080e060f02541c280389c3aa0e038183c0c5
  | 5, 0, 4 => 0x3818560004a8380e450003141c22038dc3aa0e011280c0050701c0c490628380e140e83141c480300018a0e03818561f5070600e06002814040a0300141c02038008ea0e010284614503818560c04a8fc040a0305d41c460300018a0e0101828115
  | 5, 0, 5 => 0x2b008aa060028380e540003141c0a0305c18a0e0101c0c535070080e5200283804510300141c020314022a4f1101c0c4e507070001d0628389a0a0305141c020393000a0203914000950708814340fa83840040089d41c020512c00a02038503a095
  | 5, 0, 6 => 0x1d8880e0613a838040a030ad44003010284ea0e02008020050701c281e0ea83804071205141c201c8284ea420101c4c1d5070280c000f283804580300141c280387c3aa0e010700c145010b00e45002838040a0015d404072a00012a02050182e095
  | 5, 0, 7 => 0x7008142e0a283804070318141c020517c00a0b0701014005070080c1708a8380e060a1794ba0703000b8a02208180009507008b606002838045a0300141c0a030ac3ea0e20818000c507008aa060ba96404070300141c040087c00a28038184e095
  | 5, 0, 8 => 0x70e4141f00281c0c140602541c200207c2ca02038d400095070e414680fa99c440a1180141c071a80018a0203818cc655058b00e060a28080e06001914c622050cc00a2011144be1f53101c0c0030a8389a070a07541c020508c2ea0e268280c005
  | 5, 0, 9 => 0x7080141f3628380407001ad4ce220508c2ea0e0101c561d5070081406352838041903001438060003012a0e038003c1d5100880e2427283804071200141c0205000d2a04010280009501808141f002838080a0003144407030dc12a56100e4141f5
  | 5, 0, 10 => 0x7008e00600283804431a80140a20020283ea28038183e0950701c561f0ea9080e061303141c6f0300018a0e110280c6e50701c0c002f28ec44070307d444070313800a02038a400095368080e300028001c040080101c071480018a040180814005
  | 5, 0, 11 => 0x701002730fa8380407001c941c02050b82ea0e0101c8a145070700c2b0628380e061585141c020501828a0b1601c0c0050580c0e0600283808020004544022038189ca021601c52005070080c7108a8389a07000754160e0081800a07030503c095
  | 5, 0, 12 => 0x700814063c28380407031dd41c760081800a0e0101c007550181c0c000628380e063a00149a070305012a0e0101ca8145010040c0004a83838061580141c010300018a3b0101c0c1f50280802060028000602050010c6220512c00a0e01028000d5
  | 5, 0, 13 => 0x1008814062728080e06158254fa22038189ca0e100880c7c5070088c0600282c1e0703001440223d8183ea0e020043e7a503818001e04a83804061904541c22039b83aa3b110280c1f51101c0c1f0da8b00e06001e541c0205018a0a200101c0c4e5
  | 5, 0, 14 => 0x70090606002838041c0007541c22052083ea0e010044600503818561f04a8280c000602541c810508c00a0203818001050700900060028ec44073f87d47622039503ea0e0101c281d50701c0c2b00282c580a0300141c022401800a0b03818007e5
  | 5, 0, 15 => 0x708008190fa88044074393941c0203a1c00a0e40828461750700814060f283808860087d406020507cf4a0e1c8283e7a5070080e0609283804073f80141c850507c00a4d0381800095070080e54002838040a0305d41c0203a1000a201120c0c4e5
  | 5, 1, 0 => 0x70280c2b0628080c000882541c060004418a22038189c7a546808140600283844511180141c220507d18a3b1101c3e1d5070280c1f0f283838060a03141c04458043ea0e02228021f507010040a0a28800e060f86941c024481800a0b4401c0c005
  | 5, 1, 1 => 0x70080c0048a88006020087d40e000e83012a0e1c829141f51101c0c6e04a99c040a0300141c0203a4000a0343008141f501028460004a8381406158014162c038003aa0e0508c000c5070080e0647a8804407270754408e038189ca0e0101c52145
  | 5, 1, 2 => 0x5880060a0fa8380602050014ce02050182ea920101c0c0050101c0c1404a83804070f07541c0205018e2a20020043e09507008022e00288010070307d40a20020043ea0e100100200501809160a0fa808145f0002541c070318018a0301029141f5
  | 5, 1, 3 => 0xe010040c145
  | 6, 0, 0 => 0x7080442e0f84587e20110280c1f60588058070300181c98110280c276070e40e060f80181c970101c0c0063188814064a80181c2001028661f6070e40e680307d81c224b0280c1f60701c0c95000318440a1187cf4096100081406138258da630101c0c006100880e950ea51840930387c3a096
  | 6, 0, 1 => 0x5838040a03001844070009c3a0961f88814060f85d81c2007808141f60708044070fa7580602038183e0063388814060f9e98ce2011028463d607080080a0087d81c0403818000c6070880e540fa7181c070f8003a9b6070880e240fa6981c20010280c14607264440600045804070325400096
  | 6, 0, 2 => 0x4f0080e060002581c0203818001e61001c0c000602581c220387c00476010b00e0600025800201101c0ca250708814230f85181c20110e80c1f60728404070307d8cea0110280c1f63690804070300181c9f010280c1f6072780e060003181c020381800696070b00e0600031808020381800096
  | 6, 0, 3 => 0x72a00e060f8318c67d1101c0c9560708894060f80181c93038903e0064c0880e060002581c024581c4e1d607080440a11a9d8440a2f87cf409607264440a118018000e0101c520050720414060f85d8040703000126165303804070300181c22038184ea560708814060fa9181c20518280c1f6
  | 6, 0, 4 => 0x7088140613ab58408e038184e09607080440a11ab193222038003a096070800407032ad81caa110184e1160708004075487581c200387c3a9b6001080407030994ac0e010280c0061101c8a1f000258000e1401c0c1f5540080e060f82581c220512c3e0061101c3e140e82581c02050183e9c6
  | 6, 0, 5 => 0x708004060f8598fa22038183e09658838040a0300181c200101c0c1e6070081406599e981c201101c3e476072c844060fab58da020381800096000380e060a079562b00101c3e1d6070815e060f84581cae0101c0c1f60200c04070300181c20038183e6c60726044072a09d8da0e03818000c6
  | 6, 0, 6 => 0x708814680f95d81c204981c481f60708146072a07d8ac20111440c1f6070080e061587d81c200101c0cb762b088aa060f80181c220508c3eb660700814060003181c22039483e00607088a2060f80181c22052d40c276318880e244a9e981c22031403e11607080440a5a07d81c2011028be276
  | 6, 0, 7 => 0x5d81c0c1f3d02589a070307d3809607088140659a7181cba0101c0c006112280c1f0882584022400183e09607260040a0309d81c07030ac000c6318804483032558c620110280cb960700814060009981c220507c005761101ca81f00025840070307d70096110280c1f0b82581c20111280c1f6
  | 6, 0, 8 => 0x6108814c10307d81cae1101c4e1d6102ec0e06602fd81c024581ca81f6070880e1f0ea7181cbe0101c3e1d60708814060faf581c22038903ea560708004070f90181c221187c227a631838440a1180181c4f110280c276070880e240009d81c02038184ebc60708004061384581c20010194e116
  | 6, 0, 9 => 0x101c0c273d0258040a0307c000961008906060f8258440a4508c3e09607310440a0f95d81cc30101c0c006070280c1f0003181c0203800281d60713c04071207d81c22038184eb660724c14060009d81c76010280c0060708814231e9e981c20010e80c1f60724c142e0f801844071207cf4096
  | 6, 0, 10 => 0x723814060f9e98c620010280c956070800e06158318000e010040c00533888148a0307d84022039fc3e0960708044060fb1981c22038903e146102ec0e1f0e82581c20010284627607080440a6287d9620e0101ca80060708044510307d884220387c4c1d65508814060f8258c6201101d0e956
  | 6, 0, 11 => 0x100880e870f82581c4f1101c3e726070800e0659831844070309d38096100080e270e82581cb2010280c00607081920a0307d81c2064204141f60708044071209d8000e2681c0c145070808c060f831844070307d8e09607279160a0307d81c991101c48006580880e060f89581c93050183e146
  | 6, 0, 12 => 0x722c0e060fb3181c20038185600602880040a0307d81c20498280c27607010040a0f9e981c200101c3e476318880e4b0300181c0203818000d60732c04070307d81c02050180017607260440713875840ca038183e09607265260a030018440a4517c3e09607081260a1707d8c62203a54001d6
  | 6, 0, 13 => 0x4701c0c1f0002581c205181c3e1d607080040a2587d81cce0122c141f607088aa060f85d81ccd110280c1f607260440a0307d81c22050b800276070700c1f061e98160e0101c001d60708090060f831844070330000bf60708004072280181c200101c281d6100080e0659825800030101c0c005
  | 6, 0, 14 => 0x7080381f0e8319a6220381800096070880e060fa9581c020387c3a9c607088145f0f80180022038183ed2507310440a1187d84022038189c946070080e060025181cd1110280c1f6070880c1f0b84581c22050cc3e7a6111040c1f000258440a0309cf4096070800e0613b4181ccf0101c0c006
  | 6, 0, 15 => 0x70800e540f83181c220508c3e1760708004510307d81c222aa28461f6070080e290f9e981c2205018282760735c440a3407d8000e03818001e51008814d60f82581c200101ca80060708004070335581c22050b83e14607080040a0305d8ce20408280c1f6072f838060f83181cd4050183e006
  | 6, 1, 0 => 0x5808874060fb6581caa110183e116070080c1f0004580e060f801360960708914230f84581c2011200461f65883804070007581c20010283e576100080e540f82581c0203acc3a7a60700802730307d81c20110187ad8607080440a1709d8c40203818000962b08004550307d81c99110285c006
  | 6, 1, 1 => 0x1dac044070307d81c026e01c0c006110280c1f6d02581c02038004c1d61101c0c1f3319581c200101c48276070081406000f581c2205228463d6070080e000e83181c2011029b61f6070880c1f56b6981c981101ca81f607080443a3f87d81c22050183ead607080443a2a07d8000e0101c0c2b5
  | 6, 1, 2 => 0x72a8440a1187d8040703198000960122c0e061382581c2203acc3a9c607089c206000f5844071a87c000960700814230f80198420111540c1f607264440a0305181c22052d40c1f60738044070309d81c020508cd01f6072600407138758402203819be946070080e060037981c220501800dd6
  | 6, 1, 3 => 0x701c3e000e83181c220507c006960000814060002541c93038004e1d607260040a0307d8000e03818561f5000381406000315ca20110183ee4607238148a0307d9c6070307c000960708004580307d8c60e0101c0c146070110c020507d81c4f1101c4e1d60708814060fa6981c0771018000c6
  | 6, 1, 4 => 0x70800407033a5962b0110e80c1f607010040a4507d9d00e0101c0c00621038040703051804070f8003a096070804407139c99ce20110280ce662e8380e0600031962b0038183e0c60713c440a0307d81c22038903e006100080e065482581c2002008021f6070080e060faf1840070307d36096
  | 6, 1, 5 => 0x1008814ec0f82581c221d0183e7a60727916070f87581c930387c281d60708814060f9a981ceb0101c0c14607080440a11ba981c8e0387c3a7a63188004074a87581c4f1101c8a1f60700814061e85d81c02038183ea56070880c27089e981c040122c141f6000389a070300141c201102846b96
  | 6, 1, 6 => 0x708044ed0307d8440a450184e0962c88004070307d81c22708187a1761038c0e060f82581c2203819041f63388044510307d8160e0101c52006072f8040703001840020381980bf60724c0e450f8018c60e0101c480060722c38060f83181c81050183e7a607081020a118f581c221c2280c1f6
  | 6, 1, 7 => 0x700814060fab58da22038c03e006072a804060f8459dc0e0101c0c0065908914060f82581c4f1120c0c1f60708814060a27181c220508c4e7a6072f80e060f83181c02008183e7a607080440a0f9a581c204981c4e1d607088148a1987d81c070307c00d06070880e1f001ad81c994981c001d6
  | 6, 1, 8 => 0x101c0c000a02581c4f1101ca81f60726044070f87581c39038183e7a607080443a0f8758c622050192a7a6570880e061382581c0703000280c6070080e060a02581c85038183e0061101c0c1f4e02597c02038183e0962e8800e060f97181c200116c0c1f6212c0440a0307d81c20011680c1f6
  | 6, 1, 9 => 0x10088461f0882581c220307c22da607088e0060f80181c22218d43e0060700838060f80181c024581c521f60588058070309d81c20268280c1f60724c0e540f8018440713874f4096212c044072287d80602038183e7a60724c14060f85d962b01101c3e47607080040a2f87d8160e10010141f6
  | 6, 1, 10 => 0x701004070305181c02038903e006070880e14138758ce20110183e116788880e060f82581c027801c0c0061008814231e82581cd40387c001d6101880e060f98581c22050183ea560708814060009d8ce20111540c1f60713c44074387d81c204981c8a1f60708044ef0f84581c220387c8e7a6
  | 6, 1, 11 => 0x4c0880e061382581c220508c3eda607089ea0a0307d8000e01018001150727804070305181c2003818280c60700858070305181c220512c3e7a6100080e060f99181c22039140027610088145f0fbd18c62011028661f6073cc440a0307d81c220307ce211607088a2f20307d81c4f010280c1f6
  | 6, 1, 12 => 0x708004e1030f581cf8050183e006071f444070309d8ce2011028461f60708126072a07d8160203818000960708008020500181c86038183e0c610088be1f0882581c220508dee1f60708814060f8518160e03818000c636838040717001844f6050183e096100080e060a02581c02038183eb66
  | 6, 1, 13 => 0x7088aa8a0309d81cc41101c0c1f607088142e0f85d81c22038003add600038040a1180141c200e018000c61028c0e060f8258c6201101c0c4e63183804070300181c22039143e14607080080a0f83181c227d0280c276070080e060009581c200101c0cf96430080e060f82581c22038183e8c6
  | 6, 1, 14 => 0x3683804070305181c991101c8a006070880e1f0ea6989e22038192a9461f888148a0307d81c070307c189c62b088aa060f9e981c220395000276070880e520f9e981c22288183e7a60726444070a07581c02050183efb610010040a0f8258840e0101c0c2660708814060b89d81c220387c00726
  | 6, 1, 15 => 0x7009c20a0300181c980101c3e1d60708004190307d81c020381966bc6100700c1f0602581c8b038183e0c6000380e000e8314000e1101c0c6e50101c0c1f4e025844073f87cf40960708044072289d81c2011029f81f607088141f2b9e9844072a07cf40960708914061384581c20112000c276
  | 6, 2, 0 => 0x8188814060fb7981c20114083e1160708814230fb1d81c201102a021f6070081406001e981c0711818000c6070880e24139e981c4f1101c3e1d60700814060faf181c81052280c1f6070080e060017181c20010280d0061101c0c1f7f82580002038003a095073f844070307d81c20110183efd6
  | 6, 2, 1 => 0x700814060009d81cb0010280c0060708044830309d81c2205228462760700914010307d81c200101c5200601a1804070307d81c02050b83e006070880e540f85181c207c0280c1f6588380e06000318040711818000960701c0cb3061e981c98110280ca96058085807030019ce201101dcc1d6
  | 6, 2, 2 => 0x70804455118f581c220387c0075631888148a0325581c20578280c1f658ac044060f8458040a0307cf40960726444072a00181c201101c3e726072c8448a1187d81c02458040c1f6073e014060f85d81d04112280c1f6588080e060002581caa110280c276070280c1f061e980407032ccf4096
  | 6, 2, 3 => 0x33880040a030f581c201108c7a1160101c0c001302581c2205018009c6100880e060f93984002038a43e096828080e060002581c22050183e7860003840040087d41c07030004c0c60708044073f89d93e22050183e0960101c0c000602581c20038a43e0c6580880e0613b658400401808141f6
  | 6, 2, 4 => 0x708044074389d840220381a0c946070880e140ea7181cbe050183e0c60180916070307d84407032cd380960700814060f85181c20378183e0c60101cbe06000258162c038183e006070800e060f97981c7d1101c481f64c0080e061382581c205d8280c1f60708814062807d8000e0101c0c145
  | 6, 2, 5 => 0x38183e000602581c20010280ca764981c0c001382581c99010280c00607089ec060f84581c2084238141f607080040a1707d8c62203a543a7a60708004072a40181c200381a0e0c63388044e1030f58440a0307d38096212c044070f875962b011028461f6059b404070300189e22038184e096
  | 6, 2, 6 => 0x1000858071487d8c620038192a0c62b27c44550307d81c22050183f0a6104240e060f82581c202681c3e1d60708044070f9d584022038189c9561101c0cc03d2fd81c2205228961f6070880c320f84581cc40101c0c1f60101c0cc0000258000e010700c0050583840010307d81c20470183e116
  | 6, 2, 7 => 0x713c04070f87581c201120c481f64f22c0e060f82581c81858280c1f64981c0c1f0a025816200181c0c1f60708814db0f9e981c2047028461f60700c04070300181c20050183ed060003804071200151c070307cf40960708008020f84581c220387c3aa5607080040a032b181c22038004e1d6
  | 6, 2, 8 => 0x708a1c0a0309d81c220387c281d6070080e060f87984093038184e0962b088aa8a0307d93022050184e09607088a28a0307d932930381800096070080e060039996222038183ed2607088145f0f9e981c0203818006163193c440712255a0a22038184f0d6070800802050f581d0c1101c0c006
  | 6, 2, 9 => 0x1008874060f82581d121101c0c2760701c0c0013a6d81c200101ca82760744404070300181c20010040c0060708044ed4387d81c20110cc3e1160708900060f80181c200101c3e7260003840390507d6202011028661f6072840e060f83181c22052283e576100880c270882581d0f110183e116
  | 6, 2, 10 => 0x70080e1f0ebed81c20114500c1f60727c44060f84581c20008183e0c607080440a11c4d80a20010040c1f6070080c1f089e98c60e010280c00607008148a0300189e22038903e0960008006020507d44081050183e09631880440a2587d81c20010283e0d605aa058070307d93022038183e096
  | 6, 2, 11 => 0x7089f40a0307da200e0101c0c0060708045160344d81c2203a103e0061000c04070300181d15110280c1f60708906060f80181c0203818560c60702914060f8318003b1101c0c1f50700814061e9e9840220508c4e0960101c0c000499581c22050184eda61000802060f82581c7d1101c0c1f6
  | 6, 2, 12 => 0x1101c0c141382581c22708187a7a6070800407800758048b050183e0960700814230f9e984003038183e0c6070880e7f0f80181c22039503e0067388044070330181c20038183eb860708814060f85d8ce20110280c27621038040a030019a8070307c000960722c14060f8318040a450183e096
  | 6, 2, 13 => 0x100880e1f2382581cb00101c001d62103804072280181c200381a2e0c6070800e0613a6d81c203b0040c1f6070080e061580181c981101d521d60708914060f84581c20112000c1f6818880e1f0eb7981c02038003a7a600038040a1700141c9f11028461f6070880c1f08a7181c020387c3abc6
  | 6, 2, 14 => 0x708912060f80181c20110183f1c60008044070313941caa110183f1b6100b00e060f9e5804070f874f40960701c0c2b0f83181c2270bd80c3d6070080e060fc69840020381a2e096070880e870f801840220517c4e0960708014060fc6581c070f874187a60708004070346181c02038004e1d6
  | 6, 2, 15 => 0x38040a030514000b1601c0c0051008814060fc7d81caa110280c1f6072604407032dd8c60e4701c0c006070880e000ea7181c201101d081f60701c5c060003181c93050183e7a60708044830307da3c22038183ede68e83804070300184022038912a9460708814230fa7181c02052280c176
  | 6, 3, 0 => 0x1101c0c1f4d02581c02038cc0c006072f80e1f0e83181c020387c281d60708044073f87d81c07030ac3e0060713414060f9e9932220381828096070080e300300196022038183ed960700814060002581c020381801206318804451032558040717018000960708176070f8758440703001ba096
  | 6, 3, 1 => 0x70080e350300181c20011180c1f6058801e070307d81c22038d00c2760703c04070300181c070307da07a60726404070007593002038183e096072c8448a0309d81c200101c0c2b60708814db0fa718000703000180951101c3e1d4e02581c98110184e116070080e450f801844070348400096
  | 6, 3, 2 => 0x10088141f2b82581c9811028462761101c0c950025181c021c0280c00661088aa8a0307d81c20408183e1160708044890307d81c7d0101c0c1f60708044069184584022288183e0960700814064a80181c029101c0c00607088148a2f87d89e22038183e096073c4440a1187d81c201101d0e1f6
  | 6, 3, 3 => 0x70080e540f80181c2005018000c60700814060f85d81c02160280c0060708044231384581c200387c3ad060708004480307d81c201108d4e116058800e060f9f981c022aa280c1f6070080e06001f9840bb038184e09658ac0440a0309d81c02038182925607490440a0309d844060f80022096
  | 6, 3, 4 => 0x700916060f845930220389c3a09607260440a030018000e0101c0c1e507081020a1187d8c620110192a116100080e060f84181c02450183e1160708004800307d840020501800096100880e241382581c22050b83e7a60700838060f9e981c2003818561f605880580a0307d81c9e010280c006
  | 6, 3, 5 => 0x318880e064aa9581c20950280c1f607009160a030f581c22948183eda60708004011187d81c200101c0d286072a0040a0307d81c02038183f276070080e240f9e984407030513809611028461f000258400a0307c180960708045260307d81c02052280c3d61102846680f82581c020381800cc6
  | 6, 3, 6 => 0x100880e064aa518c620110284695607089c28a030f581c200120c0c1f607008148a1187d81c20470280c2763388814060f80184407034b04e0964c08814060f8258c62011028be1f6072f8041c0307d81c20010703e1d607089ec0a0309d9ceae1101c0ce669583804070300181c2011029ac1f6
  | 6, 3, 7 => 0x58ac044072a09d81d121101c0c1f6000380e060f87941d2d0101c0c1f60708004073f87d81c7d110280c1f6101340e060f82596002038183ed960708914060fb9181c021401c0c2760718804070300181c0245828461f63183804070007581c02050040c0060708a1c0a0307d81caa010280c1f6
  | 6, 3, 8 => 0x724c148a0307d8160e0101c0c1460122c0e1f0e82581c22050183eda6070880e54139e981c4f038183e0c6070880e1f391e98840e0101c001d60722c0e1f0e831844070307d4a0960708008020509d8440a2f87c000961101c0c001382581c201112c3e116070880e240fa7184407340184e096
  | 6, 3, 9 => 0x708814060f9c581c070307cbc7a633880440a0307d8000e03818560c5070800407034b981c0203818cc0060713414060fa7181c20010280cea60588110070307d81c22038184eff60700910070300181c20010280cb960726044070335581c2011029de1f6278080e060f82581c200101d0e1f6
  | 6, 3, 10 => 0x3193c440a032558c622038912a006070081406139e981c930387c3a7a6074c1260a0f80181c201107cae116070880e060fcbd804070300012bf60708044e1033a981c7d1120c0c1f63388814060f85d8440a0307d5a09607080440a1989d954220307c22096070080ee203001844070307c28096
  | 6, 3, 11 => 0x708004060004581c2011028fe1f60003804072280141c4d0387c3a7a60101c0c1f7d82596022050183ed960708004071489d81c02038003a09607080440a1e95d8ba0e0101c0c0060003804070a07541c9f110280c276000380e061580141c070307df60c60726044071209d81c2040b840c3d6
  | 6, 3, 12 => 0x5883804070305181c2011029d81f60708045330307d81c200381a000c60708846680f845976070307c0009658cc844070309d81c2067008141f62b08044551187d81c020388c0c14610234040a0307da0a02038183f0d60708044511187d81d31010280c1f6072f80e060f8f981c020381800bc6
  | 6, 3, 13 => 0x2788814060f825844071207c0009607080440a4387d804070307d78096100080c1f0882581c22050184e9c6072f916070307d840020381a0009607088148a1707d8162c038183e7a6100080e064aa5181c0703000187a607088461f0004581c7d1101d0e1f60701c0c1f062f181c200307c220c6
  | 6, 3, 14 => 0x1101c0c1f1309581c22053c80c1f6072c00e060003181c2001028460064c0880e065482581c20010280cb36070080e950007581c0203818012560726044060f84584134038183e096070881423000f581c20050187a0c60101c0c003d02581c02458700c1f6070080e060a03181c220508cd03d6
  | 6, 3, 15 => 0x100080e069b8258000e0101ca8005070800e060fcd981cbe0101c0c1f600038040a0305d40e060f830f4096070880e340307d80407030004e096580080e0600025844070307d6c096498280c1f0002581c209824c141f60101c0c0004c3581c22038183f3561000814061e82581c020392c0c006
  | 6, 4, 0 => 0x10089c2061e825840020508c3e0960700814060fb6981c20114e80c1f6072f80e0600031816201601c3e1d60727804070007581c20038003a0c60700858070007581c024581c481f60708044060fce5962b01101c4e1d60708014230f83181cae1101c0c276014e00e060f82581c201102a041f6
  | 6, 4, 1 => 0x701c0c1f0a03181c981101c001d607490440a0307d81c20038183f3c6580880e7f0fb6587622038183ed960708004074807d96022039503ed963188044070328981c22050183f3b61101c0c004e02581c9811028461f6100080e000e82581c8e050183e006070083806000318443a0307cf4096
  | 6, 4, 2 => 0x72640e060003181c222a8183ead60713c44072907d81c4f111440c1f60700814730307d81ca80101c3e1d60734c440a03001844070307e7ed965f01c0c1f06025804070307c280960708044834387d840070f87418096073e0148a0307d8ce20010280c1f610088aa060fcf981c201101e7a1f6
  | 6, 4, 3 => 0x7080720a1187d84022050192a946070800e060fd0184093050183e0960708814231e85d81c204701c4e1d64c8080e0600025930220387c3a09607280440a0307d81caa112280c1f6318800e064ab41962b0112000c1f60708004060fa4581c0203818005763e8880e064aa5181c04010283e006
  | 6, 4, 4 => 0x7080445f0f84581d420101c0c006110285c1f0002581c22a08280c006070280c1f0026d81c7d1101c3e1d60713c44071209d81c227b0280c1f60701c0c1f2f27181c20408280c276070880e450f9e981c22400183e7a607080443a0309d81c1c0307c000c610008145f0f82581c220307d5a116
  | 6, 4, 5 => 0x4908004070307d844070307e860960708814230fab581caa1108c3e1161001c0c1f6802581c021401c0c1f62b080440a1987d81c20010040c2760708814330f80181c2205018641f60708814333407d8160e0101c0c006110280c001382581c22050c03e006070080e060036581c22050183e2f6
  | 6, 4, 6 => 0x70800455030f581c22050183f466072c8048a0307d81c0203818281e607009160a0309d81c4d0387c3a9c60708814350f80181c20010700c0060708914060fd158000e1401c0c2750708072070309d81c22418183e7a60708288060f845962b01101cfe1f6588ec44070307d81c02052280c276
  | 6, 4, 7 => 0x70880e060fbfd81c201101c4e476070800e067c83181c20010187a116070091607a387d81cae0101c0c2760701c0c00060f98440a0307c28096070880e7f0f9e98c6200101c489561000c04070309d81c22039503e7a60713c44060f84581c02038a43e0060708006020507d84022418192a946
  | 6, 4, 8 => 0x70080e270e9e981d0f110280c1f60708870060f85d81c201120c3e1d6070800e06a407d93222050180009610088142e0f8258c60e03818000c607080040a032a581c200101c480060708014060fa6d81c3b1101c0c1f61000838060f82581c930307c001163e8880e06138258000e011040c005
  | 6, 4, 9 => 0x100080e240f82581c201102896276100880e874aa519620e0101c0c00607008145503001960220387c3ad960713c440a1187d81c20038903e0c60708004230f84598822038183e09658ac0040a0307d8162c4581c0c1f60708a820a0305d81c2203a1c3e7a6318080e06000258c64f1101d2a1d6
  | 6, 4, 10 => 0x278880e1f0e82581c220389c3a9c607080042a0307d81c9303d243e006074140407030018840203818000960701c0c0006171916070307c180963188044074a9c981c0205018001160727c440a0307d984b0110280c1f60726044071207d81c930508c3e00607080040a118f58840e03818000c6
  | 6, 4, 11 => 0x10089060613825926070f8003a096070080e06001e581d4c110183e1160752c448a0307d804070307e58096758080e060002581c20498183e116070080e5f030018160e0201c0c00607009ec0a0307d81c200101d661d60588058071487d81c201101c0c4e60708814060fd2981ceb03818000c6
  | 6, 4, 12 => 0x100880e1f3902581cd70101c0c0060708914060fb6981c020381a507a62b08044550309d81cae110280c2763180858070300181c20115340c1f60708044072909d81c20111440c276100ec44070307d81c22050183e9c6072f8040a0307d81c02038b80c1460583858070300181c991101ca4006
  | 6, 4, 13 => 0x4981c0c1f3d0258000e03818280c5072380e1f0007581c0203819800061000858071207d80407340183e09658ac004072a07d81ca80101c521f6070880c00138458000e0101c6a005100880e541382581c02050180014681c1444070307d81c221707c001161f88814060f80181c07340183e0c6
  | 6, 4, 14 => 0x708874060f80181c20115403e116102ec14060f82581c20010285c006000080e060a02541c22402280c1f6110183e113d02581c2049828461f6000384407030dd41c0203818014f60708886060f80181c0703000180962108814060f89981c222087c001d607538448a0307d8440703254f4946
  | 6, 4, 15 => 0x7080040a0344d88422039143e2660708814233409d81c220381a509c60708045333f87d81c22038183f5260734c4407000758402203a1c4e0960003808020500149a070307cf4096070080e540f9e981c204981e921f6318880e330300181c81050183e0062100858070300181c20110194f516
  | 6, 5, 0 => 0x70880c1f0a0458408e038192a9460003838060003141c220508c00276070804553030f581c02008183e006
  | 7, 0, 0 => 0x5883844070307cf4e000708126070309d81c220387c00260eb838440a2a8183e7a7072a84022050183ee630713c04070307dc000e4c088140613b0001c994981c0c00607080040a0307c00e0e100880e060fa51cc60e1008814230fb838402205228461f70708044071207c4ee0e110280c1f000f5c1cba100080e060fb98c44070307cf4097
  | 7, 0, 1 => 0x741444070307cf4e63070880e060f851c000e1008874060fb0880e060f998000970708814060f844f4f2b100880e060f825c1c203b00814060fb8816022038183ed9700038408e0387c3ac42070880e060009dc1c981101c3e270eb8001c20110184e116070880e060f801bce201101eaa0613825c1ceb1024c0e060fbd501c201101c0c1f7
  | 7, 0, 2 => 0x70880e5f0307cf4e001101c0c273d0258c60e4c8880e06003800440a0307c0009658838408e038183ee0e1008814060fbd1c1ceb1101c0c0013b98c40220387c3a097588384002039503ee000713c44071207d81c2203b6c0c1f3d3838408e0388c0c1f7000384081050183ec0e1102914060fab5c000e4c0880e060fb03986200101c0c1f7
  | 7, 0, 3 => 0x735c44070307cf4e0e1008814060fd15c000e0102914060fb03840220307c22097072644022038903ee42070880e060f851c160e0101c0c1f3d38384022038192a9470708126070307c12e0007080440a1189d81c201101eac0613b88044070307d52097318384022038184ee000708004010307d8404f1101c0c1f04bbac44070307cf4097
  | 7, 0, 4 => 0x708044e1050184ee0e758880e060f851c1c2203819801f3d398c40220387d2a1d70708814060f8f42ee00070880e060a09d8840e4c8880e060038001c02458280c1f6ac0384022050183ef5707080440a0307dc1cb21000814060fb8001c201c81c0c1f6880804407198183ee00073500e060f80184093038183e0004b800c620110280c956
  | 7, 0, 5 => 0x73ad32220381800e6d0713c44070307dc000e100880e1f23b02c1c200101c3e1d7100880e066007d7ee630713c440a0307dcc60e1101c481f0038384022050184e7a70008044071387412c0e1101c0c1f3d53dc0020018080e060fb0384407030004e097075644022050183ee63100880e4b0307dc1c200101c0c1f06b9081c201101c0c277
  | 7, 0, 6 => 0x70880e060f85012e6d318880e060f9e9c1ccf100080e060fb99c1c20110280c1f7880389e22038183ee6d0724c0e060f801c1c20114a414060fbc144022038183f0d75888044070309c12e0e102c0440a0309dc000e0101c3e1d3d30001c200101c0d1760708044060fa5422e201101c460613825c1c2011028461f04b83ab4201101c0c1f7
  | 7, 0, 7 => 0x726444070300012ed3100880e060f825c1c2011028461f4ab8001c991101c0c1465883804070307cf4f1e070880e060fa71c44070307c001404b8880e060fa54f40978288044070309c12e0007081a8070307d8000e0101c5c060030384002038183e94700038440703001bac0007080440a2587da5711100880e060fb8380407118183e7a7
  | 7, 0, 8 => 0x1018804070307c12e0e1101c46060fa71c1c22038180027733d701c93038183e0070000004070300012a201101c0c0013825c1c20110280c1f8db8001c980101c0c1f6588396002038183ee00000380e0600031440220397c0c2704b8001c220387c3a9c61101c0c1f9f9e812e0e0101c0c1f061e9c1c2203d6c0c1f3d38001c22038183e9a6
  | 7, 0, 9 => 0x8044072a07c12d5d0708004070307de3a0e100880e520fb8804407033004e097070881455450183ee6d0708126070307dc005610088aa060fb18c1c200101c0c2775883844070307d38f1d0713c44070307dc000e10088a2060fb2c41c200101c3e1d707080440a0307db4e007388044070339981c9910088140613b8001c4f1101c0c1f6
  | 7, 0, 10 => 0x368384407030004ee0e100080e060fb79c1c20110280c1f6eb83844076d8183e9c70708004dc038183ee6d070880e2e0f801c4022038183e1404b9581c22050183e7a707088148a0307c22e0e1008814800307dc1c20010280c1f1eb8001c220307c00116075384022050183ee0e5f0080e060f831c000e10088141f2bb03840020387c3a0c7
  | 7, 0, 11 => 0x318384407340183ee0e1101c0c1f00095c000e4c0880e270eb0384541052280c1f70708004070f8003ae0e1008814060fa51d32201101c0c0004b8384007710183e0c7073c44407118183ee6d1101c0c1f3d025c1c20113840c1f1eb8384022050183ed87071f444070307d28e0007080040a0300181c2203d780c1f3d38001c201101c48276
  | 7, 0, 12 => 0x5838048b038183ee201101c0c1f2b825c1c981101c460613b8004002050183e096001096022038183ec42070880e060f899e0622038183e7a04b83844070309cf4de7073ac4002038184ee00070880e060a2718000e11028461f0035701c204981c0c1f73183844070307c00e000708014060f8319620e110280c1f3d38001c220508cd01f6
  | 7, 0, 13 => 0x880e1f0007412d1d07080440703401c1c201101ec01f90383844e1050183e007070880e2e0307cf4e201101eaa060f825dd00e100080e060fb83a22201101c0c2770708044070307ebeeb10726044070309dcda0e1101c0c1f0a39741c20038183e0c7000393022050183ec00318880e064a9e9a200e1008814230fb83840bb038183e097
  | 7, 0, 14 => 0x18c408e038192ac220388c0c1f00025c1cb21008914060fb8384022050183ebf7000384407030004ec220388cd0060f825c1c200101c0c2704b8001c22039a00c276100880e060f825b2e0e110280c1f001e9cc60e10088140613b8384022052280c2773683932220381800e00070809a070307d8da0e100880e2e0fb8384022050183f007
  | 7, 0, 15 => 0x588880e060f80012e0e100880e060f895c4407032cc3e7a04b82c1c200101c521f7072f84002038183ee0e110280c1f0009dc402203819be2704b8396022050183e007318384002038903ee0e9908044070309dc0063100880e950eb2c41c205181c0c1f70003844070307d4ac0e1008906060fa51c1c201101c0c27b0b98c1c22038192a007
  | 7, 1, 0 => 0x318389e220387c3ae0e100880e270e9e9d6263100880e064ab838048b0388c0c1f7828880e060f80012eee0708004070307dd620e1101ca81f3d380040220381980bf6318804407118192ae63100880e5f0307dc000e278080e060fb038402203d580c1f700038048b0387c3ac0e5708044070309de200e100880e0613b838402203b580c1f7
  | 7, 1, 1 => 0x1101cbe060f80012e0e100880e870fa51c1c20580880e270eb83840220508c661f7075884022038183ee000708814060fab5800204701c0c1f04b1081c201101c0c1f74c0880e060f89c12e00072a844060f84581c22039a00c1f04bac41c024581c0c1f70003844070307c28c671008814060f8f5d62205808814060fb8880e060f8004c097
  | 7, 1, 2 => 0x7264440a0307c00e0e1008814060fc35e3a0e4c8880e060038384022039503f0070003840220517c3ec0007082c8070307d81c9e100080e0613b98c1c201101c3e72707080042c038184ee0e5908814060f9e9cc6201101c0c1fa7b838402203d543e5770700916070307c18e560727c440a0307dc1c20020080e0613b83ac620110280c1f7
  | 7, 1, 3 => 0x70804407198184ee201101c0c1f96025c4022050183e1104b8384022055940c1f70708044f6050183ee0e10088140613825c1c20013c00e060fb8384022038184f2070708004070309dcce2203819801f00025cc60e0101c0c1f003ac44022038183e0970003804070307df6c0e1001c0c1f4ab41c1c20110280ca70fbc741c201101c0c277
  | 7, 1, 4 => 0x3930220381952c0b070800e060f831c01031101c0c1f6f303932201101c4e1d700038040703000f4c0e9824c0e060f801c1ccf1101c0c1f3d38001c4f110280c1f62103804070307c00e00070880e240f8018000e0101c0c1f5e30001c20010183e11607080440a0307d58e00070800407034018160e100080e060039581c22052280c1f7
  | 7, 1, 5 => 0x7080443a0307db2e000701c0c1f061e981c20110280c9513b8001c020381800276070804407b38184ee00072c0040703001816200101c0c1f04b8001c22038183eb6600039260a0307c00c6d0708004070309dd620e1102914060fb83844070307cf4947000384002050187ac0e100880e060fd99c4022039a00c1f04bac440b01101ca81f7
  | 7, 1, 6 => 0x708044072a07c4ee0e888880e060f801c000e1101c0c004e30001c200101c001d6070804407760183ee0e100880e1f0eb75c000e10089c2061eb0001c2001028461f6070819c02038183ee000101c0c1f3d025a06201101c0c1f6cb8384022039503e7a76b88044070307c12e0e1101c0c1f00399c1ceb0101c0c1f0038384022039fc0c1f7
  | 7, 1, 7 => 0x708044070307ed0e420708004070307dc1c200138414060fb958c620110280c1f707080440a0309dcce00072f80e060f8318000e0101c0c1f0a318c1c22038184e7a70003840070f87418c630708814060f801c1c22052280c1f00383840020388c0c0075883844070f874f4e0e100880e1f0ea51c000e102ec0e060fb038402203a1c0c1f7
  | 7, 1, 8 => 0x708004070300018e0007264040703001a200e1101cd0060fb8001c981101c3e1d607080040a0307cf4e0e1001c46060f831d6311100880e060fb838440a0307c7a7a70708004070307cb8e22038183e0004995e3a0e100880e240fb80044070307d380960008004070f87412cb107080040703001c1c209824c0e060fb83804070307c00097
  | 7, 1, 9 => 0x708044070307ed2e0e100880e1f80075d62200101c0c1f04b83930220388c0c1f707080040a0307c4ee0e102c0040a0307dc840e110280c1f00398c1c200101c0c9575883840070307c18e200101c46060f825e560e100880e0613b838409f110280c1f705880042c038183ef10070880e060f801c1c20110183e11a8b8001c20498280c1f6
  | 7, 1, 10 => 0x2103844072287c00e63071f444070307dc1c20111540c1f08b839d622038184e7a70735c40220381a2ee0e100880e1f0eafdc4002038183e0c04b8001c220501800276588393022038183ee0e4c88044072a07dd620e1008874060fb83844070f8003a7a7100880e060fda812e00070880e060fcb18000e110285c1f00318c1c201101c4e1d7
  | 7, 1, 11 => 0x727804070307c00e0e1001c0c1f00031c1c021601c0c1f00388044070307e2e0970708a520a0307cf4e0e59088148a0307dc1c040101c0c1f00383840220381a301f707080440a0307d38e201101ec0060f825c0022050183e7a04b03844070f8004e1d7072c044070f8003ae00070800e060fb4184022038184e094a3c144002038183e097
  | 7, 1, 12 => 0x70880e060f80240e0e4c880040a0307dc840e1008814060fb8880e2e0307c0009707080440a2a88c3ee000708814060f85196220580880e1f0eb8395c201101c0c1f70026044070309c12c200101c0c1f00025c166d100080e060fbc741c22038183e007100880e060f824cae0e1102914060f85dc40020397c0c1f04b83840390388c0c1f7
  | 7, 1, 13 => 0x3183844071207cf4e0007264440a030018000e10088142e0fb03840220508c3e117100080e066007c12e0e102380e060fb41d840e1102914060fb8384407198183e0070003840020e0183ece707080440a0309dc1d63100880e1f0eb8384407199a00c1f72b080440a0307c12e0e1101c60060f801c1c22038184e7a04b838440a0307c00097
  | 7, 1, 14 => 0x708044071387412e0e1000c04070307dc000e100080e240fb0393020110280c2773683804070307c00e0e1101c6a060f801d6220110280c1f04b98c1c201120c0c1f70708814060f9e9b4e000731044070307d8840e100880e450fb83932220387c001d70708044070f8761ae003183804070300184022038184e095fbac41c201101c3e477
  | 7, 1, 15 => 0x389e220387c3ac0e0101c0c1f3d379c1c200101c0c1f73383ada204701c0c1f7070880e060f8524ae000122c0e060f825ad80e100880e060fb8384438050183e0070708004070307cc2e0021038040703001a3a0e100880e060fb83a18201101c0c1f70003916070307c18c0e1008ad60a0307dcc60e100880e540fb838440a0307d2a007
  | 7, 2, 0 => 0x100880e06138261ae0e100880e4b0309dc1c22038184ee63d3838402203a544e1d7074444002038183ee000724c0e1f0007581c4f1101c46060fb98c9e22038183e097100880e06139e812e630708044074387dc1c201101c0c1fb7b880440a0307c0009700039d6020381800c0eb708044070307dc1c20278880e240fb8804407170183e097
  | 7, 2, 1 => 0x3926070307cf4c0e1101c0c1f6f271c000e0101cd0060fb03840220381a501f707080440a1187caee003188044070337d9620e100880e520fb98c1c20010280c1f7000384022039504ec0e4981c46060f801c1c200102914060fbdc01c22039a00c1f7102c044070309c12e0e1102914060f8f5c000e100880e1f3932c41c4f1101c0c1f7
  | 7, 2, 2 => 0x5898d6022038183ee22038183e7a04b65cda0e1101c0c273d383840220389dcc1d73183844070f8003ae00071340e060f9e9a200e100080e060fb8001c020381800096070804438050183ee205d81c0c1f04afdc0000070080e060a28001c220307c227a65888044072a07c12e0e10009160a0307dd620e4981c0c1f003cac1c22038183e007
  | 7, 2, 3 => 0x708044060f845c8e99100880e0613825c840e1101c3e000eb9581c20110183e1170708814060f9e9bce000708814230f9e98000e10008140613b3941c20110183e1170003840930387c3acb21008814060f825c1c200101c3e1d3d383ae420110280c1f700088148a0307c12d710708044070307dc1ceb103280e060fbb9c1c201101c0ce67
  | 7, 2, 4 => 0x7089c20a0307cf4e0e100880e060fdcdc1c20110280c2754b83844070307ccc00707080440a0307dd4e00070100407030019620e1024c0e060fb8001c22038004e1d607080440a0307d72f700708044070307dc1c200101c5c0600383840930388c0c1f73188044070325528e00070080e064a80181c200101c3e270eb83840b00101c3e1d7
  | 7, 2, 5 => 0x70880e23030004ee0e1020414060f8f5c000b100b00e060fb0001c9e0101c0c006070880e23340184ee00070800e06000318000e010b00e0600318c1c204701c0c1f70708044070f87538e001101c3e1d3d025962eb580880e060fb8384022038184ed978e8384002038183eeb10708044060f845c00b1580880e0613b1081c22038183e7a7
  | 7, 2, 6 => 0x100880e069087c12e201101c0c1f04a51cda63278880e060fb8001c981101c0c006070800407198183ee63070880e064a9e9c1c201101c0cc04a38880e230307cf4097588384407030004ee22038183e0004afdc1c20010280c1f04b80040020381800096210396022038183ee0e100080e060fc81cac0e1008814230fb88044070307dba097
  | 7, 2, 7 => 0x708044060f80022e00070880e450f80181c20078080e060fb83844070f8003a0970726440020387c3ae420708044070f875c000e540080e060fb08044070307c137475883840220508c3ee00070880e1f0a07580020038183e0c04b2c444070307cf4097818384022050183ee0e110280c1f139e9c1c2270bd814060fb8396022050183e7a7
  | 7, 2, 8 => 0x100880e060fc0012e220397c0c1f3d025c1c991101c460600388044070307d2a947001b41c020381800c20110280c1f04bd1d620e1101c0c1f0a3839d6204701c0c1f707080040a0307d2ae00070811c070309d8000e4c8880e000eb0013022038183e096070880e230307c28f051101c0c1f3d025eba0e0122c0e060fbb9c1c201101c4e1d7
  | 7, 2, 9 => 0x7080440a2a8184ee0e1008814230f801c1c20110280cb30fb8393c20010280c1f7070880e1f4a8003ae0e1101c0c1f00495c1c20010b014060fbac41c991101c0c00707080440a119a03ee22038183e003d025c1c200101c0c1f3f383930201101c4e1d73188044070309c12e00071f444070307d9ce0e1008814060fbac440220387c3a097
  | 7, 2, 10 => 0x72604022050183ee0e10088140613845cc60e0101c0c1f3d388044070307e6e0970003844072a07c00c0e6b880440a1187dc000e110280c1f0bb0880e060f8004e097580880e060f80012e0007088aa8a0307da3a0e1008814060fb8393222050183e7a71101c0c1f000261ae20110280c1f1e825c1c20110280c1f9f38384407258183e007
  | 7, 2, 11 => 0xb188044070307c12e0b0708004070309dc000e1101c481f3d33ac4022038184e0975883840020381a00e0e100880e5f0309dc1c20110280c2789bcac1c200101c0c1f7100880e1f0007412e00071340e060fa7181cb2100880c1f08b8001c22450183e116000384022400183ec0e8288044070309dc1c200101c0c1f6638880e066007cf4097
  | 7, 2, 12 => 0x7080048b0387c3ae0e1101c0c1f0015dc000e0101c0c273d30001c02050183e006000384022418183ec0007088148a1187d81cd7100880e0613b8384407340183e577074104022050183ee0e1018804070307dcc60e1101c0c1f4e3839ae991101c0c0073183840020387c3ae0e100880e060fa95c1c220388c0c1f5b38384002050040c1f7
  | 7, 2, 13 => 0x8e8384022039503ef03070880e060fb79cc60e1101c46060038001c201101cfe1f60708044070309e9ee00580880e060fb6581c2011458140613b83a0a22038183ed97070804407033004ee991101c0c1f00025c1c22038183ee63d39b44022038183e947073ac04070307cf4e003193c44070325581cb21008814230fb8001caa110280c1f6
  | 7, 2, 14 => 0x31839e222038183ee00070880e0613a718c60e110280c1f3d3838440a450183e7a7070800488038183ee000708004071387581c22050183e7a4e38880f600307cf40973188044071207c12e0e1101c0c1f00365c1c93038b80c1f0038001c22038183ec7607080440a0307d5ae0e5508044060f845c1c227082914060fb83a2222038183e7a7
  | 7, 2, 15 => 0x7088148a0307c4ee0e100080e230309dc1cb01102914060fb838402203b140c1f7070800407710183ee00070800407032cd81ccf100880e230fb9b4c6201101c0c2770731044070307caee000708194070307d81c02038183e7a04bac41c201101c481f7073ac44070307d38e00278880e060f82581c220387c3a7a6f38001c201101d0e1f6
  | 7, 3, 0 => 0x38440a0309cf4c0e100880c1f1e845c1c200101c3e1d04b8001c8e038183e0062e8384002038183ee0e570880e060f89dcc6201101c481f4ab83840222a8183e3d707080440713aa43aeb10708004070309dc4022038192a2704b88004070307c12bf78803844070307cf4e630726044070309ddce201101c0c1f4a380126070307c00096
  | 7, 3, 1 => 0x318880e060f80012f1d58ac044070307dc1d75100880e060fb8380802038183e7a78183840220387c3ae0e1101c3e270e9e9c1cb01101c3e1d3d38384022038183ed97070812607170183ee0e1008814060faa5c1c202788814060fb8384022038903e0070708004070307d78e00318804407034198000e111040c1f00303844070307d38097
  | 7, 3, 2 => 0x7264440a450183ee0ebb08044070307dc1ceb4c0880e0613bac41c22038183e00707080440a288183ee0e11028aa060f801c1c9e0101c0c1f3d383840070307c187a70700858070307cf4eb1070880e680307dc1c201101c0c1f5b38020a22038183f0d607081260a0307c00e000734c44070300184022038184ee604b8384022038184eb77
  | 7, 3, 3 => 0x8044060f84412c0e100080e4b0307dc1cce0122c0e060fb838440a0307c001172b0384022050184ee0e102c00e060f831c1c200101c3e950eb8004022038192a946100880e060f826bee001024c0e060f82581c2011028461f1eb88004070307cf4097070880e2e030004ef1d070880e060f9e9c1c22038183e7abbb9584022051540c1f7
  | 7, 3, 4 => 0x73104407118183ee0e1000858070f875cda201101c0c2704b8384022050183f517070880e330307cf4e000701c0c1f0026d9ce0e100880e1f0eb8001c200101ca81f6100080e060f89c12e20580080e060f825e3c0e100880e060fb838440a0307cf40970741444070307c00e630700916070307dc8422038183e0004b88004070307c130d7
  | 7, 3, 5 => 0x70880e2e0307c28e0b070080e060f801e3a0e100880e1f0eb83932220387c3a7a70726044070309c12e0e1000838060f831dd622038183e0004bac41c20110280c2770713c44070307d28e000708044410307d81c220397c0c1f0038397c20038183e0c71008814060f8257ee0e100880eb30f875c1c9e100080e1f0eb8004407030004e096
  | 7, 3, 6 => 0x3844071a87c00c0e100880c1f08c6dcc6eb100880e064ab838440a0307c001470708814060fa54f4e0e570880e0613b99c1cd71101c0c1f0039b41c02038183e7a70726040220387c3ae0e1101c0d280f9e9c002011028461f04b0001c22050183eda60735c4407340183ee63100880e060f825c402203b580c1f04b88044070307d38097
  | 7, 3, 7 => 0x7080440a030004ee99100080e060f825c84201101c0c1f04b88044e1050183e09707080440a1707c00e001101c0c1f0a02581c200101c0c1f2bb83844070307c014f70726440070307c18e0033880440a0307d81c201101c5c0613b839d6024581c0c1f7070880e066007c00e0e69880440a0307dc000e0122c0e0613b0393222038b80c007
  | 7, 3, 8 => 0x1008814060f8261ae0058ac004070307d81c201150414060fb80040220517c3e09607080440a0307e26e00070080e1f000758c60e1102914060fb9b41c22038183e9c70026444070300012c20110280c1f3d025c000e100080e0654b0001c20038183e9b67388044070309c12e0e100880edb0307dc000007008140600298c1c4f1101c0c277
  | 7, 3, 9 => 0x7080440a0307c28f2b070880e060f9e9c44070307d2a0004b839d6201101c961f7070110c02038183ee98100880e0613825d620e100880e5413b8380407118183e0073688044070309dcce0e0122c0e060f825c1c020388cd0060fb880440a0307c4e0973698c44070307c00e0e100080e060fb65c1d42100080e060fbcad62b01101c0c1f7
  | 7, 3, 10 => 0x72c84022050184ee6d073c444070307dc000e11029140613b0393220110280c007072a8440a0307c22e6d210880e060f801cc60e1101c3e1d3d383844070307c00697070080e060f80018e0e1101c3e1d3d271c1c201101ef00613b83ab44f1101c0c1f7070804516050183ee000708044071a87d81c981101c0c27733ac41c02038183e007
  | 7, 3, 11 => 0x395c22038184ec0e0200916070307dcda0e4c0880e0613b8001c22038183e9c688039e222038183ee00318804407122558000e5f0080e060fb5e44022038183e0970708044070309daaf030708814060f9e9d4c0e1101c0c1f00382c1ca80101c0c1f7000396422450183ec0e6208044070307dc1c20038183e0c1f398c1c200101c0c007
  | 7, 3, 12 => 0x10844070307c4cc00070880e270e9e98ac0e110280c1f003880048b038183e09707080040a2a8183ee630726044070307dc402203bb00c1f04b9081c200101c0c00707278048b038183ee0e4c4c844070309dc1c204581c0c1f06398c4002038183e09707008588b038183ee00070080e060005193220110280c1f04b98c1c20038183e0c7
  | 7, 3, 13 => 0x369084022038183ee0e1000814060f845c1ceb100080e060038384022038183e6970733c4022038184ee000708044230f845af40e100880e060fb8384022050183ed9707088148a608183ee0e100880e065587dc00205d81c0c1f04b00162b0110280c1f60708044070faa43ae630713c44071207dc1c20278880e1f0eb838440a450183e097
  | 7, 3, 14 => 0x530384022038183ee0e758800e060f831ea80e100880e0613bac41c22038184e7a700039e222038183ecb10708814060f801c44070307cf4095fb8001c2011028463d60708814065987cf4e0e100880e0613a51c1d05100080e060fb83840930387c001d70008044071207c12c0e1001c0c1f06171cda22038183e0004b8384407118184e7a7
  | 7, 3, 15 => 0x5838402c038183ee0e4c88044072907dcda0e0122c0e060fb8384002038183e797070880e1f0e9e812e000726044070309d800631101c0c95003038440a450183e9571101c0c1f3d37812eb1072c044070309ddd6200101c0c1f04b8384022038183eb770708004072f8183ee0b0708008070307dc00200101c0c2704b0384022708183e117
  | 7, 4, 0 => 0x2c1c020381800c00070811c0a0307da2063100880e064ab838400203818000970735c4002038183eee507080440a0307dc1c98110280c1f13b80044070307e5809631880042c038183ee201101c0c1f04da5c000e113d814060fb0384022708280c3d70003840020381828c0e100880c1f089e9c1ceb4c0880e060fb838440a0307c00267
  | 7, 4, 1 => 0x2c56022039503ec0e1008814061e89dc000e1028c0e060fb18c4022050183e09710088148a0307c12e0e1101c0c1f3d295c1c200101c0c1fa7b83840070307c18097000390c02038183ec0e100080e066007dc4022038184ea904b83840220307c4e1170708160220307c22e0e100880ca70f845d620e100880e270eb88044070f87412bf7
  | 7, 4, 2 => 0x1101c0c1f139e812eb01101c0c1f3d025c00b11101c0c1f9fb0384022038184ede70726044070307c12e0e6988044070f875c44070307cf40986b8384407258183e7a7000384004010283ec0e1008814230f9e9c1c220387c00140eb83844070fa543a7a70708044073f87db2e63100880e330307dc1c201101ca81f6cb8004407340183e096
  | 7, 4, 3 => 0x70800e060fa5418f1d31880440703255c0000070080e000eaac41c20112000c1f73698c4002038183ee63070880e060fa69c1c20020080e060038384022038004e1d700038401c0307c18c0e1008814230f89dc1c205808814230fb8001c02038183e9c65883844072a07c00e00070880e540f9e9a20201101c0c1f04bc0c4022038183e097
  | 7, 4, 4 => 0x100880e1f1387412e0e5908814060f801c40220387c3a0986b8001c2011028661f60003804071181800c0e100100e060f831c1c201101c481f4a38393220110183e11700080440a0309c12c200101c0c1f4a825c1ceb100080e068bb8393c200101c0c00707080042c0381800e201101c3e1d3d025c1c97100080e060fb98c4022050183e957
  | 7, 4, 5 => 0x70880e060f95cf4e201101c0cb30f825d3c200101c0c1f04b8001c02050183e7a61000858070307c12e0e110280c1f0005dc1c201154c14060fb98c1c201101ca41f7318384022288183ee0e4f0800e060f831c00b1070080e0600339c4022038183e0970708058070307c18e20020080e060f825c000e0101c0cb33d302c1c20010280c1f7
  | 7, 4, 6 => 0x72644022038003ae98100880e060f825d620e100880e7f0fb9081c4f1101c0c1f758ac044070307db2e00070080e060009981c991008814230fb8001c200101c521f60708044072287c00e200101c0c1f04985e3a201101c0c1f04ba6444070307cf4097000393e22050183ec00070080e06000318c60e4981c0c1f00383840220387c281d7
  | 7, 4, 7 => 0x8183844070f874f4e000713c44070309d81c22038183e7a6cb8399e22038183e007070080e2e0307c00e420724c0e060f801c1c220381af61f3d38001c2203819669c63683840020381800e0e0101c0c1f3d2f1c1c981101c0c1f73398c1c201101c48277070880e230307d8ee0e100880f010307dc000e4c0080e0613b08044070307e40097
  | 7, 4, 8 => 0x3688004070307c12e0e10088aa8a0307dc1ceb4981c0c1f0038001c070307c000c6100100602038183ee000724c0e060009d81cb01101c0c1f6cb9b41c20038183e0c74c88044070f87412e0e1101c0c1f00251c1c22038183e7a5b38001c22050183e9c62b0384002050183ee630713c440703255c1c7d100880e060fb839d64f1101c0c1f7
  | 7, 4, 9 => 0xbe8384022038183ee0e100880e1f0eb65e3c0e1101c0c1f3d398c1c20110183e11707080448a0307c22e6307080440703401c00b1580880e1f0eb0804407035f03e097000395c22038183ec630708126070307dcda0e4c0880e060fbac41c20010280c1f7000080e060f80012c0e100880e540f801c1c201101c0c1f6ab8384022050183e177
  | 7, 4, 10 => 0x70800407170183ee420708126070307dc000e4f22c0e060fb18c1c2203818002770003926070307c28c0e100880e240f9e9d620e1101c3e000eb83844075987c3a7a7610384022050183ee6307080440a030f5d62b01101c46060fb8001c8e038183e7a60018c4002038192ac0e278880e060f825c1c98990880e060fb8384002050183e0c7
  | 7, 4, 11 => 0x1101c0c1f3d27012e63070880e060fa95c1c93038183e0004b83841084701c0c1f7
  | 8, 0, 0 => 0x384022038183ebf731839d6201101c0c1f80003844070307c007a70018c1c201101c0c277368384022038183e7a8002c41c201101c3e1d7000384022038183f007000001c981101c0c1f60708044070307c4ee68002c41cb01101c0c1f7000004002038183e096000001c20038183e0c6002c41c22038183e7a7000384022038183e947072644022038183e098000384407118183e7a7
  | 8, 0, 1 => 0x588384022038183e0080003ac6201101c0c1f7070804407118183e008000004022050183e096070804407119a00c1f8000384022038183f06700039d6201101c0c277002c440b01101c0c1f7318384022038183e0980003840220387c001d7000384022038183ede70003844070307c00277000396022038183e007368384022038183e2785883840220388c0c1f8000384022050183e3d7
  | 8, 0, 2 => 0x18c1c22038183e0073698c1c201101c0c1f88e83932201101c0c1f8073ac4022038183e958000384022038192a277000001c93038183e006000001c4f1101c0c1f6000384407b00183e7a70018c1c201101c481f7073ac4022038183e098000384022038184e097318384022038183e958000393222038183e007000384022038183f0d73683932201101c0c1f80735c40220388c0c1f8
  | 8, 0, 3 => 0x8e98c1c201101c0c1f8000001c2011028461f6000384022038183e9c70000044070307cf409600039d622038183e007000001c220381800276001b41c201101c0c277000384002038183e2770003840b00101c0c1f7001081c22038183e007073ae22201101c0c1f8000001c20110183e116000001c204981c0c1f6000384002038183e7a78818c1c201101c0c1f8000384022038184ee67
  | 8, 0, 4 => 0x3844070307d2a0070003930201101c0c277002c44022038183e097000384022050183e2770003840b0110280c1f70018c1c201101c0c957000804407118183e097000001c991101c0c006000384022050183e7a70039c1c201101c0c2770000040220387c3a0960003844070307c000970003932200101c0c1f7001081c201101c0c1f7000384022708280c1f7000001c22038183e146
  | 8, 0, 5 => 0x95839d6201101c0c1f800039d6200101c0c1f7000001c200101c0c276881b41c201101c0c1f831838404f1101c0c1f8001b41c22038183e007000384022038183f3f70003840024581c0c1f7000804407033003e0970018c1c200101c0c1f7000393220110280c1f70008044070307c000970008044072f8183e097004144022038183e097070804407170183e008073ac4022038183f208
  | 8, 0, 6 => 0x384002038183e9570003840220387c3a7a7004401c201101c0c1f70040c1c201101c0c1f70003844070307c4e7a7000396022038183e7a700038417e1101c0c1f7000384002038183e097000001c22039a00c1f60018c1c20110280c1f7588384022038183f008000384022052280c1f7000384022038184ea970003a22201101c0c1f70003844070307cf4de7000384022038183ee67
  | 8, 0, 7 => 0x588384022038183e2785883840b01101c0c1f8004741c201101c0c1f7000393222038183e7a7070804407118183e2780708160220388c0c1f800038402203819661f7000393c200101c0c1f70003840021601c0c1f7588384022038183e7a80039c1c201101c0c1f70003840040101c0c1f7070804407118183e7a80003840220387c4e1d70003840b01101c3e1d7000001c20110280c276
  | 8, 0, 8 => 0x735d32201101c0c1f8004ac1c201101c0c1f700038402203d540c2770018c1c22038183e7a70003844070307cf49c75883932201101c0c1f8000384022050183e9570726440220388c0c1f8000001c02038183e006959b41c201101c0c1f8001b41c200101c0c1f70003932201101c3e1d7000384022038cc0c1f7000384022050183e097000384022038183f2070003930201101c0c1f7
  | 8, 0, 9 => 0x58839d6201101c0c1f8002c41c201101c0c2770008044070307c12bf7318384022038183e0080003840220388c0c2770003844070307cf4097000001c201101c4e1d6000384093038183e0075898c1c201101c0c1f83183840220388c0c1f8000384022038183ea9700038404f1101c0c1f700039d622038183e7a7000001c22038184e7a6000001c22050183e0060018c1c201101c3e1d7
  | 8, 0, 10 => 0x8044070307c130d70003840220392c0c1f70003840220387d2a1d70735dd6201101c0c1f800038408e038183e9570008044070307cf409700000000e0101c0c005073ac4022038183e008588384022038183e0980003840220381800277070804407118183e09800039a6201101c0c1f7210384022038183e0080003844070307c001470003844070307d2a7a70003840220387c3a097
  | 8, 0, 11 => 0x73ac4022038183f1780000162b01101c0c1f6000001c220387c001d600038402203d540c1f7002644022038183e097000384022038183e577000001c20010280c1f60040c1c22038183e7a70003932201101c0c007001b41c22038183e7a70708044070307c00098588384022038183e958000384022038183e147070804407118183e9580008044070307c4e097000816022038183e097
  | 8, 0, 12 => 0x384022050183e1178eac41c201101c0c1f80708044070307cf4de8000384022051540c1f70018c4022038183e097368384022038183e008000001c204701c0c1f6000393022038183e2770003844070307c002678803840220388c0c1f8002c41c22038183e007000384407032cc3e7a7589b41c201101c0c1f8000384407118183e007000384407119a00c1f7000384022038183ed97
  | 8, 0, 13 => 0x1c22038183e9c6000001c200101c3e1d6318384022038183e948000384022038183f4f700038402203819801f7000001c02038183e7a600039ae201101c0c1f70002c1c200101c0c1f7000384022039a00c1f7003ac4022038183e0970003840220397c0c1f7000004022038184e0960018c4022038183e957000384022038183e267070804407118cc0c1f80003a0a201101c0c1f7
  | 8, 0, 14 => 0x44070307c00096001b44022038183e097001581c20110280c1f7000384407170183e007000384022038183edf7000001c981101c0c276000384002038183e007000384022038183f17700038402203d800c1f7000001c22050183e7a6000384002038183e0c795ac41c201101c0c1f8002c41c200101c0c1f70008044070307d2a0970003840020388c0c1f7001b4c6201101c0c1f7
  | 8, 0, 15 => 0x73ac4022038183e278073ac40b01101c0c1f80003840b01101c0c277073ac4022038183e7a80018c1c4f1101c0c1f7000384022038184e7a7000384022050183e0070708044070307c12bf8000384022038b80c1f7000001c024581c0c1f600000c6201101c0c956318384022038183e2783183840b01101c0c1f80003afe201101c0c1f7002c41c20110280c1f7318384022038183e7a8
  | 8, 1, 0 => 0x588384022038183ed98000001c200101c0c006000399e201101c0c1f7000384022038183edd7000001c220387c3a7a6073ad32201101c0c1f80003932201101c0c277070804407118183e578000396420110280c1f70708044070307c4e098000001c22052280c1f60708044070307c130d80708044070307cf4098002c41c201101ca81f73183932201101c0c1f8
  | 9, 0, 0 => 0x70804407118183ee000708044070f8758000e1101c0c1f3d30001c20110280c1f6000384002038183ec00070880e060f8018da0e100880e060fb8384022038183e9570708044070307c12e0e7588044070307dc000e100880e0613b18c1c201101c0c1f7072644022038183ee0e100880e060f89dc1c20580880e060fb8384022038183e7a7
  | 9, 0, 1 => 0x100880e060f82581c201101c0c1f003ac41c201101c0c1f7
  | 10, 0, 0 => 0x1c201101c0c1f6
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
  | 0, 0 => 0xc7307c327118fe0292a108a5b253c78ffffffff839f8913f2ff8effbe7fe7cfcbfe38482030013f2ff8efe0e7e244e4b8623b019c890392e188fc0e72240
  | 0, 1 => 0xfcbfe3adee97f1f3ffffff12080c00403401c401060060c0d007101f181dbbffffffff839f89139ee1f8edf673ff80000003b7dfcffeff2ff8e13f98ddbf
  | 0, 2 => 0xe4b8623b019c89006d1e7713f98ddbfe7f87e7f13fc8f0c6d1e7703f18ddbfc430603201188800601e0603b00dc3c184781c48263001c0d0071edf7f3ffb
  | 0, 3 => 0xe4be63bf039e8910601e0602000c0045b57bdd6936b0e1f1dc1f1c9f5e3fbbe4b862047e6076ec0d0071ec0672240e7b87e3b019c8903f2ff8efe0e7e244
  | 0, 4 => 0x1b419c40fc6176ef92e188100800000000000007c6076ee92a108a40252040e4be63bf6f9ef9f3e0fe00fe007c000fcf9e27b81fd890fffe188fffff2240
  | 0, 5 => 0x3001c007c0076e392e188fdbe73e78e7bfe3fb7d9f891ff2ff8e12080c004e7f87e7f7ffcffef9ee188edf672240a4a8422900948103f2e788fe0e76240
  | 0, 6 => 0x1b460180fc620010610070120981db8e4b8622d6e94f1e392e188fdbe73e78e4be638402020013f3ff8ffe0ffe24703461dc07c6276ff92e188100800000
  | 0, 7 => 0xffffffff839f89100d000001f180000e4b8623b019c89006d1e7702000c004fff86204820076ef1cc1f0c9c463fbbfcbfe3bf821f00139ee1f8fdfe73ff8
  | 0, 8 => 0x5b57bdd6936b08139fe1f9edf7f3ffba4a8422900948103f2e1f9fe0e73ffbe7b87e3f7f9cffe3fffffffe0e7e244e7b87e367318fe016d5ef75a0c2c204
  | 0, 9 => 0xfff8623f839c890392f98e11f989dbff83f81bf801f001292a108a5b252040e4be63ad6e96f1f39ee1f8ec0672240e7f8623f039c89031dc1f1c9c463f80
  | 0, 10 => 0x1b419c409061060ffffffffffe7fffce7b87e000000000292a108a5b2520401b478180fc63001292a108a5b252040e7b87e3b019c8903f3e188fe0ff2240
  | 0, 11 => 0xa4a8423b7dfcffec1f01f901ff83ffbffffffc4fe6376fc0d0071000000000c7307c327d78feef1cc1f1c9c463fbbffffffc49263061f1dc1f1c9c5e3f83
  | 0, 12 => 0xffffffff839f891392e188fdfff3ffb0000003b019c8900000000edb673e78ffffffff839f8913f2ff8efffffffff0000003b019c89039fe1f9fc0e72240
  | 0, 13 => 0xc7707c327d78fe0392e7f9fc0e77ffbffffffedee97f1f00d007101f783ffb1b479dd2916b0e1c6d1e7713f98ddbf1b479dc09063061f92e188fdbe72240
  | 0, 14 => 0xe4b8623f7ffcffeffefffefffe7fffc5b57bdd6830b08139fe1f911f981dbbe4b8623b019c89016d5ef75a0c2c204e4be63bf039e89139ee1f8d9cc63f80
  | 0, 15 => 0xa4a842296c94f7ec0d0071edf7f3ffbfff8623ffffcffec0c187611f809dbce7b87e000060000c001e7700000ddbf000000007c6076ef92e188fc0e72240
  | 1, 0 => 0xa4a842297cf4f7eff2e188ffbe72240fcbfe23f821f000292a108a5f3d3dfbc7307c327d78feefffe7f9fe4ff63c3fcbfe23f819f89039ee1f8edf672240
  | 1, 1 => 0xe4b87e7f039cffeff2ff8efe087c004ffbfff848203001000180601b009c3cfcb8623f839c89039ee188edf672240c7307c327d78feeff2ff8eb60a5e044
  | 1, 2 => 0xffffe384820300139ee188fdfe72240e4be63840202001000000001f181dbbfcbfe23f839f8903ffff8e12080c004180781848203001292a108a5f3d3dfb
  | 1, 3 => 0xfff8623fff9c8903ffff8efffffe2445b57bdd6936b081000180600000800403401dc07c6076fc001e7701f18ddbffffe63bffffe8913ffe7f9fffff7ffb
  | 1, 4 => 0xfcffe3ff83ff891fffffffffbe7fe7c00079dc000030010611e7702018ddbffcbfe3bf839f89106d0671ee0676240fff87e7ffffc8903ffe188fe0e72240
  | 1, 5 => 0xf83f81bf821f0013ffe7f9fffff624018479dc4826376ff92e188fc0e72240e4bfffff039f8f1fffff8ffffffe2471b400000fc600003ffe188fe0e72240
  | 1, 6 => 0x1b419c40fc610000001806000009c3ce7b87e3b7d9cffe392f98efdbe7be7ce4bfffff039fffffffe1f8fffff3ff8ffffffffffff8913ffe188120800000
  | 1, 7 => 0x3b019c8903ffe1f9fffff3ffb00079dc0000376f0001e0600000c004f83f803f819f8903ffff8efe0e7e244e4be63bf039e89101f01ff01f981dbf
  | 1, 8 => 0x1b479dc0906376fc611e0712098c004e4be63bf6f9ef9f3ffe7f9fffff63c3ffffe3bffffff9f3fffffffffe7e244e7b862000000000392f98efdfffbfff
  | 1, 9 => 0xfff8622dee94f1e3f2e188ffbe73e78fff8623ffffc890c000071000001dbbfff8623ffffcffeff2ff88fe0e7e240fcbfe23f839f8903f2ff88ffb67fe78
  | 1, 10 => 0xfffe63bffffef9f292a108edb673e781b400000fc6070e3f2ff88fe087c000fffe63bf839e8910001e77edf7fe244fff8623fff9c89000d007101f783ffb
  | 1, 11 => 0x1b419c7bfdfdffec001e7700000c00400019c40000176eff2ff8efe0e7e244a4ae43a96c96f1f0000070000001db800000000000076ec610601020184003
  | 1, 12 => 0xffffffc4fe6376fc6d0671020004000ffffffc48263001c611e0712080c004f83f803f819f89029fa179a5f3d3dfbe7be7fbf7f9efff3ffe7f9fffff7e78
  | 1, 13 => 0xbce8422deef4f1e3fffffffffffe244e7b87e3b7dfcffee92a108edf7f3e78fff8623ffffcf9e06d1e7713f98ddbf1b419c4080010003ffffffffbe7fe7c
  | 1, 14 => 0xe4b8623b6d9c89039ee188fdfe72240e7b8623f039c8900000000edf673ff8ffffffffffffffff9ee188ec0672240fff8623fef9c8903f2e188fe0e72240
  | 1, 15 => 0x60180000276ffffe188fffff23c3184781c4826376ff92e188fdbe73e7803479dc07c6376ffffe188eff7f2240e7fe7fff039e8913f2ff88fe067e240
  | 2, 0 => 0xe7fe63bf7ffe891392f98eb40a5a044fff8623ffffcffefffe1f8fffff2240ffffffc4820376fe92b90eb5ba5bc7ce4be63bf6f9e891392f98efc0e7a244
  | 2, 1 => 0xfffe63bffffe8913ffe7f9eff7f7ffb0000003b7dfc8903fff98efe0e7a244fcb8623f819c8900001806100808004fcbfe23f839f8903f2ff8effba7fc7c
  | 2, 2 => 0xe4b8623f039c8903ffe7f9eff7f7ffbfff9e27ffffd890f9ee1f8edf67224003001c007c0076e3ffe7f9fe0e76240fff8620482000003ffffffffbe7fe7c
  | 2, 3 => 0x7c6076efffffff12080c004ffffffffffff8910611e0712080c0041840000482600000001e7700000c00403401dc07e6076ff92f98efc0e7bfff
  | 2, 4 => 0x78180000370f31cc1f0c9c463fbb1b479dc080030013ffe1f8fffff3ff8fcffe3ff839f8913f2ff8efe0e7e244e4be63bf7ffe8910001e7700000c187
  | 2, 5 => 0x1b479dc08003001392f98efdfffbffffff87e7ffffc8f0f92e188fdfff2240fffffffffffff9f3f2ff8efe0e7e244e7bffffb7d9fffff92fffffc0e7e244
  | 2, 6 => 0xe4b8623f039c89000d007101f181dbb00079dc0000370f3f2ff08fe067e240e7b87e3b7d9cffefffe7f9120804000ffb8623fff9c8903f2ff88ffbe7fe78
  | 2, 7 => 0x79dfb7dfffffc000000000180003a4a842296c94f7ec0d007701f181dbf00000000000000031cc1f0c9c5e3f83184781c4fe6376fff2e188fffff2240
  | 2, 8 => 0xa4a8422900948100001e7700018ddbf000781c00003001fe1fe07fe087c0041b479dc0800376ffffff8efffffe244e7be63bf7f9e89100d007101f581fbb
  | 2, 9 => 0x1211680e0fffe1f8fffe73ff8c7307c327118fe0fffff8ffffffe244fff87e0482000000001876000009dbca4a84229009481039ff9ff11f989dbf
  | 2, 10 => 0xffffffffff9ffff2ffa108a7f3d3c78bfe9de69fcf5f7efffffff13f98c004e7be7fbf039e891392e188fdfff3ffb0006018402020012f3bf0fb7ba5fc7c
  | 2, 11 => 0x3b7dfcf9e292bf7fa5b25fc7cffffffff839f8913fffffffe0e7e244a4afdfc000030013ffe188ffbe73e78fff8623ffffc8903ffffffffffffffc
  | 2, 12 => 0xbfe9de4080010000000000000000183e7b8623b7d9c8903f2ff8efe0a7e044fffe63bffffe8913fff98efffffbe7c1b419c40ec0170e292bf7fa5b25fdff
  | 2, 13 => 0x1060060ffff98efffffa244ffffe3bfffff8913fffffffe0e7e244e7be7fbf7f9efff292a108ec06722400000003b6d9cf9e0000000000001dbb
  | 2, 14 => 0x79dc0000370f3ffe188fe0e72240fffe63bfef9ef9f0000000edf7f224000019c400001060ffff9fefffffbffcffffffc49263061fffffffffbe7e244
  | 2, 15 => 0xfffe638482020013ffe188b7ba52040fffffffffffff9f292a108edf7f2240e4bfffc402030013ffffff12080c187fff8623ffffc8902ffa779a7b257c78
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd7357d307018fe02b7ab2ba1b053c78fffffff87c1cffe3fffffffffffffffffffffc048004083e8ffdefedffefdffa3ff7b8341cbf600000001c0e80000
  | 0, 1 => 0xffffffe86c14f1e3ffffff0120010200000000000000000170021012001020ffffffffffffffffffffffe1f073ff80000003fb7ffbf7fe8ffde000000000
  | 0, 2 => 0x1700211f2f8d0270000000703a00003ffffffe3f17ffffd2357538b45fbf7fffffffe3f17ffff0000000783e3001c000000fedffefdf
  | 0, 3 => 0x3e678703be9b37e8ffdee2d17efdf5215351793eb0e1f5fd5f5c1e063fa000000038b45fbf7c170021ffffffffffffffff87c1cffe3fffffffffffffff
  | 0, 4 => 0xffc19878fc4164c800000000000000000000038b45fbf7eb7ab2b012053468adfeefef6fbefbf7e8fe40fed17c912003e6780805d9b2bff0000ffff80000
  | 0, 5 => 0xfffffff87c1cffe2b7ab2bbdbed3c78ffc000387c03001fe8ffde00000000005c008474ba04083ffffdee1f072fd8adeacae86c14f1e3e80640fedf84912
  | 0, 6 => 0xfffe67b8fc5e9b3400ffff1e0ff3ff8adeacae86c14f1e2b70221bdbe81830adfeefc0480040800000001e0f8c00705fe6fc0481edbb6b7ab2b012001020
  | 0, 7 => 0xffffffc048004080170000012000000003e6780001c9b23ffffffe3f17ffffffc00000481fbf7f5cd5f4c1c07ffdffffffffffc5f64cbfffffffdfef3ff8
  | 0, 8 => 0x5215351793e00003ffffffe1f073ff8adeacac048004083e80021fedf81020fffffff87c1cffe3ffffff1d2e81020d7357d307018fe014854d45e4fac387
  | 0, 9 => 0xffc000074ba0000000f99ee2d104912fa3ff7bfb45fbf7eb7ab2ba1b053c78adfeefe86c14f1e3ffffff01200102005c000074ba000035fd5f5c1e063fa0
  | 0, 10 => 0x520110109041040bffffffe1f073ff8ffffffc048004082b7ab2ba1b001020fffff7b8fc5fbf7eb7ab2ba1b053468ffffffc0481cdba00000001e0f80000
  | 0, 11 => 0xadeacafffffffffc170021012e81020ffffffc048004080170021012001020d7357d307018fe035cd5f5c1c063fa0ffffffc0480040835cd5f4c1c063f80
  | 0, 12 => 0xffffffc0481cdba0000000fedffefdf0000000703a00000000000fedffefdfffffffc74bbedbb7e8ffdefedffefdf0000003fb7ffbf7c1700211d2e81020
  | 0, 13 => 0xd7f57d307818fe000006611c0e85932ffffffe86c14f1e0000000000e826cd5215351793eb0e1ffffffffffffffff52153510904b0e1eb70000bdbe80000
  | 0, 14 => 0x703a00003fffffffffffffff5215350703a00000170021012001020fa000038340000014854d41c0ea82850000000703a20017ffffffc1e063fa0
  | 0, 15 => 0xadeacae86c1ffffc170021fffffffffffc0003fffe1244bff0661fdfe89935ffffffc7cbe3409c00ffff00007ffff0000000000000000000000000000000
  | 1, 0 => 0xadeacaf8fc55f5ebff0000ffff80000ffffdafffc5f64cab7ab2be3f17ffffd7357d38f459fe494804405e4f84102fa3ff7bfb45fbf6bffffffe1f001020
  | 1, 1 => 0x84703a04083e8ffdefed17c912ffffffc048004082b7fbbfa1b07befdfa00003fb7e00003ff0000e1f000000d7357d38f45fff7fe8ffdea09052c58
  | 1, 2 => 0xfffff78048000003ff0000e1f000000003e678000000000000000e2d104912fa3f903fb7ff244bffffff0120010200000000783e3001eb7ab2ba1b053c78
  | 1, 3 => 0xffc000387c000003ffffdefffffefdf5215351793ea0a1400f99e00007a6cd05c06fc04800dbb400ffffe2d17fffffffe67bffffe9b37ff0661ffff85932
  | 1, 4 => 0x3e678783ff9b3fffffffbdbed3c78003fffc0001edbb400ffff02017fffffa3ff7bfb7ff244bff06611d2efb6edffc0087fffe04083ff0000012000000
  | 1, 5 => 0xfa3f903fb7ff245fff0661ffff81020003fffc783fffffc00f99e1c0ef26c8003f778703bf9f3fff0000ffff8c007ffc00038fc400003ff0000ffff80000
  | 1, 6 => 0xffc19878fc40408000fbbf00007befdffc198787c0064c2b7fbbfa1b073ef8003fffc703bffffffffffffffff3ff8ffffffffffe04083ff0000012000000
  | 1, 7 => 0x703be9b37ff0021ffff81020003fffc0001cffe000ffde00007efdffa3f903fb7ffbf7fffffdefffffefdf003e6780001c9b201701bf012001020
  | 1, 8 => 0x523fffd0905ffffc0000001e0f80000adfeefef6fb4f1e3ff0440ffff84102ffffffffffffffffffffffe1f001020ffc000004800000000f99efedffefdf
  | 1, 9 => 0xffeacae86c14f1e3ffab2bffffd3c78ffc0003fffe3001c000021000001020ffc0003fffe00003e8ff4afedffed5afa3ff7bfb7ffbf6bfffffffff17fffa
  | 1, 10 => 0xfffeeffffffefbf6b7ab2bbdbefbefdffc08878fc4060c3e8fe40fed17c912fffe67874bbe9b3400fffffedf81020ffc0003f7fa00000170021012e836ed
  | 1, 11 => 0xffc1987ffffffffc00ffff00000102000019840000164cbe8ffdefedf80000adfeefe86c1efbf400ffff000073ff800000000001fbf7c000000020104002
  | 1, 12 => 0xfffffff8fc4164cbff0661012001020ffffffc7cbe3409c000000000000000fa3f903fb7ff244ab7ab2ba1b053c78ffffffff7fbefff7ff0661ffff81830
  | 1, 13 => 0xadeacaefeff4f1e3ffffffffffffffffffffff8fc5dffeab7ab2bffffd3c78ffeacafffff4f1e3ff0661ffff8d937ffc19878fc4164cbfffffffffffffff
  | 1, 14 => 0xadc000286c000003ff0000fdfe80000ffc000074ba00000000000e0d072fd8ffc1987fffe364dfff0000012000000ffc0002f6fa00003e8ab0afedfd2c58
  | 1, 15 => 0x3e6780001fbf7fff0000ffff841020000000783ffbf7eb7fbbfbdbef3ef805ffffc0481fffffff0000e3f10000005fe6fc74bbedbb7e8fe40fed17c912
  | 2, 0 => 0x5fe67874bbe9b3400f99e000052448ffc0003fffffbf7fffffffffff81020ffffffc0481ffffeb7ab2bbdbedbc7dadfeefef6fa0408000f99e1c0e80000
  | 2, 1 => 0xffc0003fffe20017ff0661e3f1059320000003fb7e00003fffbbf1d2efb6edfa00003fb440000000f99e1c0efa6cdfa3f903fb7ffbf7ffffffffff17fd7a
  | 2, 2 => 0x2a428703b49123ffffffe3f177ffaffc0003fffe1000bffffffe1f0736e8ffc198787c0064c3ff06611d2e81020ffeacac048004083ffffffbdbefbefd
  | 2, 3 => 0x3fb7e3245fffffff01207b6edfffffffffffedbb40000001c0e880050000000783e0000000ffff00007ffff05c008404ba0409400f99e1c0efefdf
  | 2, 4 => 0x3fffc0001fffff5cd5f4c1c067f92ffffffc048004083ff0661ffff81930003e678703be9b37e8ffde1c0e80000003e67bfb7fe9b340054d400002c387
  | 2, 5 => 0xffffffc0481edbb400f99e1c0efa6cdffc0003fffe00000000000fedf80000fffffffffff4f1e3e8ffdefed17efdafffffff87c1ffffc00ffff1c0efb6ed
  | 2, 6 => 0x703be9b341700210120036ed003fffc0001efbf7e8ff4afedffefdffffffff87c1fffffff0661012001020ffc0003fffe00003ffff6bffffffd7a
  | 2, 7 => 0x3fffffb7fffffc0000001e0f8c007adeacae86c15f5e81700b50120012a5003e6780001c9b235cd5f4c3c167f820000003fb7e3245fe80000fedf80000
  | 2, 8 => 0xadeacae86c00408000ffff1e0ffffff000000000003001fe8fe40fed17c912ffffffc0481fffffffffdeffff80000fffe67bf7fbe9b34170021012e812a5
  | 2, 9 => 0x1793eb0e1fffffffe1f073ff8d7357d30701bfe1fff0000ffff80000ffffffc04800408000ffff00007bffdadeacae86c1460c017f9bf012001020
  | 2, 10 => 0xffffffff7fbefff7ffab2be3f153c78ffebdaf8fc55f5ebffffffe3f101020ffffffc74bbedbb4000000fedf849120000000703a20016b7ab2ba1b053c78
  | 2, 11 => 0x3fb7f4b162b7ffffa1b053c78ffffffffffe04083fffffffffffd932adffffc048004083ffab2bbdbed3c78fffe67bffffc9b23fffffffffff3ff8
  | 2, 12 => 0xffebdac04800408000000000002c387fffe67b87c1c9b23e8ffdefed17ed5afffe67bfffe00003fffbbfffffd3c78ffc198686c0060c2b7ffffa1b07ffff
  | 2, 13 => 0x109041040bfffbbfffff81020fffff7bfffff244bffffff1d2ed3468fffffff87c1cffe000a90a1c0efa6cd0000002f27bebb74000000000004912
  | 2, 14 => 0x3fffc00014f1e3ffab2b1d2ed3468fffeefef6fbefbf4000000fedffa6cd000110000001040bfffffffffffbffdffffffd0d841448bffffffbdbe81020
  | 2, 15 => 0xfffe678048000003ff0000a1b000000fffffffffffefbf6b70000ffff80000003fffc000004083ffffff01202d3a7ffc0003ffffe9b37ffaf6ba1b053c78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 384 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 384 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 384 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 384 then wireAt i else 0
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
  | 4 => 11
  | 5 => 319
  | 6 => 2071
  | 7 => 3306
  | 8 => 699
  | 9 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe56aa737a52979229b0529e29931eb048dae738d8d3943c08be9b8358b9e3afa7b8fdff54ec6c14d16f7e32b
  | 5, 0 => 0x2e1225b32dc743522d2855f32d263cf32b73ccb22ab9620b2a59c25029b8878728b36e2128a59223283873da2652374d26430642260f2ecf239cd56a239a9c5d221943e621d5e10520f664f4204f4dba2048321b1f2a47cc1f23c1b21f0511011e87ad1b1e8376c31e3510101d24baae1c8122eb1c7054b81c07c2771bc771ce1b9a180d18e73de218955437174c29cd15f951d0153a5f76150f19a71178092a0fdc87df0ef552d50e9ac6e20e4876510df73f6a0da752290d63c66b0b9d03120b316961092bfd0907a070a50743338506f786ca06f5420006d918bc050fc20004e43c51046743000371db5e0266d6f50206fa0901ad2006019b7b2801138550
  | 5, 1 => 0x604398865fd59d075f5ac9785f3894ed5e4d93875d960e205c92ba935bd14c2d5b923f4f5b2e0f085a40aa1559ae7dbb57f75b3e576397b45608848855802d7654b10d0b5088440f4fac1ebc4ee880754e85297b4e7ab7dd4e594bca4da254604d3c35e04d1339714cb237bf4c74c3f34c6a59fe4a138d1f49b0629c477ea80845332a0d4504cc984340114043372a37430d60fb41972efc3ee6519d3b9294de3ad080d8393910d6392eef8938980ead38444d80380ff65b37b3b2c0373fd7ec37065cd1369ea2d83688600436862145357617f335395efc349cdd5f33f1d92232dec1333168bb8c305c30602fd536792f39350f2e5501d12e3cb3ff2e3bf0f4
  | 5, 2 => 0x98c97fd995da223d94a70303946bff799462bf5d945efe6394353f03937d81e292be52d9913d6d0d912d18bf90fc6f2390f997818f9b140d8f6fe66a8d1eccb38d14f4208bd8cfc88b5f55618a66c5568857c27586a7013884052623809847747fe141aa7ccf4d287c2241007b5bd1327b56d0077944feb8791ea517789dcf447864db92785189ff77720dc875f143ba7542b7ae75263bc2745dca337436abae73e89a6672990edb724d91a071a1bea071565bab70d20fbc6f6f9cc76f5c89eb6ec846ce6eab7b286d2131c96bee96516a29daf96a0153b2695d76e167b0df5a677944d365dadd96651df21464cb3df663b00ade635936bc62e33c49623f369b
  | 5, 3 => 0xcf327f1fcbab2679c9764c19c7be8f0bc52afea3c49d0321c401516dc3e9376bc3dde463c2fc3184c219290bc2041ed7c1f0eadac12e9304c0825614bf64bc4bbd8e3c04bcc75452bbbfa51bb89731cab844fd47b716fd22b6d42104b6af944eb5a515e4b4bdc4f5b48ac7f6b37535b7b329bc03b1b07a5fb122622eb0fa6f2baf8f4349ae7ddc9bae1d457bacf21b2eaca1f1f7aa7fb265a98ad26ea911490ba8a6410fa859d123a821d6a1a74f9b6ba5d74bcca57ab8aea5746b6ba57266a2a57029f8a437123ca3b42020a3afb013a0f2cb3ca00e251e9fe396d29f1825d99e6fd6949d88f9099d782a019c8e4ffd9c343e1e9a2d4e0399b2998c98d191df
  | 5, 4 => 0xff8d0854ff82af9fff05ddd2fd309f15fcf8a6fffcb58405fc32c901fbe3ff2ffa210620f9ebae8cf8aefee6f8390473f6874ecaf5e01418f554743bf2872e34f15347c6f03b3ae3ef6031b3ef1b71c5eddfed65ecd1ac1aec80bc5dec1b320debfabb2bebb7f339eba5379aeb2b02ccea7a8683e8c6e0bee83eb5dee7fdea6ce76c1fcde73167f9e57b5c03e443258de3e4a305e269019be09b7b90e06401aee053c2b1de8f0759de55ea1edd558248dd44d6e8dc959827dc907d01dc8d2861dbc159cddbb6f455d698ce27d5f8177cd5e166f8d5d534c2d4d412cfd4ab8b88d477aea1d3ea4400d355cfb2d2fd2e61d1de9b4dd1387309d0f73a77
  | 6, 0 => 0x84f6f8d0834a1be08327730083083bd082d05ed07e689bb07e5ec2107e5ca0b07d5786107a5bb9a07a14b8d0736aba60734e506070d56b406cc847a06ac722c0679c97b0678a5100670b57b064b4e8c063ed98005dcb61705d99e7205b63c62058ec68a0584933705666273055bc5970555f04d0541c8bb053703c104e466b60484368c043b64d003e0877003d5e41103d411540368c4e5035a2eed03307991032bd8b8031fab5e03093f300305988102ae5e650284884c027292c8026fbc42024712d802095b550207ae4701cf713001c6632a01b3859f01788e2f016f06960168d6e7015d1969015246ef01034b75006e230e006aef2e00472fc60018547a
  | 6, 1 => 0xfdc87df0fbc21670fb606520f5a6cf80f09fad50efd143c0ef87a470ec187460e9fc0db0e8ccaab0e87407a0e54c2180e3bdc550e2d86a70e2146200dfa09a40df7660f0dd53bfa0d95b1a00d875dbb0d8621160d6736b20d63d2210d587b960d3e88bd0cf951720cc956770cbe85750c5e2c680c30808f0c1e936e0c00f4630be807040be0f2d00bdcf70e0bd641c80bb7f2590b6d0e700b6557880b2883040af80fa30af36d2c0adef77e0a86407d0a72cc400a71ac060a49f3030a49cf1f0a1247a50a09e7b709ebbdf509d61b6709a513be0971aa330950fac80916c613090fb10708eddd3a08e95b8108d7f62e08c89a8c08910dc3088537ab087b7645
  | 6, 2 => 0x17a5533f17792717174d613e17425245173a3525170b870616de020d16b7bd0716597d2316596b2215f680d6159f48f51593dc43158ebec51588a5e6155d49201555007014eb479a14e281d514db51ae14c27d3214802c14147c8a6214764c2e145ab0cc13d7ac9913d5939913c8b1df1365c851136377841347bd721322afe812d4703812c03ef812bb4bd412a837ab1292c424128af9ab1262a9fd122323581212e6a0121020fb1206f90811efd16311a14337119527b11174e43911473ac61139a883112a1102110c222e110918f610f7beda10e7a1df10de6fbf10cb589910ba4b0e10b2b33d10afe11910ae8a0b107b31d61067de2d100bc25f0feb4a48
  | 6, 3 => 0x1f5039e61f4765531f32b6a61f19be691e9577501e8c28661e8631301e8569621e6309661e5cefb61e586d1a1e4065cd1e3510101dc9627d1db5b3771da48c7a1d4df97e1d4a39ee1d47b6d51d4256e41d2d55d31d20f7c71d0bb7781c7d73901c7054b81c69e3121c5d36711c5279301c4ae15f1c480f3b1bf4ff571bb9f6c01b8b12d41b735a8f1b249d431b1503341b086a1c1af7c7dd1ae5b9b41a9edd621a86a3771a7af81b1a79ed831a7296631a4e0ba31a3cf1781a2c019b1a24a5611a0b65cd1a0b62021a062a8719f9994b198b2a641974dbfa194ce497192ae4a3191637f318c44d68189296ae18801acb1823fdfb181d4a6e17f65a8a17ba9f93
  | 6, 4 => 0x27f5688927f32a8827f23a5e27e367b227ce05a427b74172278bec7727561b7f2730f97f2728c3642708119326c5f5d22693458d268ff5ff267d74e126645b1b2639657f261e04cc25e3b21e25d3781425ca1bb025b905a725b7fd02259ae1112595a843253e0ff12539e40125305c68252ab5a324e5027224d0f92424c5a89e2491a9bf24891fa1247b9b62241d3663241b242223eea0a22325acc622e4e37422dfb10e2268b523226879572241eb8422057d7b21e67e7321e1c0e321af33672162de5f216284fc21411f0921400b6f2124f337211d40c420f1f4e720d921aa20d841ae20d3d93220ad91d020ac7e3620935d4e204dc5d91fde462f1f601c51
  | 6, 5 => 0x2fb352442f7ad77c2f4eb31f2f3aa7dc2f2c82c92f164a2a2ef2bf332ebcfe8f2e5574d52e53c3d42e2dfeae2e00a7792dff624e2dfdb9e92dfa56b02decaef32d5003d62d354f742d2d80272d28a3392d0dc1be2cfd1e302cdcd3db2ca7cc942c8193022c340bfe2be5f3fb2bd044fc2bac739c2b4fd7bb2b34e9522b2cbe0a2b1fe9672b16820a2af5cfae2ad7033f2aca51292ab7fe012ab3b9702a6115a22a4d42fe2a2064b129ff385d29fe059729e680dd29bcb7a129b5c51e299df0e12991e061298a15b52963792f293c0c33292f2c2f2912182d290fed9f28a847bc2885c797287d542a284a6fc1284685a228345cfc282f55652809bd3827f591f9
  | 6, 6 => 0x381aeadb37bef63837b75e6737ac83f137a57a9b379c7cf6377a77ba375db78837379ab536e874b136e659ed36dd380436cbaddb367761cb36585b363637741c3631bdba35dcd1bc35b892d335b2ca9f351796d734ccf22434bd92e334bbfd8434401ad43407ccd533eb8c86338dc01b336633c6334f6f943337b10333241a993322ce803309a5be32f1024332dda02f32c8d25432c0f18632b9d01932b615df32ac53e032511e1b32124cbd32008a2931e04cb631da0b8531c5184e31b558053166b8e4315275e93133a6e8311f250a311201e1310c4067310b21ea30c2e3c5308b69d13073371e30688ded305192ea303178d13030855a2fd5cce62fc2871a
  | 6, 7 => 0x3f5b6ddf3f25fd303efb67733ea520e63e8930653e8110d03e599f8a3e5524fa3e0442e23d8a85d33d7b1e3a3d642c323d6089e83d4a0ac93d36ac1b3d18e7b53cf7a4a93ce585fb3cc5c2893c97b1a23c8c38963c858b543c340ad03c1d16123c0fccd03c0cfe683c0ab8fe3c07c4dd3bf9ea453bd55c8d3bcc4b8e3b9600913b8640143b46ed2c3b3d39543a986e673a6c62cc3a606af23a36cad53a31872b3a2a93803a231f303a1001403a0d3a0739eb1d5239d7878039c4ea2239c11df7396001433954b19239385a32393630d9392fc3233920a1ed390e7f56390b642838ef7e9b38938049388726d938760f7038528371384053403823723c381f5c66
  | 6, 8 => 0x4642715a460e5fff460a201e45fd289445dc9cc345bda16945834b74456533d8456488d04562c5b24510225544fcea2d44a67878449e2c3d448e35d344749f6544504dfe44478f54444564c64441daa0443026f54423b315440e54f6440e3d924409c95443ceee1b43cb055543c241b543bd277d43aebfc643a6193c4394c30e4357266d433f86174334ab1843271cab4317652542e0aa8742d970e542ad9c65427e1505426b6b9d424195f5422ec1864219c13d42178eb041a05d974132b70b4131d7db411bf2b240e0e81e40d3a2cd409b99ae403511f2401ebbc63fbb4a8b3fa673673fa1584d3f9c57223f9409f03f8e40453f8b2e8d3f699ed53f673aa6
  | 6, 9 => 0x4ebf4acd4e838fd64e7ab7dd4e3b60b84e226b744dba4a4a4dafbf8b4d8edfa44d45a5be4d2eabe84d2725ab4cb43b784c9d49904c9930344c74c3f34c6b89114c55f1934c2f60cd4bf294c84bef001a4bcd64e84b863e3e4b5052af4b3f3c714ae8d7c14ab76f764a8b7daa4a7557434a6d59854a5f61844a31cc5f4a1954ce4a14844f4a11cb5149b49ffc499e3f26498e00cc496d2481496941d849473550493835df4905859a490486a648dbd6e348d4b8e548d22b9248d0a0f7488dda1f488371ca48608bf44841889c480ebcf04803b77447bb02be47b8f2ca47a395ba4724868447171b8b46e759f546df1b4e46c1046f46b0c40f46a1ed3846932d3c
  | 6, 10 => 0x5805b2515803637057c1802e57a97b62574c8fa25719c6115703d9f456e996c956e3265956b9026956b16a9856a4b3c2569617de566da9b2560be09155fba6e9558648dc5582f428556ed47055239fa4551423d154c8664354bbfe08549db3bc549cb4c85483357b546d7cbd5446ba0354201c5d540044ef53f8ba1653c18d84537b41ae5362703553569780532a8b41526d780c521657a35216040d51c0b82051b439c451a2aba951917fdd5150a3e751086c3e50ec4d3350ea6af550e4481950be3ba750979c655092f4c2507853855073df6e504c821a50474ebc5009fb9b4fbba7b64fb7725c4f89826c4f77a2314f5b86f14f33981c4f2cf1304f02fe52
  | 6, 11 => 0x5ecc03995ea128205e9007295e7e6a205e21646e5e177c725e14228a5df820a75defbbb95dc9e8b75d6e37855d5a6c475d58e6425d5800315d3edab75d1fec145d16a8665d057cb65cae3e2c5c7377005c63d1545c5d75985c4ce36f5bf20e545be80f765bd592685bd14c2d5bc9a7b85b9ce1395b9029a65b6d895c5b57650b5b3f1ae05b29e48d5b141d745b01bc2f5afc652f5ae602545adbc1e55ad2314c5a91f90f5a900cc25a892bf15a737f755a35c9915a1fa9585a1f2c1c5a068d5e599658e75956dc5c5953184e59356f4c592e9125591e025958d046b158bf8b1558b1869458aab126588e5464587ac61e5872a89358696f1a581fb1cf58149a66
  | 6, 12 => 0x667dd3a965fea2b465cdf7b365c64f5d65aba5c7653d59ad6530bcfe6521bac365008f4964ff6e8564f3101364eb336364ac648a64647746641d25ff64182a7d640a84c864036ce363f6706a63eccd5a63e8685163ce940c63ce4803639052fb637ea3ce635dacf4633f992e632b9e826307a40662fd46c662f6c82162f5aef562e4514a62bcab6062a8a21262a467046281471a6243a8c16231b51261f4e40961df724d61dd52b961d813c061d4609f61bdb11c61a1b9e7618238206124a68c611f8b66611c36c660f4ccc460d5a38260d3d7186079c539602f53365fd8dde25fd652d15fb84a7f5f8184755f6649155f4d25ea5f3c4d2a5f1432385f036610
  | 6, 13 => 0x6d6c8ec16d62434e6d55df3e6cebc82a6cbae3786cb5921b6c95aec06c675dbc6c5d0cc96c4efd916c49263f6c42bd1b6c237ac66bf9ec0e6bb7629c6bae70bc6b9522866b555d926b1236f96ae6a19e6adbdc966ac6bd176ab47cc96a8266ca6a804a6f6a7f36d56a67d55b6a4a9af06a1cf71d69d44aeb69b9f28669b7edbd69a24dc16996c60069904ec9695d76e169515b5b694f69a8694e34bf6946387e692b312068ca7a6e6873b16a685ace9c6858e9cf685075e76836ed3567e244ad67d4108967ce585b67b86005679c1b1c677caf476778551167682069674dba4367404c126725abf7671edbab671d3afb6716a0a26705b77e66bf861a66903d20
  | 6, 14 => 0x76360b0a762a2c5f7620279d75fdc34575969f26758f07557567e949755220a874de66a074cd332574c9c21074c612dd74c1c182747f7c137468e0a1742e0a8d74297a2b74107c2073f45d1573ce235973ca8ad373c44ac673bfba25736c3eab730877cd7262cc96726174b2722e3f22720eac0771c4f2fd71bf82087193359e7149f4467137a249711aed5170fa776e70dec19470a3e6757089c99070728a9470648a6e70606d087021ff987020915d7016f1d86fea8aed6fe78b3d6fccaf2f6fca799d6f5ff5cd6f1513f36f12e6996f0e0c216f0994e86ef5db166ef0fd586ec539806eacdeca6ea242546e8378806e656d396e474c536e31b4d56da66155
  | 6, 15 => 0x7e534ee17e3e9b3c7d96320b7d61f5f77d2a59de7cc585e57cc0f2277c9f991c7c72ebb67c6354997c5e5faf7c3302e87c22a9ab7c04effc7bd4dc197bc0abe77bb22ffc7b92a4c37b775a347b58ad6d7b50f5e47b3832d67b1b561f7b17b0a87b1216037b0e55097af9f8447ac520347a6f5a907a6f227d7a6f097f7a5d67a27a388db17a2f4e5d79fd9b5b79fa3d2a79e382a079cee82f79a2b21d796da97f7921727178b1fbae78aa4e2778937ade7889a8af7883f64c781a962277ecc3b377e8c09377e4e2f577dc405577bba8e877babcd277a8ee27779c9310776db15b7719be0077166b2d76fba23476dce41b76d70ce8764cc4a5764a6ab37640b2fe
  | 6, 16 => 0x854540d38534d079851f2d3a850bce0c84fccbd184dd5c2584d9857284d4a97584c7dd2f8478afce8464003e845b42bf842780a783a1c1a98380eeb5836e853e835640ad833e88688332e5ce8305193682f54ecd82e394c482de378c82d47fd782b3f4768291901e8226b61381f752f781efbb2681e3d9fc819d06d88193a9d28191aed7818e90ec8185afdd81504cc38108f5d580f87dba80eee43e80de36de80dca4a980c1d76680b1c3ca80a7c6db808ffd3b80854553806d61d18061f032805659048034280c800ca1d17ff33fb47fba106a7fb6c0917f80e8857f78d67f7f707bdf7f5e10ec7eef64da7eed2d297ed7ad337e8c5f037e72e9b57e575187
  | 6, 17 => 0x8d4149ac8d269cae8d23ca148d0dd43f8c86a2728c62ceea8c4ca8018c49f1ec8c2e190a8c21bd488c1a86b78c0b847c8bc84fdc8b8e0ba38afece998ae668e28abef05a8aa4c1db8a6376c68a62581e8a3de0148a0a542789df78ae89c71ae189bfbb2f89909f64895de72c8958679c894db14d892b706988ffe95d88df47e688d2cf8288cc984188c93c0688c337ed88bcbace8898bcd588846463886f9199882ebe8687ec8eba87bad7cd87b6ffa2878ffb4e8748fded873ccfb1873594a58733bb4d871a8c8e87191cef8700d75586fdb9b286f1e07386db31c7866f6ff4865c80fa86400cbd8604fe9385c8a9d285c7589b85b2a1f285741a1f85667350
  | 6, 18 => 0x95d1adcf95d04ecb95c0b758956a1863953cc19295365ef195268b96950b4d789508b3e094fd869194d9dfaa94d408ce9431702c940a026493ec168193e95f1a93af7d9e93a171d4939623049370f7c593467d5e92fe7b0c92f6b09392f4e5a692d29af692caeaba92a4c2c1923050349210f8de91f2d4d091e23831919dd147919b218f917df352917110c991403b009120210c91184a54910c48419096fc1590621ad5905df4b4903a29148ffa833e8fe1189e8fd666378fca677b8fc2cfaa8f826f4b8f5597b58f3aa0618f0664fe8eae19148e881c8d8e70c5ad8e707f988e4e39d78e4864c08dfef2118df48f548decf7838d93088a8d8f1b4a8d4b466a
  | 6, 19 => 0x9c78d10e9c5a5fe79c4cd39b9c27c9c39c10e6ca9bec5a9f9bc5bb979bb0db229b997e989b7e755f9b7d5f8d9b6d1b9b9b66ce539b3a1e9c9ae350559ae038a89ade55429aac5e9e9a97844f9a5d14e69a51c30e9a3d9e979a3bfb339a248c5d99f3d8ea99d912a999d7772899bfb86499b2998c99a8e45099a836bc99a7369798d2c8f798c8f46098c794dd98bd35bc98ad4599986cec71985fd105982fcb1b97ca9a6f97c0857b97bd6be297a78488977eee7d9750a6ad9742b57c972692e39700bb9197003d5d96f1bc2096b6dba89665185396634330965dfc629656ab729649590c963e99ef963cf80b9624226896053d6d9602e23c95e4d07b95d7bec6
  | 6, 20 => 0xa5411272a5363430a4e102aba4e0dc78a4d7ca91a4c44187a4bad870a4a0ea3ea49daa6fa431c4e5a40c4f3fa3bfb9b5a3934aa5a34fd1cea325f6f2a317edd4a2ecf06ba2dae39ea2c2dc51a29b7139a29243b4a289ea42a22ea5b0a1f1ed32a1df63dfa1ca3707a1bc508aa18a5e03a1745b98a0dbf590a0d22db0a0cd57e3a0980a8da08bbb08a075570fa04df24ea04933b0a024aa6ba00012109ffc7b709feef1e69fa2bd9d9f9abfdf9f3db9399f2aa9aa9f1825d99ef453ed9eb63d339eb12a3c9e69a7589e626cf09df9a76a9de7cbee9d9609859d764c479d6407ef9d592d639d13f6189cd869229cd69ffc9cbe30209cb252889caac1ff9c9a25db
  | 6, 21 => 0xacd99b96acbc601eac9ab39cac8487b8ac78c549ac498916ac463922ac354d60ac0dd788ac0d8531abf01458abe61769abda5549abb1a6e8abad1df2ab9df120ab99d814ab45d184aaf4824caae62bcbaac2d7ccaa961660aa8d3b09aa7d10f6aa3bcb2faa20cf2daa08e6d8a9ab882aa9a7d4b2a97cebcaa96e7e9ca946d5aca90b384ca8e9ea14a8dcb9f1a8cda3b5a8c87fb1a8a8a808a8a04180a85c13d5a8293427a81afcb0a7dde9aaa7c5efe0a7a1fd6fa7930183a79193eea78e6534a74312e2a740bac8a731acbaa6eaefdba6ce1a71a69f77aca647daa5a63fc380a63adfd7a6069ca6a5cfbc42a5b9ed9ba59f0d9da57bff70a563ffd6a5564fb6
  | 6, 22 => 0xb435a958b4351023b430cc6ab4238aaab404b055b401887bb400acd4b3f3869cb3f16d26b37bc0e0b37b67a1b33bdbf9b3313c3cb2fbe44eb2f3ee0db2ebcef7b2e7db00b2d0d078b2bcc0f1b2b863b1b2acc6c3b27b203fb2634b90b260bf44b25a7d1fb242d147b209a5d4b2046103b1ec3ed6b1c4e127b1a27f24b17720a1b14b3eb6b1173335b0c64378b0acd24eb092b641b0572cddb0404246b02d834ab02b2312b01816d0b0041720afb0e7fdaf9af3daaf74a57aaf7089e7af6ade8caf4f6175aec00d9eae27a178adfa08b8adf7be09adda80f8add292e0adb569b6ad7a45b3ad5dd632ad4fed57ad46f3bfad427c86ad228c25ad0c67d9ad0b8f79
  | 6, 23 => 0xbbb2a414bb8a5aaabb836975bb7490a3bb38d3ccbb08b809bb012038bafe0e6cbaf3b5b7bae41debba9fd998ba999aa6ba217337ba170c41ba052658b9f92b74b9d72906b9c66d1bb9bc64afb9ac8507b99d1b60b99aa742b999fb56b98347cab932dfe2b92b4811b91a75eeb8cca34ab859f761b845fd01b8326eb4b83011a9b810369fb7e7c9afb7a89efeb7a6911db7487e25b7177026b6f8fb28b6e710bab6d3949fb6ccb54fb6a65fc9b68d3f41b6396c22b60a0c64b5ef7b78b5ed19d9b5e1d5c5b5c606d2b5b61d6cb5a38e03b5a0a8acb571e646b54002d4b5380390b51d79a9b4f6074fb4eb3ec5b4d6c13cb4be579bb4bb2c37b4a041f8b474b0ca
  | 6, 24 => 0xc3f13385c3c9ac7bc3a5fa49c37a9e01c340cd20c33c7f07c3388c3ac3038754c2e376fac2df269ac2d474bfc2c1b5c1c2834851c2664afbc264c0fac214ebebc2125e1dc1d07aa7c1ca0261c1a368e1c189d428c1762630c15e8309c125c4ecc120879ac11db072c0a868f1c0920075c0825614c078501cc0692f23c05fca4bc04fa5cfc0456a9abfbf0a2cbfa874abbf6957c5bf3fcb31bf2ec3e2bef6f779bed47392becab994bea4a627be9bbedabe868541bdeb6037bdd81e3ebdc81f3bbdbad0b6bd4824cdbcf51f36bcce9a34bcba1884bcb3df96bc90bd9ebc7e8b8ebc58a806bc4c259dbbfae975bbf59194bbf2cb8ebbd87068bbcc3a82bbbc358d
  | 6, 25 => 0xcc492caecc2ab2a9cbbdc41bcb9210bdcb88baa0cb7c7233cb72d17acb2f7f87cb230562cb078a2ecb070be8cad9106dcaae937eca93f9abca5f1347ca3cd449c9fdb88ac9f60b62c9dd2a10c9c4f4b6c9ace26dc98c2e7ec955491bc910c94cc9013045c85c4040c8441820c840e1ddc83a010cc816b9b0c7f9f5c0c7b7219cc7a4e1cec79f4459c73c0670c70cbdc8c70bb720c7031957c6ea62b5c6e76d53c6bffc11c6bcc5edc6bb0c7ec6ac5e10c6a87937c66a7c67c61d7a4bc5e10243c5915996c573d181c53e5dffc5322978c50540c4c4ba7995c4acc54ec4abe846c49f1275c49c84c8c497d8d3c48b5772c45eef20c45ac750c408e87dc404d8ee
  | 6, 26 => 0xd5bc6ecfd5b02ed0d59bf783d5522739d52aa3bed4ed773dd475dfa9d41e9489d3f3aea9d3b9c55dd3af67b4d38102c0d37e4266d368d2f7d3502cf7d33d0ff0d3301303d2e04dfdd2dd41b9d2db501fd2bb43e1d2b5d3f1d2a206bad28dfd6cd26749dfd22b3d29d22246b8d1f9bc49d1da5972d1c5a1a2d1a7ff53d196b436d18e0737d1793065d178ad58d125c1b8d0e00a58d09cb556d05c0708d04ca852cfd0886dcfa1169fcf76f07ccf701573cf171212cf13e6fbceee0c84cea8a3dece8e225cce7b5da7ce59e3e3ce1b7673ce17446ace04a49fcda34a77cd62d43ccd26ff85cd12494fccebd763cca6af3ccc8966cfcc724a15cc542fa7cc528912
  | 6, 27 => 0xdf73334cdf6f1cf8df58132fdf55ace5df0f7a31dee85b19debab3f6dea5caa2de3d29e1de2a2118de29bc13de28d013de167681de0f2106ddd61f22ddd1debcddce5438dd9f0fd2dd10cae8dcea2b18dccb3a10dc8f6abedc03cae1dba5c180db3e0787db3264eddadd5055dad852f4dacc376edabb3a45daba50fadaa8668cda99d823da8df54eda22fcf7da010b0ad9f9fb5ad9bf4bc9d99d201ad965f206d954a0c2d93684dad92989bdd8f33124d8cbf6ecd895fc84d8917cb5d8029e6cd800c333d7f56e8fd7c747f3d7c3da68d7b715d7d78489b0d73097a8d720e8c2d716e291d70ad8e7d6ea9189d6e0f125d651864dd636b048d60f8859d5cd3068
  | 6, 28 => 0xe6ade93fe6646590e6527f1ce63c5efae63693abe60f87b9e5fd545ae5b53478e5b4834de5ae7e5de5ad6a2ce59d98cee59d1370e58d080be57bfa80e57462afe570397de55fc3c5e5330498e5218b8fe5144f7ce500c136e494ac88e48db936e458c67ce4418726e419605ce3d07501e3a7fda5e393e90ce385b64ce36fcee7e364daabe34a981ce34271bfe2e76222e2e21fa7e2c8c5cae29355d5e27a972be274aa32e2739698e2316428e217e931e200382fe1f08c76e1c56b03e1c1513be1a5da0ae1949a7be0dfd2c8e0c6aa06e0c2d1e0e0b036d4e09b7b90e097f13ae08b6078e04d4992e01511cae005c76adfb6e766dfab921adf9693f8df907adf
  | 6, 29 => 0xeda498a6ed986651ed8c8275ed886f62ed7eb7aded5e2c4ced544620ed4fc084ed3bc7f4ed2150faecf8f53cecb86bbbec8f31aeec4582deec3ad689ec00f3d3ebebe008ebb80b69eb9fb17feb9e1ad9eb6d6717eb6c0f3ceb5f5d68eb470726eb1d8e30eb0a9095eaf9dc0beaf3b063ea907015ea72c6d3ea69ebfbea63c54bea54b5eaea506e37ea3c387bea213204ea180f91e9c5ecbce9be52c9e9b952c0e9b1ef66e985b134e97d32ebe97d1e55e9575539e95304d9e9223402e91f3d1ce8fd86b7e8d423aee8cc2b3ae8878dd3e85c76ace84ad1cee8178de5e8134a83e7ea3437e7e02378e7bd2b22e79b96b9e781ee6ae77fbd4ae76c1fcde711460a
  | 6, 30 => 0xf421cbc3f41abd94f40dfe24f3ef80fbf3a4c538f378519af342f4abf31a1c8cf30184faf2cf24c4f2b852c7f29a88ecf2663becf2644912f253b7f9f2519254f24c59b8f2458bdef2433c8bf23f7728f2194940f218af0ef2040656f1fc1627f1d855c2f1af162ff1ad0e2ef1a8ccf5f1a4eb40f193aa9ef18bf263f16bc40ef11428a2f10c90d1f0d0d5daf0cfaa24f0b6b2adf0af3669f0ad2d35f098ef58f09469dff09053acf08554f2f06aa0adf03d48a1f01ccc4cefe852d6efdb53afefca198eefb15abdef9917deef5727faef4264ceef2de1d9ef22e7a4ef0537bbeefee926eeed5568eed16e52ee84594fee839dc7ee68d2e8ee562b19eda9ca0b
  | 6, 31 => 0xfd242085fd066cd0fd03054bfcc3c0a6fca8a876fc091d6bfc02cecffbafc72cfb4bf4defb4be3ecfb2a67e5fae429f3fad4217efacc73f7fa5536aff9d68c0ef9c70b72f99f9daaf994703df9860e9af97145d3f94c3894f9434286f9393ff2f9301989f8ee09e8f8edbfa8f85db49af859f57cf7e4cb63f7d38ee0f7cfb4e5f7ce01eaf7b059d4f7877d3cf76b5e31f75d89f6f736720bf72a28c9f719ac5ef6fbeea4f6ec5a2af6bac2c1f6b12208f69783e8f68f18bdf68bde85f6712d33f64971fef604e518f5f92689f5dedc51f5a4a97bf5a49ad7f5a3ff98f59d63d5f546269ff52b2e9ff513c6e5f4f7ccf7f4de6cf1f4ba6224f4a69610f4998b8e
  | 6, 32 => 0xfff8ae24fff6394afff239c3ffaa177affa62c46ff834111ff82af9fff7b3cefff240698ff22805cff0ef270fefcee72fec5ee5afeb11758fe544638fe331010fe2195f3fdf4a2a0fd7e97f1fd7476a4fd3b5006fd2cdda9fd2a7b23
  | 7, 0 => 0x48ebab8047b87d1047a990d0478c491046744e0045cd162043d33b9043b156104285d66040897420400d1a603f28e3f03e863b503ddb4b703d9910b03d42f3f03c5d4f803ad58cf03acc1c103a7a7ad0371beab0334891e02f9226f02eaa80102e65fec02ba592d027b432e0265ec620265503e0249c9fd02210919021a8035021a30de02120cf801e36a0e01dfe0b301b60d1501b3c5c5019b811a0195105a018f91e4018c69430186bbbe017af30c0178a597015f4010014e662901387c5e012ea781012d7bd2012a4ec1012944290118105d0104396600f32e8500d64fc300d639f000c5aea200b5812d00a8eff10095b9cd007991eb00629d2d0014ac10
  | 7, 1 => 0x993718c098a34cd098923e8096d9aea09691cef096007a6092a2dc5092119c308fbb0f208f222b908e3b35808cb9ce108c04d1d08ac27ef0895d519088761bb0883b66b087d45640875ae10086df8bb0853dc110853b25d08485be908359101082d6e13081475360812e9d208028ac807f8a01807ce1bcb07cd76e807cc976a07b7fb5607983db607850d320750f5920742b3f4073f35800735b008073325e007092eac06e4120e06d1977a06a947f10694c235067c58150631ce370630021d0620bd3c05ebce9a05df5b2805de5f9d05d92bc005d82c6c05c6c8a205ab6a7705783e260560aa720505d3fe04ea58ec04db70a804d4175504cdd4b004bbb602
  | 7, 2 => 0xdfad3030de54b1c0de050250dde4b6f0dd387e70dd0f89d0db4d9920daec8f30d87d2ea0d6a41550d4c56d90d4b6ee40d2ccb870d2562560d215dfe0d18ab0b0d17b2ad0d0593ff0cfdf2310cd48c5c0cd3613a0cbb9b490ca6130f0c95bf850c9328990c79ed370c6d533b0c4d96010c4acf6c0c3025590c2d1daa0c1f09b30c11c00d0bfacb4f0bd00f4f0bbc79f50bb355150ba8a9e60b6a0d9f0b53118e0b24a2690b2284d00b1fc7dc0b18300b0b05ba070ae4e73e0ab1ebd10a9cd3050a87f8750a6f545e0a5222730a2d480b0a1153a30a10e9490a0f27a80a0328840a01b7580a01adfb09d41c9d09d08df909ca1cde09c8d28f09bde8e109980d66
  | 7, 3 => 0x12235b8f11c99da2119dd04e119a20571194d57e1182c6e91174e43911743303114dd847113fcc38113c00b61138b0dd112ec5f5112cc2a0112b6c90110fc78210f9c29310f945ef10f31c5810e7a1df10c9a57610c7913810ba4b0e10b47c7510b472e3106e2b611056c74b104dd56b101cf3101012c72f0ffeba3f0fcf05c80fc08b880fbdc5bb0fb89c5c0fa21c940f8f22d10f774a250f71bf2d0f6a88660f5e8c8c0f52f7e70f44efe30f4449ac0f3c26be0f2e5edc0f2caad00efb34120ef2837c0ee9a55c0ec406da0e82d6230e68f5ce0e677d710e6698180e61175a0e5c11b30e5a0b6a0e5684bd0e5350640e4468b30e41de8b0e1930460e17fd41
  | 7, 4 => 0x1783d36c176707ad175a856e173b2ce51700e99016c4ecbb16b0e23816a0d74d168319a41682538b167ebc1d165bdebe165680a21635ced61620269716150dcb16031c4915fe09c515ebeb1715dbd96f15c55c5415a215d9159b56a6159b4cde15962b0215930133158342ca15527e7c153d41e01531d44e15303b881515e26114c1c47914bddaa014b7c4bd14ac3834149a4ea1148cd5d7146907d9145be6f11425a52613ec0a3313e4a61a138dd63f13791f371357233a133bd6551335f19a13139f2312ff8dfd12ddad3012d17d7312c03ef812b6212112a15cce1290fb0a12839db9127f9ba21255565b1231c29f122fef111229b7271227f09d122391de
  | 7, 5 => 0x1da3b7e81d64beba1d1a31a91d134ea11d0d8e921cc999b01cc7d0ad1cc681a61cbc6c011c5279301c4ae15f1c0dc0af1be72dc11be4486a1bca19781b9b06e31b8f4bc21b8240731b80ca851b6b542a1b2f1de41b23c71b1b0cee2b1af426b81adb9ef91ab330cd1a7cb64b1a76b50e1a0a201f1a0397ba19f1274919ed676819dee4d419cbcff719729319196c97d4196bb609196926bf1968ee0f1965556a1959aaec19570811191c880719051c8118ff269618f4153718da7e6718a064fc18917f941882c7a118786d7f187627b3186b8f5c184e84e3183e4131181b6ec817f65a8a17e17fa417d900ce17c0c8c917beeedf17bee38a17a447ba17919cb6
  | 7, 6 => 0x21883b572181d30c2168378921677a512161cccc215c2f81214d3e85213b82992137771721293440211bb9722118d8ca2112506520fb4f1320f4326020f3c54720e5768320d3d93220bf57e620bc90ad20b6d82820b45b6820b14afe209a73f8206d00e3205608c22051b98a204cfb9c202b40b2202503f92016bee3200f57e91ff8840e1fe31a881fcef5c61fce16b31fc35d531fc1b3651fb06b1a1faf4e611facd7a31f9cec261f904b671f7674491f3b6d031f2604611f17b8671f114d591ed7802a1ed3372d1ed2c8e21eceb30c1ebc945e1eb906901e9a33da1e9577501e82e74f1e73f7591e6e6ef41e6c77dd1e4065cd1df3a9141dbf2e791da4e0dd
  | 7, 7 => 0x2716b42b26e2372a26d06c10269d04852683b2fb265f557726549a27264b5eef260ac48525f1502f25c7bf3b25b6ee0d25a95f1225a71505259e58a92597e26925836aef257d279f2578e98625613c152526457124e845e524cde72424c45f2824bc32c924b3998824abf66a24a4de9024a29a0624907b582485e17f245dbecd242a74e0241bd9ec2405f5cc23efb98523e95a4623e2c13923df2d0123a6fb4f23a12dde2394dca1237396c42346b7372343ced92308cf9f22fac33322ef836722e3617622be444422b12ef022b0f35f22877ab2228611c72284b333227475ac2268795722670883225f9e2922272e9b221bd38f21f5914321b82f6421b3bea0
  | 7, 8 => 0x2bf8c3742bd221472bd14d9c2b93415e2b88a3632b6462c62b5c27bd2b4d82e32b411ce62b351a482b18b8892b08aee72afbe5a92af131462ae3339f2adf7d9b2ada82fe2aca669f2ac35ac42abdab9c2ab1ef782aafe6892aa950482a9d001d2a71985b2a5f79ad2a5af2ea2a5777212a556fe22a42f57129eedcbd29ebfa5729d673512990012d2988c78b297cc0d429779234297400f829501c5c293c0fd5293993f8292cb8d4291ac243290449ee28f2496d28e07b21289b9dc2289b697328992b9b2898a3ce28708577285eafc8284a95c82847b425282e9b5828141b2727c22b5627c003a927b90c3e27872db92773e486273cfc3b2737a5c42718f8a7
  | 7, 9 => 0x303247ff301ea91d2ffce9b72ff3f7d72ff39f242ff00c9c2fedd83d2fcef3112fb4080e2f9ebac62f8b2d892f840f8b2f775b232f63e8272f57be142f52df4e2f3d7c162f3d30c52f33f4072f2664432f04aef82efd426c2eb965752ea07b222e6849702e54e6e22e2cb24b2e23cb902e1f778a2e1add622e11824d2dfd8d012df8a9bb2ded15fc2dd5e4112dc672312dba570b2d9b9f0a2d9502332d8bbf992d7eac952d561de42d505d862d4becc22d0065ab2cf45da32cf191502ce31b062cd9d1a82cbb319d2cab5d472ca651be2ca5acfa2c9c3fd02c6fea422c6cf80f2c6bcc602c60eef42c3a514c2c148a7e2c13df762c06a9392c028ebf2c01dcf1
  | 7, 10 => 0x355649e1353ffe893532e67c352a0e83350939373502d30835017f8434fd287a34d1c21a34cf50ab34c385193490cfe234835fc434824e4b3465f32b3434cfff3403b3df33e6190833de028e337098c03363921e335a9b0e334f1c033326806b33241a99331102a833102a5c32f5b1f632efb38032dc140632c68dc532b6afdd32b0148932ac8e8132a1551e328aacd0324b5796323e0562322dd4a832246775320dab5431ef11e031ca880231b6f59e316e3c873133a6e8311cb02b31177c4e311656bb3107d3ae3102705630fab30230c9794130c4a26f30b6d8d530a656f93097dc7f308ead5a308a8d7e3082ffd1307c5741306db3a43044b910303ac828
  | 7, 11 => 0x3af510bc3ae6e1413ae45aa93ac40a993abbc6bb3a9deb413a84352a3a7c283e3a724be13a70e42a3a6bda603a46f6ad3a2a98543a1fbb5339f7320a39c454f939bb472c3995b20f399389d4395f96ae395514e43946c71739385a323923edbb3912ba4038d2815e38c5ae4938c5032e38aaebca389e3ae43893beba38879a07387cf5323839e4303837a200382ce5f438112901380acf453805db1037ccf07c37c7c31b376a4f69375c7b2a3747721637410a953735bf5a37223166371be021371bd76236fc90e836f6a56236f1a5a336e0551436936f6836817d76365e186a365b88e63654ef193622b46f35ddd68935c4726635ac22d8358f846f3564cd08
  | 7, 12 => 0x4052142b4038e347401cc43c400633023ff31e083fdde7cb3fcd58ff3fc6f07c3fbce14f3fbb12fc3f96f1e83f7518323f6527fd3f36e8fe3ef2c9303eadf8b13e82574c3e51fe3b3e4848ff3e41d5433e4085f23e2a98cc3e2909bb3e256bce3de6cc3b3dcd435e3dc8296e3dc1ee473da22b0c3d98ed6f3d927cff3d6b71c53d5db2783d4e78a53d4d12c53d35d18c3d1f58a03d1bc8603d0ae1263cf600ea3ceaa2313cbf200e3cb7623b3ca233863c9e943e3c771e663c6b132e3c5fea2a3c5cd0913c359f823c25f26d3c1234763c08061b3bfcc4b43bfbc27a3be89f973bc37a773b62a3043b4344503b41294f3b356e2e3b22fa393b02a7df3b01a1ac
  | 7, 13 => 0x450d58f645075e8144c58180448eeb01448b584244832bf2447f4c804479af274458557d444e1891443d77244433319844242da643f8662a43ed625843cf42ba43cb05f943c5ff0c43be6b5943bdd24743b78a8843a70ae543a4a4f943844783436f3207436e3a774361ad3d435ff13d434d00234334ab1843327a6c432c864e4319b93043174d5442fd434042f9159c42cf888942b870d042af24ac429786a64295a5d34280a2d34266a4e94258c7cf425715cb4234637f41e0677f41df900c41be98b9419a071c4197cdb14178af68417604ab414f51854103ace240fdf0b840f552d240ee780340e5203740b872d140b04b7940a8dbb4407bdf3d40677ecd
  | 7, 14 => 0x4993a7f0498aeb9049693c0a49309dc04922e3404909972048d1958448b2d4b048ae4b2648a98b8848a0c9da488fd2cb4888af37488041ea4879a97348724d8e486b9cc548699d5048662d424863903c4860daab485e935b485598bf4841c02e483a13a94833548e4807ea3e47dc3ca447cb8d6c47c2ddf347c20b8647b40c59479295b9474c113d471a06f246da15bd46d9577146cfadf846bc378746aab0fb4697f60b469151e1466cb1ec466217a9465237e946327746462ac2114605170145f4fb8345dc9cc345c9387e45bd00e645b799a445b5059c45b2bcb64591ff1b457b4206455cdf53455b3336453f5dcf453e04d545256a4c451733524516de6e
  | 7, 15 => 0x4e5a8cf94e4532634e42b01a4e3bf0d24e3913c14e31041e4e2ff7f04e2926384e05424a4defa2b84deb64974dae62e54d9deeb74d9338684d7c1ea04d6d7cb44d62d0cc4d5415874d24cf014d1dd7c14d121f5c4d10dd8a4d0f402a4cfebf194cc68be54cba213e4cadf95a4ca53e9f4ca19e834ca0b7c64c8b8f134c87034d4c5afc6d4c3ee3be4c36b62c4c33baa14c2e2dab4c2c35264bef9b8c4bce85a34bb6a0f34bafe5ef4ba363834b9c124d4b940b2a4b7b1bc04b6d7f204b4480574b39c8124afcfe734af0969b4aed9eef4ac781234ac5e7244aa63ad94aa208154a9c663a4a97a0934a7deab24a07ce474a06e3244a04c69849b6faac4994cde6
  | 7, 16 => 0x537d6bf5535e365d5359b3fb534c3a7b534bec19532e71fa530f7a3a530dd69552fe543752f3a02f52f219fd52bf5a8352bc8da352b64cc852996d6752946c0d528cf0845271f78f5270ec6c5266b942525dc762524b30b6522f7fc6522087b85205fd8a51e1ba9751cea8ce5195f844515d39d75155653251172c0151031a8650fcb6f250f4e59f50e7afa050d632f750d022c950b9f53e50b00b3f508bf3155073a025503e3f225029223d5013ea855011dd495008758d4ffb3acc4fe884164fc4cb894fc4320d4fb213c74f961a4d4f75793c4f5a6fd74f2af7e04f2308104f1775264f0a25424effcc8d4ef8dc934ebf4acd4ebdb7684eabf50f4e83672f
  | 7, 17 => 0x595295215922ec4658fc5c9c58c2ef5958b4e6fe58a76e4c5892eb4b5874c9ef586ed8ae5847a614582eca52580cf40058039e4a57db40a857c41e7d5794d92c5789f01b574a3c075718f8f75713e1145710d068571071d556f73cc156f3747f56f0ccf356ed834756dbe1c656d1b67056b1551d56aa4098568e5c5f567c05d5567a3c0b5679d0435675d74f565e118d56572be55618d38c560989cd55fdc57d55eaa36555e7a0d655e3586255e0a8aa55d9162255ca845455825803557784d6553eb09b5529dc49550243ad54a7a1f0548cc5b55478803b546ea0985469c3a654566bc6542a9fec53fbbe5e53dac53753c41a2b53c3388e53a92fe25396906b
  | 7, 18 => 0x5d6c25365d6096ec5d3edab75d0c7e285d08d8905d017f515cfb70be5cf009a45cc01deb5cb8336e5cb2738c5cad19eb5caae01b5c8c99095c60339a5c5656585c46243c5c4617e25c44b3105c3032b95c2c90b25c1389b15c060c965c02f2fd5be7e2d45bdb091e5bd8f5bf5b996a2d5b7c89cb5b791fcb5b6d297d5b26af105b141d745aef23a75aedd26d5add61335add230d5aca5d735ab8a9c85aa8ca4b5a9fbe915a96d7c95a910ab55a8d03ad5a827f265a656b815a64b4d15a55be6c5a2a57965a24f22f5a20f6e85a1734ea5a06035559f313b859e37c0159c808ea59c5ddbf59bf3e1359b9b22359b7ce7359adaf26599d706c597be60c596a7765
  | 7, 19 => 0x61eea8e661c7627361bfce0461bad42a61a590746178d6cc616dfee3616c99a261597ca7611e7923611e6025611c2717611b224a609fe7026092d946608aaa23608a602b6088d7de608375a0605c2bfe60566de5603fd0126031e1ba602bde886013f455600b42b26006ceba5ffed7895ff7d54a5fef18d95fcd3a315fc2e6a85faaa4325fa2262d5f83829a5f7b59495f6459b65f59a4cd5f597bfa5f4c913f5f3975ba5f165cf25f161abd5f0fe0325ef22cfa5ee0352e5edd0b6a5ebaaa545eb355125e8bce515e8b96fb5e88f3ec5e531b045e4e7aea5e3a0bf15e2ba52c5e1f89135df820a75df5006b5dee6b6b5daaf8da5d995c535d89a8245d6dc887
  | 7, 20 => 0x66c490a266c18c796678e4496673126166704cbc666782f666661737665731e36653f88966531f0b6650d3676637744d662141df65ef1ef865ee170e65e8cdc865cdf7b365af630c659ebb806599d444655258d66551e045653bb5a965033ab06502a58764ef0a7e64eac34364dd91a864bf4ef864943412646a3186644ca87664391c666438425e63e93c5863e43a6763d803d463b72ebb639e8896639a5bfb63965c286394ee456390d3ff637bac956376351f636b3682635dacf4634d2d51633cbe4b6326e6f96322425c631b9b4d6306cec262fd46c662d59e4e62b4f35b629c081662670b9e6241b5f7623567bb622d5309622d2c00622d0e096226b0da
  | 7, 21 => 0x6b5844706b13a18c6b02ee206af75d956ad963c86acfe7bd6acf03966ac5e7666ac0678d6aa9d6126aa680f36aa071206a9e81306a5e2e496a51184f6a3b765d6a18a62f6a0f01a36a0b08e56a03c48169d7167669b46fdc69a9419169a3ebe3699d812669904ec9698fcf9b698ee12d6986998d6983d67d697828dc69506ea26930df5d68e6746468e057d568c3f13e68bee2ec68badc8d68a3fc9b689eda7668939ee068832f496835f537682f16a86821e50d67f8c41b67d0bec567c3a34567b8600567a7d460679b211f6793ee46677e7d4f677670876773c1ad67712e0c673f53e16739e711672e598167287a976722ad00671d3afb670425a966cfd18f
  | 7, 22 => 0x6fd14a886fc727d96fc2e55f6f93c2616f8e9e8c6f72cbd06f6efb416f6d0f5f6f508a4a6f4a1e5d6f2bb2e66f1f7e7a6f0fbf896f0092436eec8df16edf7c9c6edf3e976edb83966eda19446ec298116e66f0826e6656486e6252416e5c8f106e27620a6e0e8d8c6e0c2cba6e09f0ed6de2735a6de2133e6dc9e3346dc5812b6dc3ae5e6dbdca856da913f96da3d86c6da0706f6d72199c6d4cc7806d2a97aa6d22410c6d0bd7a06d05ba946cfba4ef6cee2f236cdc10756cd1684b6cb455396c873f416c24c4ee6c2278c76c11f35b6c0ecbaf6c02de6e6bfb747e6bf497796ba8875c6ba70ca76b9ca6a46b8cb2cb6b8641e36b7a5d706b78b4ba6b5b14ca
  | 7, 23 => 0x75f83f6675f001ec75e8794b7590c5d1756bfef4753c1a057527fdbd75201c537511f9b974fb6bb774e4177e74d49ade74cc570674c9c23c74c9c21074c6a80d74bf007574b0d63574ada3057482b5507480d24774730a6574653a047440dbf1743129e873f841ac73f750a373d1733373ce7ba173c4e757739f2b3973952bdb738b1b167375849d735c4ac97348088d7312259072d87a3472a64171725b08b2723f8fd3721819fb721403af71ebea7c71c5b78b718803a171874d1a7162ac1e712765587124adf0711aed5170f3945670e8ab9670e5328170cd5ae47090f4657084376f7060cb4f704b8a3a704a6590703930d670025fa86ffd07f36fefa408
  | 7, 24 => 0x7a9eb29b7a822e5f7a5716df7a372d217a32d5017a1b18047a0b8ded7a038d9179fd9b5b79fd2fbd79e7095579d53504798d444f7986f49c798382f17981f19c797b37ee797a416079630d00790a25d57903deb679009c6c789de8b67883f64c787b3073786911c578390db7780e15a177f91bf477e54d0f77d2564377c708b577c666a777af7d4477af2cdf77a5ef7f779178057787b7077781631477397528772ed445772d50a8772b419d7728d683771e70057711717b76fe0e0e76fdeacc76eef22276e6e41a76e595be76dea87076dd36b976d3771076d0c1e376bbf7e376b13fc476a6eed276883f0f76790efa766a83c4765f42f57631c5f1761777c4
  | 7, 25 => 0x7fca66777fa8f5287f821f9d7f7cb5047f4a638f7f45c3837f348d087f2d59fd7f2ae24b7f29a5067f01891c7eeda02d7ede64a67e9e811e7e9642097e941fd07e6fdc217e6cc2887e66fa527e5eb0787e54dba47e4c27237e151cff7debd82b7de629e77de02e5d7dc7732a7dc5ab7f7daf3cfa7d80f1197d752d6f7d5b202e7d30ca3e7d15484b7d1299d67d09f2bf7cf100207cd8a32e7ccfd06b7ccc37567cb75d5e7ca259337ca027e27c9f7e7c7c9427217c85f1297c5a9d587c58ad897c3f68397c2e85b57c1ebfe47bdb22907bc4b9427bac4d1a7bab75987b8e05407b8cbbd17b8055d47b7c8fb07b5f89e47b594b057b3ebf417b1eb6897ab1e863
  | 7, 26 => 0x84fb3b2284f3169584f2d5e084d9170e84d6fa6084b1beab84adc4fa84a52c198498ca8e84952cea84366cf7840e973f83facee083b377ea83a7f6e48394a9d48385f6a28369a8098352eaf4834bc157833c7e948339f19c8315c73283079e278303224582d329ba82c9e5be82c03d7082b8341e82b0af5c828ae030826922d0824705c4823fe56f8236f38f822cb633820da65681ff291b81f752f781a6e3df81957b358180e0b8814c09da8147aab08146daf58114214f810ac0a180e5759f80de33ee808efa9b8077f7198061f03280583af6805199b480500fae8048c2d5803b18af8032d812803070bd802f8cf87ffd68267fda735e7fd996ed7fcd9c99
  | 7, 27 => 0x8a6689f98a22a43e8a0a54278a053d5f89dea0d689dd480289d7460b89d2c2c289c7447a89c21aea89bf680789b463c2898c341e8951f32e894e9e1a89469bc489284873891c294589148cd38901e40288ddb23a88d6051288c3bb4f88ac191588a8d2a688a143d88880a4ca8869664f885da7408856635b8838fbc3882c96a28820d24187f2185f87e5a18a87d4a50f8794a6e687693cd5875a1cb3873d6cca87276c6e8724adb5870c485c86f88a5686aa48158657e53886453eb9864345b3862f3cd3861b739b861a858285dd836685cf5b4385c9ddc085c77c7f85a3bc0f85940efa85721f6a85437c808521cc8f851f0fbe851e3772850c873e85024124
  | 7, 28 => 0x906c057390600b51903256f68fe691558fbb31f28fb464b68fb451208fa4fb548f95c6748f93bc1a8f8c10978f6f7fe28f4ddcde8f0805b78ef1cae28ed88acd8ecc8e8d8e6302838e40ea948e29d7d78df269888de04ada8dc02d048da5d4788d9ceb668d8425078d7d71178d7869e68d1eccb38d12b12d8d0a84aa8cd297818ccad26d8ca1c75b8c8ed1078c8d50fe8c839dfd8c74d8708c3afb688c39f18b8c1601b88c13567c8be58ad68bdf18848bd6858c8bc8fab18bc200e88bbc70aa8ba664528b90331e8b6a2f168b55b5f88b3b80918b39aae38b37c86b8b2d69678b2cf46e8b226ac38b07fee68af91e358ad7f6748a7a9db88a70cca28a6f105b
  | 7, 29 => 0x952591739508b3e094fd053394f28c9194e8795694e23c7194d8a18b94a95f5e94a18e23949a1183949410e39492ddb294901383948a39ea9481e9869478f3789475b1e39466b5f3944b4964941f7fc49418d2ec9413414f93d647e993d56e6b934f2dc49340ec70933aba0793384e8a933119b092fb6e8992f6b09392ee2af992e4a40692caeaba92bd2e2e92bb609592646ea3925b8b89924e3119924c63dd923619c09234e509922628d291f26bdb91f2313691f0135a91ecb7d991ec9f6e91d7069f91d39d7891b813ea919582719194c425918848ba917a50eb914fbd7e91315e7e912c679c910c484190ceedea90a4b5609099b6c290943691908ece02
  | 7, 30 => 0x98f5fe4c98c6cc9598bb66c498b3b7a998aadf4f98a20661989f5ef79897bb25987437cd986e80b7984f0df3984429e79826774797fafd0c97fa955c97d96b0b97d1d21e97cc689197c30c2d97bda31597b2375997b0ed7f97af51b29781008d977746a6976c8913974d8840974a5a3997314bdc9709d55196fce5c696d72ef9967edfc896603ea3965c9589964ecda7964c72dd96444fef963c09ef9635ae2396305e10962c2147962b57129619386496130204960e384b9606734095fefb6695feb81b95ef3b0295d6492b95ce8ad695cc8b0495c7433b9588eb7e9575de8b955cb4e89556175c9553881e95522fc3954d6df6954c91e4954c1bfa954a07bc
  | 7, 31 => 0x9cee05e09ce503cd9cd703d09cd5fbe69ca6bdbc9ca0fcac9c8ac0209c755d789c72f38f9c6d66999c50d8e09c464a4e9c3461a49c14133a9c13384c9bea9eb89be2b91f9bd8f2ff9bd4a9df9bc290909ba98c629ba8ca2e9b9a956b9b7781649b65def89b32de3d9b2df4969b2a611f9b2678409b1a9d6d9b1514779b0132a19af3a5179ae4fffe9ad2e1509ac4d8f59ab8455a9aa2dd429a84bbe69a759f419a6ee7c19a5e5fd59a56f3b59a4707359a44d5079a43ff869a1dcd2a9a1dc3629a1c5bfe9a05b94e9a01f5ea99eb329f99e092e299bbceab99ba47d099b2998c9972845b996dd3cc995d02aa99542108994ef3fd9944d26b9937be1a990e95b2
  | 7, 32 => 0xa1d18e73a1b636a0a1b60c82a19ac5dda1937491a18ed7a9a1687ceda166b8f8a1607947a14a8c27a13bd84ba1146739a0eca533a0e18795a0d4efb4a0cfbfc5a0cbc47ea0b0d0eba0a226f3a0840dbca072054ba06bbb55a05bb1f0a04acc1ea049fde8a03a73baa0277048a0195ee59fde78129fd8fa7e9fd634209fb4b22a9fa3366c9f9f4eb09f9abfdf9f8844ec9f7f2c7f9f7eb5b99f7bf9f09f7088e39f6c35d39f67cab99f56ae149f2debc79f22d7709ed37c699ecaed969ebbbd069e8fb9389e7b41be9e7167139e6f30de9e3c62459e3a423c9e33d4ec9e04d2e49df7d4cb9deb9d439dd249f19dcf7e389daa7bcd9d78660b9d6407ef9d3f16bb
  | 7, 33 => 0xa778c454a7764cf0a76cd643a76199bca75d1072a754f5c9a74ed718a747b3a1a73369e3a72e4336a715035ca7070867a6fefc75a6ea9da8a6e4eccba6df396ca6964205a6768364a673d83ea61fe198a5fd1685a5f1ecc4a5eb6125a5ac4f29a5a64e1fa59a240ca57de989a57dc04fa553fccda54b1580a52559e3a51841d6a50738fda4f94880a4f18a74a4e102aba4d4300ea4b7b929a4acb5aba4a77a7da44b4e85a419fe25a4191befa3fc6e81a3c7f93da3a86329a3a12717a37df0daa33be304a2dae39ea2b78801a2b50c6da2ae82fba28a69a4a2845a4ea270082aa26fa34ca26c1df5a26b8c33a22534a8a21667e8a207c741a206207aa1e53f60
  | 7, 34 => 0xac8550d0ac6d534eac4ef3ffac203c81ac1afadcac08d977ac0816faac08012babf9e0bdabef9063abe61769abe11dd4abd61055abbee1c4abbbc2b9abb3dddaabad731dab94a992ab8739f5ab74240fab65e7feab4e691bab49c28aaaf860f8aaf7e2b6aaf36980aa6baa8baa631bb8aa61b361aa4f8b80aa452991aa396a82aa18c738aa1506e5aa020b17a9fe6fc9a9f55f67a9ed8289a9d49067a9c34916a9c2e99ca9b19c58a9892bd5a9801ee4a97cebcaa974f4a6a9744f92a9536d8da91edd7ea91417a0a8d17e70a8a83ea4a86f31f2a862bd1da8304dffa8255610a82101fba81520e7a7db6d6fa7b5d4dca7a4a50fa78974f5a785dcf1a781c221
  | 7, 35 => 0xb23ccd8fb22d71ffb2069b61b205fc27b205e260b1b80fbab176d427b165918ab15d9913b13fcd78b1200722b0e12fb9b0c810ccb086c2b3b05b9922b052e304b03e1077b03b1c5fb03a3b95b0316723b00c731fafd86da4afcf1140afbcf292afa5906fafa392a4af98b4e8af957413af949ca3af7e5c2daf78aea8af2514f9af1c4458af0b96e6aefd9f21aedd899eaedd696eaeaf7316aeaa630baea94c66ae972db8ae93540bae49084eae45eeb5ae43e66cadf62d26adf473f8addc392fadda0e1badd89541ad9cdc54ad466984ad444677ad430dd2ad3be70cacfdeca1acf6fa26acebc603acea1909ace4a69eacd4081bacd05984accfff65accfe86c
  | 7, 36 => 0xb6a525bcb6993f14b697196fb6942656b691c51ab6837379b67d5165b66db2f5b6498d71b63e8ff7b6376ec3b62d6e66b5f29549b5ea725bb5e1844eb5d90d32b5d1797eb5c668b8b5ba85f3b5a0a8acb5902909b558942eb557fa84b54a1540b52ab44db4fc39c8b4f2b450b4f02a28b4c69b10b4c08736b4ae3bd5b48e9bc2b484ec52b466e83ab4660b32b457cd60b4502453b448d8a7b4265a72b4122ae2b40e2efcb3fa7eaeb3ddc184b3d6fdccb3686ebfb35f22cfb32ed7b1b3129c5ab303864db301dfb8b2f88354b2ed23ebb2e2d239b2db4104b2d6c33fb2c95b89b299699db28cc84eb27bbd58b275c1e6b274a0a9b26c8bf7b246784ab23f27e3
  | 7, 37 => 0xbb887e76bb806acdbb629a3abb623255bb5abc40bb35131dbb31e145bb151e4fbb08b809bb0732afbb067030baf26cfcbae2b179bab76194bab6b44eba905f61ba78f0efba5539c2ba47a138ba395bbeba35e8acba22d1c7b9f8020cb9f6f76eb9ed29a1b9ea21f2b9e986b3b9dd9279b9ca7d3ab9a82248b985498cb96a9a87b96455b7b93a9098b91f90c3b8fa157bb8d80bcbb8b1f736b893cf1fb881a6f5b87a7005b86683b3b85e0dceb8460adcb82ebfcdb802dc33b7ea4c53b7da88b1b7d3b0e4b7a8f6efb791368db77a4e30b76f4540b74c0bfcb749d50ab72f4b60b72bfc32b70c5231b70b5daeb6e2d1dcb6e02c80b6d67a1db6b24b4fb6af85aa
  | 7, 38 => 0xc019e591c0178e5dbfe09626bfd31a42bfcdd77abfb0bb14bfadb071bfad2d85bfa287cabf8fc338bf8928b0bf851e63bf653cc4bf5ad496bf3fcb31bf1f539ebf195232bf13c7aabf1361a9bf09b205befcd080bedb42d2bed1f422beb3ccfabeb019d9bea58f36bea4a627be9f0fa5be937088be6189abbe4929dbbe04ba19bdfcbc5bbdd9f758bdc5a021bdbed188bdbc3f11bdb59ca2bdae04d1bd9e2a49bd9047cbbd75a0a4bd569d44bd2dda18bd16353ebcd904bbbcd3af26bcafebb1bcaf6157bc885194bc878051bc4e049dbc3b9256bc3aad6cbc1d1430bc1915fbbc138905bbecc5edbbe6e79bbbddb92cbbce2869bbc57ad1bbbb2494bb9c4542
  | 7, 39 => 0xc532c1fdc5322978c5240bf5c4e571b1c4d9d7b5c4b44e87c4a93b1dc48575c8c4828b8bc46975e9c45ddb95c45b15b3c459605fc43bc065c3c02091c39b87c4c3827a75c3767a44c3499464c342758dc3101f35c3077362c2f6b8acc2f087e7c2e53db0c2ba46e7c29a41a0c27ec8c1c264e371c25752e9c244daf5c23e8debc23da4f7c2308c10c22f4791c22b236ac1fdb11ec1b1df49c18ca6fbc187a99ac17a5a7dc170023ec16eae9ec157bd32c14d8895c1488c66c1438dfbc13d4bf4c124aa0ac11499b9c10c93d2c10adb92c10593c9c1009540c0d0a36bc0c3705dc0a7fd53c091d8acc08bbe84c08a7c9fc06ea26fc062bd7dc0250ef6c01bb5b9
  | 7, 40 => 0xcacfaa16cabe2c2bcaac0d7dcaabf5ccca809efaca7c096fca3cd449ca011952c9fbc37dc9f8ee7ac9d473bdc9d44da5c9c45eccc9c03996c9a14cb2c966dd57c940e684c93586ddc928a34fc8f8b2c0c8e2cba9c8b2c17ac89fe31cc8964421c880ebebc87d6749c87c4895c85530b0c85246a6c847a69fc818e9afc8144c74c8084020c7e9128dc7e4a317c7c72467c7c09c02c7b58e37c7b1441dc7a6738ac78f296ec775e74ec775477dc766568bc75da8f3c72f9761c703088cc6e1ba44c6d98c4fc6ca0f67c6bcc5edc6b51e10c69e7be3c686c8f2c673f56fc66c1ee5c65ae8c0c64ee270c64c00a3c5d82793c5be154ac5b48db1c53da3a5c53b428b
  | 7, 41 => 0xceb73321ce846d20ce7994f5ce6e4f46ce6c81c8ce4d754fce4aed5fce43ae61ce317d5ace314510ce1f2662cdfbffc3cdf5d88fcdd100f8cdc21d0dcd7eb7adcd745328cd6d5593cd60dab9cd4016e2cd3e419ccd2585cccd1b2edacd18a10acd083060cce6e03ecce0ba88ccc52a17ccbede5fccacbfb1cc903b75cc8aecbdcc8ae98ccc7a28d9cc760ad8cc5dd503cc5cc0d2cc4e89a5cc4c6a16cc42fc48cc32d0cfcc32a41fcc2b733ccc2b5126cc2a050dcc23b955cc193278cc107e3ecbca0b96cbc455b9cb9f0c58cb7c32c1cb70244fcb675f7fcb61e525cb619c20cb5012d4cb4f5e73cb46da6ecb349801caf0ddcccaea07e8cadd9f3ecad9106d
  | 7, 42 => 0xd36e3768d3571d07d342b7c3d338bdb8d2f50777d2e4209ed2e347b4d2d4b27bd2d200f6d2c42d7fd2b6b026d281ea23d2816370d27b8dbbd2467e2cd24558f5d241514dd22f329fd21d77dcd21b65e2d21ac315d1f4f67fd1e29601d1d95c54d1d4b423d1cce4d6d1bac628d1b228ccd1acbdcdd18613e3d1793065d16ca0bed13b6713d11415f4d10ff778d103d258d103bb7fd0ffee91d0fd2396d0d31777d0b92cb0d06fa9abd06e3338d0232a15d008a737d000bef7cff9707fcfed907acfeb0639cfe432e3cfd785f5cfb2958bcfacdd5dcf73c5f6cf56e6abcf3ed754cf3d96becf38f447cf2aecf3cf26d599cf247e99cf1ed114cf0b150dcee27a34
  | 7, 43 => 0xd7e15ad0d7ad4458d7a8fe9fd78d448dd7806269d7802c80d7660953d75e8d0fd75c83dbd7567f3bd734ab98d71e836ad719f753d7154d41d71460e3d6ec9f47d6e2b88bd6d828a2d6b0802ad6a83118d697a97cd6827ea1d6586dbbd655a816d631ba0ed61a4d78d5fe0fffd5a576d8d59cac0ed57f7a4cd57f2f9ed558a97bd5443201d533aff5d5220327d4f171c4d4f0f799d4e7b833d4e60e6fd4dfb9a3d4d7f2d4d4c5e9aed4a7688bd44ab61bd430d163d42e0e53d4283aa2d425abe6d4191a0dd41890d1d4144138d40806fed406b096d3fcff7dd3eb1e9ad3e6f896d3d9ab78d3d3e2c2d3cbe778d3c51035d3a8e0f7d39ff413d39eec29d39223e2
  | 7, 44 => 0xdd5c2e0fdd5bbf0edd2a8101dd09d483dd076004dd029f6edcf65b6edcc9a515dcc2d6ebdca985b1dc990143dc8e32f7dc885626dc53f17ddc508e93dc46d9ccdc20ac21dc197d18dc15be7adbe0cfd8dbc31d8bdb94eee6db92e859db56675edb559977db4ac3addb0d61cedaf1b18fdaf142c3daef14cddae3d806dad3c4a1dacbece6dabcacbbda6a175ada541bdeda53e6fcda50817dda4f6143d9fa4268d9e8b399d9c9b650d9c3afa4d9a14ef6d99d1b73d984ba31d977733ed971458ed95b6233d94804e8d93d87e6d93d3743d8f29331d8ed43cdd8d66fbed8c5b32fd8b7b395d8a037e7d884ba12d85c64d4d85441e6d83b4909d825c4b2d80e38fa
  | 7, 45 => 0xe28e1f63e28aff25e283c095e2808961e27552aee26d9beee26c0d58e240640ce2405f3ae221226ae2085900e1f74cd8e1d8c22ce1d276e4e1d015a8e1c1c407e19bf309e16bbef4e1667ee2e1340614e12ddecce1028565e0d36f7fe0ce06f0e0b2b63ee06992c9e047d3e7e043c6e3e00d90b2dffb16f0dfec8c63dfdf702fdfb96348dfa83d6ddf73f9e6df739b43df6ad04adf382235df2b40cfdf273f89df0bc77bdee4c313decab7badec4d7f6debf749ede8bffb2de8a8201de82e586de7f0b8bde7d5890de62cc22de50ece8de4bb1a2de41b497de262b8ede1ab4d7ddff65f2ddfdf8ebddef4c47ddd97f6fddc760c1ddab454add926bb2dd6aec7f
  | 7, 46 => 0xe8ce7feee8bcbbe0e8adb9a5e8a202a5e89acd90e875b9d0e851aed6e84b01ace83af2b5e82fd38fe80b65fce8008769e7deeac6e7d853b3e7d106dae76c92fde7642472e75a9efae75814d2e75621b1e72b167be7253829e71705cde6f6866ce6e489dbe6d3c175e6cd35a2e6c7ab20e6ac88bce680779ce67be0c3e6711f6ae645ac2ee645392be6449e4fe6320645e626c786e5fd94e7e5fd9163e5b41e25e541dd61e5377c02e53126b1e4e8984ce4d8e469e4c12274e496ee9fe48f5f95e42ad462e41a242ee3dc344fe3ccc9aae38d9811e3764d97e37129c5e3412cc1e31177c2e2dcb27ae2d1c9bae2d0f16ee2ba2073e2b7708de2a82170e2a3a791
  | 7, 47 => 0xec99ef6dec87d0bfec7800eaec65f72cec5ed828ec489e51ec20b13cec182ab0ec15bfe8ec0546f3ebfeca63ebfcdc57eb9e1ad9eb9e1840eb9651bfeb9304d6eb8f5511eb676dd0eb5f51f7eb406b8feb222eefeb116ad0ead8cca8ead47602eaa7a853ea8706daea698b8eea6043fdea5d0618ea5b94ecea5236fdea51b237ea44fc3cea40e8c9ea2a6b8dea181b8bea0fa2cbe9fd841de9f1eafae9eb6b25e9e2f6b5e9e08265e9dfdbbde9d791d3e9c4d5cfe9a3ae34e996270de9840b59e97f6b1ce97615a0e975e383e96de7a6e95e1494e94bd022e93d90ece93b0ce9e935373ae92ed55ce9060583e8ec555fe8e77ad7e8e53c0fe8e13f4fe8cf8ba4
  | 7, 48 => 0xf164bb2af153a027f12c364ff12222e6f11b9632f1167821f11428a2f10c90d1f100029ef0f73096f0e4d49bf0cfaa24f0be3d76f0b8a51af0b619e4f0a7d2fdf0a4ef4bf0923f3af07d3df4f0799319f05897d3f0546a64f04df3e5f04abca1f047ce9cf0345d1af01e351ef015cc17efdd8b4eefaeb364efa703a7ef95be8def4c051def3e65bdef2c4c96ef1d3646ef19bf5fef015542eedfda63eedc5c93eea09446ee9542c7ee91d2c2ee894606ee12c54dedf34286ede6024cedde780deda96069ed7b3b92ed75d9f5ed53f630ed41d782ed3bdb6ded34212bed2d3eceed26731fed105b43ed07d4aded03d35fecfead04ecf6989eecdc5d87ecc5cb2a
  | 7, 49 => 0xf5e07775f57b24d7f5471d38f5373f08f517e2e5f517993ef50e11a5f4f73e89f4eb32fbf4e6b36bf4d0f0ecf4b303e2f4a6bcb5f4a4c9faf4a1f9dcf49876baf4971a05f48e01d5f4893941f48492a0f47c7deef4782ca3f469dc77f43f2e9ef4211c37f4168d58f40146daf3e6b4a2f3e12f91f3c801b1f3bae781f3a8a818f3a1f4fef396896af37a052ef378519af37209e4f36d6c95f367d1f7f3626c71f35650ebf34f0363f338464ef31a1c8cf30d830ef2d81a6ff2ac5dc1f280ddebf26e0304f245a6a0f21c6516f21bf636f20fcb3bf205c88bf1ce1097f1b3849bf1ae6274f1a7b5dbf195bf85f18e4e24f17d4aa1f17ad68ff17420e8f165d328
  | 7, 50 => 0xfbc1bc8dfbb66340fbafb367fba57992fba175c2fb9c1d90fb88fb78fb668744fb62f4eefb3e6e67fb2f82bafb2e4632fb2be108fb10d8c8fb0a0772fabf7c7efa5b25cafa56b6befa554296fa546e3bfa2f0f11fa25ad8bfa12ce2afa0187f4f9b38880f9ac9fd4f9a363a4f99b81d8f983372af9554771f9552142f94176f9f93a5051f934e92ff91c22e6f90e8a78f901849ff8c23d46f8bf77a1f85099ddf82e5cddf82530ccf821a1bdf81aa65df7e8ff29f7c43d1bf7813a1af7717167f768559bf75b3d8ef75095bbf736251ef709df5bf6f1dafbf6b5bc52f68e4a3df68bde85f66b780df654bea4f65218f3f628a10df60c94a5f5ece40cf5ec92fb
  | 7, 51 => 0xfff6394affe6a257ffc58e99ffc4e429ffb3f673ff8c7447ff8906a9ff86098aff46578cff3d1588feddf582fedd3cb7fed227d0feb1e9e7fe7e7e7afe770e46fe69f639fe5df694fe30a46dfe24198cfdfcb7e4fde41d6bfdd56cc8fdc7d984fdb3f8dffda5885efd9d02e8fd676c26fd6382d0fd3ce5b2fd0c453afd03f230fce06d1ffcb864acfc7614e9fc68f957fc6071f6fc37fc8cfc045716fc02cecffbecfc38fbcc8b3c
  | 8, 0 => 0x18ed5c0818b98c20180f157b17c028151773f9151742223f167ebc1d167506e1159b56a61599e57a1568bc1b14c25be7147be17a147387c814445611141f8fdd140ddc32133606d912b53745128177ed126f593f126ac74e11c9fc591183fcbc116093e11106cdc710eee49c10dfc44d108a8de8106602d21026e8da0fff73020f970d4b0eccb7400eb2ba8a0de1f81f0db3a33c0d4c5b2b0d359d660d2e3d660cc838990c0c577e0c041eab0b15b6280a4a1809093db6800907828d08cb2a350801277907a3890607852a5a075d3abb07540f0806d33f7406940e550544cdf604be9b5d0499b2c103e57276020fff7e01c0cf2f0132a60a009cec3f002f4827
  | 8, 1 => 0x33ac494933833edf3354954533513a6032db8bcc32c96d1e3265f7993263f9b831701ec5315f0dca30797d6f3044248c300c253e2ff1212a2f1583e82ee5f83b2ea7d59d2cf45da32c9d909e2c33b3742b7a0cc62b384c952a9cb8fe2a5066c52a339e292990644b292c0d9728a5bcb427a4a97827928aca26c74c062563fe1924f1d90e24ba3ed62358f6eb2238b79e21f40ce021d460ea21b4474221a9023c2136416c204508b5202503f91e586d1a1d42c60e1d0c61251ce606691c91f0b51c8d2d2f1c5279301b96e8611b54b30e1b36540e1ae554351ad3e37a1a52295d1a51558f19edd2a919b15e6819959b0d196926bf194eea6e194d07b419179537
  | 8, 2 => 0x4d476b1d4d2e4be94c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc54a0c99e049e5240849c137dd4937a4af48a30f484749554c46d9577146cd9c5045c57163455fb1d04541e848452bb7f644aae862440fed9243fdcee443ee7c4343cfd02243cb0728438a011541a234a6412582f0409e34a4400015073ff1a89f3fd89f2f3fd242ec3fc0243e3f643da43f521ef63e7442283d9cd9ed3d41059b3ce7d84a3cc117773c79d3023c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a3a4a87f9395780d438f32a203889bf72387f886f3860df7e380b1a5e37fc88ca37a1d1e4376a4f6936aa157735db239335a83339
  | 8, 3 => 0x655be55d64ede01564d6e24c64bb1a68644d152063e020e463ce023662a89ff762740fe861318505611f665760f5b64260965ffb604bbc7e60364b425ebd6c475e4f53365e471a635c6c86d75bf8a09c5bc1505f5b8a9b545b7badac5b5cf9ab5ab5abb15a44828159428c4e592b668a58bcfd2358652e3d57c46348571071d5567057c4563a36375619d07f5514da2a54f4fcba54bb11625400b90d53fc1e2653e9ff7853d9ee5053d9433553ad13b65325690852d41b9452b2351451bfab7251b439c45123e0195111b38450c1bb7d50ba5f8b50a840dd509f8ca34f85907a4f4e6d214f1d7d8f4f1c75a54f01e97c4ed13bb34eb1e7524def43ed4dcff4e9
  | 8, 4 => 0x7a076bf279fc07f67985c097797a416078e4f5a278d7caf178ba6f2e776a85b476e1ad9c76cf8eee76abcfae7673e45e7663a7c676518918764401fc75a337077584e273749a204b742c1b037414985b740279ad73f742fa73ce2359739f2b3973793d24724ff73c71e9018971cfa26f71801e44712a2db970821968706ffaba705b213270519bba70227bd6700149d46fef2b266f36b6b86ef5db166ee55b736ea16f056d97aec66d42739e6d16df326ce0bd3b6cd46e566c33a3606bf2d3266bee9c076b5b14ca6b3d020a6a75398c6a314b076999900369904ec968f8c50e6874221a685bd80f67a3692b679e3ab86640f86d662531cf65c285b8655e0be1
  | 8, 5 => 0x9452b81d93080b4c92e1305c928a05769242763791ffdd0791505196902d5b0c8faa1b9f8f95124e8ed4acb68ea1b5b78e3118c78dbf9f568d29a2818cac4f718ca877188c5ba5cf8c27a7848b9a7c8c8b3625d88ac1d32889785c7f8969c355895dd9a188c8f86088c3fb85889ee77a87a846248726336286bb2776861a5c8185823cea857f377784613cd484135e958402ce3784013fe783f3378c83d13bd983b31a7d836a9b7e8319913682fc9636824f20f681a2fbbd816c4ed8814773118128f3f38124f5e780d29a3980067e947ed5e67c7e2a903d7dd7bdf57db0481d7d57e2b57b4367897ac3e1087ac297f57ab727867a98c0657a5bb7ea7a5ac633
  | 8, 6 => 0xa6bea662a65d0717a643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da5c07eeda57263d1a558841ea553fccda54e664ba549f6c7a52b97c7a4c9dd97a4c92733a451de4ea3dc3944a3d3d878a304b735a156df12a08ce91fa05927dda039bc45a022680c9f9b20929f36c9de9e86591b9e626cf09df24a1a9de491ff9ddb52d89d717a869cf9c3bc9c6b500d9c4dfd449c31e4e49c26fc249bed4a379bca85189b4c7f429a8d182a9a7af97c98a7fe43988b180e98440b229839f57d97b3be8397a2ad88979476b8977c745d97181da9964fc4fc960bbbd995f9626495cb9afe95b97c5095a70165958aec45956af0e4954959739542aab194ea2150948431fc
  | 8, 7 => 0xbf75efa6be769f18bdb79b24bd541193bd4946fdbd15572dbb70a784bb553d6fbb389c78baf2a1aebab4727aba7a062eba2b822db9fc0058b9a45e1db981579cb93140c9b9046fc8b8db3bf4b800f691b7b328feb7794bf6b750509fb6b375dab5611d4db535655eb51da5ecb5111350b49043bcb41a71fab3ef6d88b3c7f7b0b399a266b35ff266b1f1f8aeb1838f47b0bd8805b0b06ff8afe37ca7af7aafbbae6ff2a8ae5dd3faae08364cadb8d1c0aba98afbab858806ab7128a0ab2b8525ab08b705aaea7c7eaabb0592a9d2705ea99d0106a9536d8da92e1f67a91c00b9a906a98fa8fc3611a8f48ae1a8dc75baa86f1acca7de7870a7787976a6cb0c5f
  | 8, 8 => 0xd6363344d58f793dd4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d277431ed271ba71d23eabb7d15e3226d118e234d0bc3a17cff609b7cf7791e2cf584eb3cf54f589ceb7c1d8ce904c00ce16f6e3cdef810bcdc8ba32cb78c448cb5da1a9caf302b8cad7f953ca965058ca94fea2ca93785dca5896e9ca3cd449c9ad816cc972257ac92fe007c9123a57c90dcec6c8a2587dc88323f1c7fd48dcc7b1441dc7abb727c77d5d96c76b3ee8c6579413c6457565c638f60bc58557c3c5825014c5742e9cc5547d17c52d073fc492f2f4c33bcbb0c2157f87c1ad5ec7c18ac36bc182a07dc09467eac088584ac026c9e4c016ba9bbfeb7902
  | 8, 9 => 0xeace13c6eac36ef1eaa4dc92ea7e1bbfea5d0618ea57a2c0ea36d74ae9f6ba3be9e3dfc4e9877a69e9430aa7e8f3ed30e892c0b4e78c552be778fdfae72b167be703cb5fe6c3db03e4ee680be45de151e4386609e3a3bb46e337d007e286305de2182b15e1f09bdde1edd638e1c02f6ee1175dc0e0b0bd65e042b81de03fa7b4df1c1212de2570bcde199192ddf5fcc6ddce86eeddb2f137ddae2572ddaadc85dd44ebefdcf66048dc9be9a1dc06615adbe0235adb7c6105dae1e332dad70576dabcacbbdab6ff36da5a94e6da067d68d9e2caf7d963f390d916e5cfd8286997d7cf11d9d7c3a15ed7a6873cd6fa1347d6a4388cd69e5019d676da41d6494daf
  | 8, 10 => 0xff89d50dff257e59ff123350fee73185fed07470feceb7ccfe87aae0fe09dc14fdf7bd66fd1304b1fcc46471fc4e4806fc453af5fbadfa39fb8cf931fb25dc2ffb1f7172fab21684f9d0f0ddf8437cc5f8037aa5f7a272fef6b00b97f6a010b9f63e7977f57b24d7f4ed8e48f4da989ff4c886ecf4b6683ef4643038f452118af36e4cfcf2feec90f29bf981f2084b3af1de1c4af1dccc71f198da04f179c596f0715766f071128beee28738edd8922eedbd194fed95a377ed6973f8ed070007ece124ddeccf062fecc677f9ec9f0221ec663512ec4ae460ec01c0ebeb7d2b56eb6b0ca8eb5bd121eb0c2808
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1eab44034e5f2c308d43a869fc708d5a6c68acfd0c0a94172c02871deb40748eeb158ad0fa4234630a0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff744efaef6448b58423d084ce73ba4536017a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xaa010a60400204d4100c0000409800318067081354024000000000000008c006881049001020d1800320000184204c030000000000000060020454300c00000000000003800c0058813008ca30409808008146455301003b04082c602007650005901400e2902600248000020515300c062a40a2860200514c00588140040b1a80980801d835481009003884082c60200014d8500854028e30a40980801c4204c004900000c210260180d10c0058814008eb08409808011961081301000008c10260180f148135040400
  | 1 => 0x8e9020b180800816110130100000c2102071800000045081201001028a1806000000000000008000000000002800d85008530240b088a980801d546081301003888c9026020020501058c040060328408248000020416300c07b26002c40a00765000590140240b1a829808000030014214c09028698009200434c00588140000102600246020036144204c0000000006088280119204c0301001800b1026020020501300c0400409a820180f650c0590d4026e9020b1808000021514104c0800ca980011813001a45481400
  | 2 => 0x3088a9806040000081300805020d18009200760c1058c040000102869806021e30016205000b240a2860200001155108130040980030248000030016214c09800302c40a0067481454c0400e29020b1808000061540214c08006a28840980000c4510813000030a4a8806000036145204c0102c0a2a60200474813000640000102821806009d06016301003aa409800920000000000000090010a6002460400214c0008c080040a0a601808008130040300ce902861808000021545300c0902c221a602007610d0590c400
  | 3 => 0x1806a0046049930014039000000c02c6018120519104c040040a326002480000000814008063a6002c40a00000c00081230240b1a8a980800dd6148130100102809800320047481414c0400eca180b21a8000021455300c0bb08082c8020100185204403006e9026000c801d83041630100a3a4098009200001185148130040a1a0b1808000020514300c063ac2902602000018420412300000820a10a6040051016204c00008ca8840980761010590040040a326000c8000030006048c08006000c01181654810080e400
  | 4 => 0x30244000026414038c00004098a6018000095300023028a9020b1808019c2050d30100000ca80407181764c0058c14028cb0a409808000061481300c0102869800320073519204c0400001026000c60200450c4018c04000022842903c64c005881400000008a1804031530016205001ba8c10260200000000008110a000000000000dd930016305001028098009200404c00588140000000000000100016514018c0000c21020118037481300124006a9800b10280000204c0008c040040980091807610d0590c402
  | 5 => 0x1b0428246040063101400c000000000000008000031012201001020101c6000036402048c0000a0a888698000000414c020100102869806000030014038c08000022a409008008103812300000000100c4020000114300808000022a6010080181430c03020021a0301c60000000814048040000180201000001a20412300003088081c6000035485008c0800001a820900000002040e201000344281c604000001643480000001aa0110080119204c0300000000301c4020020416300c0000001a8409008000025402202
  | 6 => 0x1800100c6040020455300c00000d1a820980000d535002302003288680c600000010d038804006aa1a01180000004544020100102868246000000054048800000012a801008008140402300000000001c20200000c0008808000020260101000590590d300000aa429806040000006038800000028880900000851040e302002180b21a60000000162048040000180091008010d058813000000086a18402000010d008804004080c071800000020402201000002a01c4020000016204800008a9026018000081500c5300
  | 7 => 0x3088a9026000000081048804000010a0110100181454c0300001aa6000460400404d4104c00004c980091800000041504200000000010a20e0065081048c0000001a820100000000080e202000346a10a604000010430080000c222a60180000d520402300001b20b10a60400464d4104c00000a9020718000099500c53000000c0702460400000c130080400c620209180000590590130000000a62024020000814038c000040804031800010d430023020000082188400000000e048804004ca286018000081454c5300
  | 8 => 0x2000b202600000000004840400000040910100000404c02010010aa62026040036416404c08000018a6210080081404c0300001b2409806000000806038c00006a9a809180000003001220200302861806000000055300808006c8040318100000310022010031a8081c6000000002018808006098003181000552141230200232408046000000101018804006c80409181001015010530000000001882080026500300c0000000040910080000038122000000000000000006050d430c000040a0a601800001a30006302
  | 9 => 0x3288080c6000000085300808000022a01100801845050d300000006a80440400464d4204c00000000c011010000020440200003088081c604004354c404c0000a0a8042981001592050c30000180010246000063101018c00000012a60100800d405885302002b042a1a6040021441300c080040a2a60180000003100620100000a221a4020006895300c0000a21028698000184434c030200000a210240200464c1018c0000c01aa01181000003504020100000a002440200450d4214c08008c804031810008151101300
  | 10 => 0x28aa62026000046481038c0000609800918000000410c4201001026a0046000016416434c0800a6288809800000040500201000008a988402000000000002c008602c869810018443402302000000018020200000d410480400000822010000081531013000010a6a80460400068c0048c00008c80409181000d8204063000031880a00604006110d048c000000102829008010105900300000006200c400000010d300804004c82c809810000035406201000826a10a604002550d300c00006c1020118000059450c0300
  | 11 => 0x1b20b1026000020540434c000080a808298100099450c03020021a600046000000002038804004280407181001193000e3000010a0b1806040006940214c0800000040310000000104122000000c0702460000068d4204c00008c9020318000095405003000000040a084000000101038804008c9800318000000404122010000060004402002140e048c08004ca282098000000304c020200318808246040016416404c08000102807181000814350c3000032a4082460000068c0048c08002a90a801810001a35041302
  | 12 => 0x808044020043406048c0000c220209180001010080630000034428246040043416300c00000000c091008010005901302000002a8244000026414048c00000002c6010100115450c0300000344081c6000061101300c0800409800118000000500c42000031a8281c600000014c414804000022a20100000d535012302000008a9804040061481008c00008681c09180000c1214c0302001026001c6000040402038c00006ca280118000081430c0300003284081c60000650c1038c0000c2a1a861800018440500300
  | 13 => 0x218a221a6000026540434c0000c0a0a011800009940006300003188a9026000000081434804008ca8042981001844040230000000868244020000095300800002ca28601810000050085202001820b1806040036015048c000040982601800008510412302000000b1804020065085038c08004080c09180001953000230000000a021a4040040500300c00008aa28409800008100812300000006a0044040001816204c00004088260180000d905901300000000a01c402003050d300c0000c622a209800010d43006300
  | 14 => 0x28840a026000046545204c0000ca18207181000d9450023020030880a0060400000813108040040a1a01180000d535085302000002a9804000000105038804000100c091800014443501300001b0428046040020415038c00008c982091800000030006200000002001c4000000095100804000d02809181001844350130000000000042020020414038c0000c221a0718000085154123020021a0b21860000304c0048c0800c6a028018000018058c03000022a6a10260000000c00188080040a0060180800d810412300
  | 15 => 0x1328001c6000020501400c0000409a82098000101400c0302000002a004400000010030080800000040910000000514c0202003188a882604000010d01880400030280718000041500853020031a8a980600000010403880000c2202091810010d3504130000132600046000043501430c00002082c4298100101300063000010a86a186040036081048c00008aa28601810018c40402300000040301c6040005414038c00006a02c40980000c00500e300000002098040400204c0038c040000028071010008135402300
  | 16 => 0x20201024600000010531080400002188690080118204c03000010a0102460400000c4100800000101c09180000d9204063000010280180600006110d038c08006c82c609800010d0590c302001b20100c60000264c0018c00000018a60101000004150420100000a22024020036041048c080086288869810000041501201000006a80c4000036481038c00006092a6018000119104c03000022a6a0826000046481048c00008c9800918000184404c0300001aa6a1026000036015048c08004a82c60180000d850485302
  | 17 => 0xb1884020065485008c0800c222a609800014d531013000021a8600c604004350c008c00008aa28011810001a53101300000004a8804000000016404800006ca8a409800000030012200001820b1806000040414038c00006002c6098000081404063000000080a004040021414038c08008c902829800018c404023020002a0a01c6040000144204800000022a0710080119254c0300001028081c6000040500018c0000c622a4298100119314123000032a0101c600006110d008c00000010203100000c001812300
  | 18 => 0x3288081c6000040495400c000000228209010018035402300000008a00440200404d4204c00006c08201180000020181230200000208804020040485400c0800c221a60180001014000e30000202600246000010485008c08008aa1860180000002044020100004070246040053144404c08000008009100000d9058c1302001320b21a60400000c00388080086804031800010135402300000040b10a6040045481104c00000020a601010018c515013000022a8a004600000000013041000868040718000195430c0300
  | 19 => 0x21a6000c6000000114018804000020a031008008505841302000006000c402006110d048c08006c92a801800011545085302000002000c4000056085404c0800c29020718000000450c02000032a861806040000104100800006c9020918000095454c030000132a020a6000001814038c08006a82c409800001a531013020000040824400004654c404c0000c0a1a01180000994001230000232609806000030016304c08002c8040918100119050123000002a0a0246000000000000028008082c801810019443406302
  | 20 => 0x31a809806000045416204c00000028886900000c1454c0300000000b20a40200000d4008804006ca284098000015050123020010a208046040045416300c000080a0003181001944040e302001b0208046040046441038c00000c01c091800009543500300001aa8080460000001040188000040a8886980001193000230000102808246000053544404c000080a000718100115430c0302002020b10260000214d4104c08006ca2807180001941040e300002020301c6000061101008c08006a9a801180001154500e300
  | 21 => 0x2b040a1a60000000851048080000000000060010d35402300000300702460400264c0038c0000002026210080115514813000012a80980600000014520480000ca0820718100184535013000021a0a01c600002050d018c00008aa2807181000c130006300002326a9026000000081018804006c82c209800001a300063000028a6a102600002050d038c00008c82c4098000000150c02000010a8a80460400464c5008c00008c8aa6018000081304c03010021a010246000030002018c00000022a209000001a25500300
  | 22 => 0x348a9026000046441048c00006c902011800018c404063020022a4280460400000c4048800004ca00011800018540500300002326a0246000006514008c00006c82c20981000c1404c0300000000a80c40000001040088000040a1860180800d53000230000202030246000065402048c08008082c601800010d350813000020286a00600000000040040400c6a0a60180001852041230000202070246000051416204c000040a2a609800010d3001230000202600046000000105008804006c902601808000010002200
  | 23 => 0xa824404000010d038800000002c801010000035012200000002aa00400000010c038804000001c091010000040006200000004aa00400000000040440400001aa0910100000430c0202000000000c2020000081300800000010207100000004350c202000000a02440400000c0008800000021a8610000000405002000000042a00404000000203880000001a84290100000450c5200000006a80440000000162148080000102809000000000100102000000010220200001414308000000000600810019440406302
  | 24 => 0xa81c40200001003008040000228209000000043002200000008080c404000010d008808000022807100000004340620000000a021a40000000d5204800000029880900000000590020000000609804000000105038800000028242901000003508120000000030244040000115314808000022a629000000000006100000000a02440000000004344040000028071000000040412200000006a082404000001630080000000aa0110100000454c0200000000020820200001010388080000082601000000043012200
  | 25 => 0x8001c40400000d5400808000021a011000000053105200000002a81c40000000c104880400000008208000000434c0200000006a0044000000041008808000002a07100000004140e202000008600c4040000115104808000022807101000000180e202000006281c4000000085430808000028a809000000015402200000000018220200000c1048800000010a8090100000404c020000000a62024040000016104800000018a071010000041501200000004281c4040000115038800000000082880800004300e202
  | 26 => 0x4282440400000c504880000002020110000000000c41010000040882400000010c04880800001aa0910000000434c1200000002080440000000d404880800000aa801010000030402202000008000c4040000000430404000018a09101000005050d200000004080440000000c0038800000020a01101000005050c20200000868244040000041038808000022801100000003000e201000008a9824040000015038808000010a609010000015412202000008002440000000003104000000102861000000053501200
  | 27 => 0xa2a1a40000001140388040000228429010000040002202000008682440000000c10388080000218091008000045485202000000018a202000010d31480000002806290000000000021000000040a1a4000000000038400000020a091000000043501200000000b21a4040000101018800000002c62901000004540220200000608244040000016414800000002c20901000004540e202000000a824400000010104880800001aa20900000004040e20000000861804000000115204800000021a6010100000204c1200
  | 28 => 0xb18240000000003044080000000208810000020505200000006081c4000000100038804000021a82900000002150d202000002082440400001403148080000000208800000040012202000008a10240000001454308080000082071000000000040101000008a80440000001143148080000102801000000041412202000008600c400000001641480800000aa071010000043500200000006a882404000011400880800002180710000000450c1200000006080440000000c10188080000102629000000041501202
  | 29 => 0x629804000000015048804000028880901000004300220100000801804000000016404808000020a0110000000454c1200000000b18240400000164308000000000208808000043406202000006a90a4040000101008808000021a07101000003550020000000a020a40000000c50088000000218011010000031402202000006a8244020000100008800000022860901000005110d202000008088240000000000484000000182011008000000040100000006080c4000000141414800000028a861000000000002102
  | 30 => 0x18a20000000002144080000000628810000000081100000000020a20400000004304000000000808800000000012102000000001c204000000043440800000000308100000404c52000000080004402000001404880400001a809100800005310520200000a6a0a400000010003880000001820710080000404c12000000040a184020000016430808000002c62900000004050c200000006a9024020000000404408000021a2090000000430c0201000004098240200001053008000000200091008000050105202
  | 31 => 0x82880000000010010000000001822000000000430408000000060080000000010d100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x90040801c060140400c0200400
  | 5, 0 => 0x8c22084110801f078110500705c1d01c1c06c1a0641805c160541404c120441003c0e0340c02c0a
  | 5, 1 => 0xc41b0d42b098340cc010c8110c4290c02f0b82d09c2c050110ac260a8290a027068070981a09424
  | 5, 2 => 0x120471180109c45110430c442104051003f0ac310983e0843d0f0110ec3a0e4380a0370d8190c401
  | 5, 3 => 0xa40e15c5604c550a45409c530941b1485105c5006c0113c4e0404d05c171301c0784b0dc4a05c49
  | 5, 4 => 0x40a0045d0f8691a03519c66194640142906035038630a462184171801b17c5e1745c16c5a16458
  | 5, 5 => 0x600d1cc5b01c1a1c8710ac1d1c04a09c130c8141bc3c0a0170c86e1b41b1b014044291ac0d1a827
  | 5, 6 => 0x14310c81d0440e130110987d0387c0cc311ec3e1e828050791e011044771d840098321d4740445f
  | 5, 7 => 0x9c3521c8617c8505c292104920c1b10482204800c417190370a0190c47f05c7e060570a05505c31
  | 5, 8 => 0x24857244900608f028601086d238262348c22c8b0043f0ac5703801070552282910401224322202b
  | 5, 9 => 0x9c1504326c352685e060391cc9905c9809c5b074972580106c5d2543e1680e2505924c320dc28
  | 6, 0 => 0x2ccb206cb11b0b02bcae2b4ac2acaa294172a4a829c5e298a5290a328829284a027c3905c9e11c9d
  | 6, 1 => 0x318293145e05c482dcc430cc230429300bf2f8bd2f0bb2e8b9284b82b8322881706cb72d81b2d4b4
  | 6, 2 => 0x5cdb368d9294173601b288170ac170a41735cd63541d350d3348d1340cf338cd330cb328c9320c7
  | 6, 3 => 0x50810e4813b0eb05c393a8e9284e8178e7390e60501d050e53901d38ce2384df0a4e037cde374dc
  | 6, 4 => 0x310fc330d20e4fb0ecae0749d3e8bd204f93e0a5178f706cf63d4f43cc173c8463c4f03bc3c3b8ed
  | 6, 5 => 0x431090ad0b428b5425084150717d0640d0509c1705c3c411034090105d00178ff3f85e05c173f417
  | 6, 6 => 0x5c1b06d1a0e5002050346456461170e516454390e9141791306c5e1781b179124451043cdb4390d
  | 6, 7 => 0x4a12749838494f4491233f92240c3a450e32b9214811f178173e4de4791d3491c40cbd3f4f146c17
  | 6, 8 => 0x5c394c5092c41739c1b05d353e53405d334c93131d034c12f06d2e4b4170e4bd4b12b2052a4a4e9
  | 6, 9 => 0x51417511435081717941189404fd3e179000513d4f0154ec3205d3a0a5394e0e72882905d3733936
  | 6, 10 => 0x564d55615706d5655439551531e9520f0ca545504614f53817534175314b3bd17529495201751d46
  | 6, 11 => 0x2f4c91196505c9f074e7590e758cf958961580a505c26074a12955f5795d5715b4a85e0e4174c55a
  | 6, 12 => 0x3d16e5b41b05d404cd6c0c8bd06d6b41c17349430e56a2641755d690e49e05d6859c5e43166594b3
  | 6, 13 => 0x5d7a5e4bd22cdf5e1050f0a405d585dc1b5d83905d755d16e0e56b5cc5e355725c4bd5097022d6f
  | 6, 14 => 0x5aca22945e4618a5390e2f5896218705d5861985611836098106d805fcc65f97d3dd7c5e4a01797b
  | 6, 15 => 0x45d982d0295b59765995075945748f4585e64d92645846418f638bd05c6a634fd0558c62cb05cca8
  | 6, 16 => 0x690294387868da20517a05c14329a16819f05c176781d6759c05d3e66c1706c396685e3a9993485e
  | 6, 17 => 0x4b4c36b4e76b0826ac466a91c3f5a93dc815fca26a1a7699a52042205d7c6541751c78654e207417
  | 6, 18 => 0x5db86dcd817817289a36d9316d4812901705c176d05e6cc1b0e5b26c4bd1781427ca26c1af6b815
  | 6, 19 => 0x475c6461c5711c37096e67db12adc16bc15179c06fc176f9bd6f0a705d625f9bb05c173edba6e44e
  | 6, 20 => 0x179036bdcc5b01d31d62674bd5d4a205c322f9cb05d1c6c03b444bf179ca295c97207242429659c7
  | 6, 21 => 0x49d7754c1774dd4324b73a91074cca748323fdd10add073da8694aa739316d50573417120d217827
  | 6, 22 => 0x6cd5775dc76cff5601d05dda764175ad9406c962956b7616c051185ad19518e96c9d73a0fe759d5
  | 6, 23 => 0x7a1e71792d0f1e6795e406c170a41758815701e3789e1780a147439315df3d1de290d57701b1203b
  | 6, 24 => 0x5df127df0274170501706c17561ef471ee1788b22c017b5086bdec7adea178480e5e9329e70f017
  | 6, 25 => 0x178967eca47e9a0355f9259857e0f405d5806cea7dce72041b7d81d7d5f4309f34ec393a9f24e579
  | 6, 26 => 0x80e0240ca2804d51782905e0023c140e0a4549ff05dfe085227f4a247c5e7f01b708212884805c1b
  | 6, 27 => 0x7bdf42f51c82e0a824b105cdf2a13b0a5396105e8217062c0181ded818174c12f204d26d04881604
  | 6, 28 => 0xe5d08551d8503903a1317839848e268c39638a405c178441b8403240dbc2c56e3120f1e20e8360c
  | 6, 29 => 0x5e1b0521c4161b0e6050a481205cb4ec5e868968645e178c268e180e415051af68d592d4ef85e16
  | 6, 30 => 0x368b74741716ca888cfe05c15051e1888cd5a6213848187029880ca87c9e878224505e8753f6a517
  | 6, 31 => 0x7e899178db530d239cc4074290545e8a1bb89cc44462661e2505dd56e8a01b0ac2958e89027204bd
  | 6, 32 => 0x5e5074c5a306c290e4178b45e05e2c4050517c3a414de8b22b5ac1722e2a3141b259000556830229
  | 6, 33 => 0x17a368d417865a506cbd8d1148cc172b968384de8c98005e3167e308bd68349fa0e4e374e2e2a4d2
  | 6, 34 => 0x8fc1706e3e8f41768e0b0e4f08a0c92f63c4252d05c148ee3a325f5772390addc05cd240e385ae37
  | 6, 35 => 0x4e8a1914393d8d29101705ddf355d50e439674b590e4230a4105e4079d284b43866d3b4615e6cc81
  | 6, 36 => 0x2064a924176e0e77ec170a6475c6486b8142ce476a8ae2ec174b54f05c1b4f85e918a553e03528a5
  | 6, 37 => 0x62c4705e4f3241d121c42f41b06c395624e2c4e705e2184db993417931ce6201d92c292c41565417
  | 6, 38 => 0x51da4c4393b41769a5505c1d05e540e83994d7568e524c5579488105e5139527941af93cc717817
  | 6, 39 => 0x960a20a5c8204a217a134f8991789e17a2a2645e880a12065705cb106dad318b505d1d204299587d
  | 6, 40 => 0x289d305d4c290294ecc9984170866005cb72d62606e5f52a5e4501b9765c0565805c1796e5a9641b
  | 6, 41 => 0x7481788e6639d583ee03586653401432c174ec785f2644751c7613139dfa05e632f6620e55094a1b
  | 6, 42 => 0x9bde86c66e9b4c44a4ca45cd5310ce05e1d17a6c5ac2b9acf917a6a06db39a4c73626845c2799c1b
  | 6, 43 => 0x32e0f8e56c5ea7505c27051589d27322e20295b45e9723699105e729c59105cfe70d639c0997ace2
  | 6, 44 => 0x61e7f8127e60c292c57e9f54115a1c05e7c9ee7a0e5af2942b9e678204489dd079d8f80ca623c417
  | 6, 45 => 0x644a505d8406e3e5b85ea127c6d48117a8205e515d417a0c5e355090e6823fe81800ea7f85ea0014
  | 6, 46 => 0x6de87848fe4616405c7d479d04ba682d01707686328295892aa15119c1c205d5b0a111460174c993
  | 6, 47 => 0x2891c69a0fa3e8e91ca042c1d05e8d05c170f28c658aa4368ba285e51a892954f05de407417a21c8
  | 6, 48 => 0x17a94a18e786d255b9b184cfd49417a4e93a49f8a45ad05c5e188e70f0394f9592aca2a40bd5fd1c
  | 6, 49 => 0x6d9fa60ce8483c6c99706c1786417708fe074a40a57f17a970a6965141b67d4693e954f92e0557a
  | 6, 50 => 0x4c4f33bcb48fe062853851c99a84b15114fa829fa31bea7a9d2ba9c05c4e290e789415a6e9a28a99
  | 6, 51 => 0x34aa90e417aa2a7441318b9514324ca98bd2e8d25cc487a4a13129da956440ea46bcbca8c39a8a58
  | 6, 52 => 0x5d03656ad05ca2461778e0a2ab2653a8172d5a5a445e05dad0ae0b05e66aada80a5f428aaa85c27
  | 6, 53 => 0x4b417ad1e54c503940dcacc1765ab2ac41705d3177c395604eac11b649d0abca239c17ab90531ca4
  | 6, 54 => 0x2901706c173889d91ca53d6214d41d72a57076b8178ea53d325e8e7add037a904ad98706c1b0f2b5
  | 6, 55 => 0x6bca174aba11c177f4f441c39786b952017694e788a820553f05cca6e99f6e0ba1781d848d505cb6
  | 6, 56 => 0xafc3970a56afab78aa2051d2baf49e05c14950c92047d3491c4c51128abc2a12444617288b7aed5c
  | 6, 57 => 0x6fa1247cc2b08464ed344e4171789f050175ac4678017259a18087205cc90e6c10ec393fc1bb011c
  | 6, 58 => 0xb250534ac85620b71e0b05ec70e41b2885e4c41785e266de5fb1ac59796a7aac425901b0ce2709bf
  | 6, 59 => 0x308175dda945c14446cc871736bc8105e3a425140a6cb424d305c9606cc9a881754014b29c9178e5
  | 6, 60 => 0xb48fd62103b46d005ccfb3dfe7196b3a8390522a05d6b2f6ce089af20662b345e0e41468dbb05ca8
  | 6, 61 => 0x5cf15ded817ad76eed6b541505eac486032892d2b195b50e24c6d305d515b169204aa2dc1705cc9
  | 6, 62 => 0x405cb348270e90005e7825817b6d10656763085e786dab66b01b0b7654ba561a345e215b9311b017
  | 6, 63 => 0x8bd6c3799fb7d2d72ede6751c05e04266dd05415562dc2057a56114159a40aca5285032813117814
  | 6, 64 => 0x1a02066155177348a405c39055540cae03f4e70e4e75cc729541b09c5e
  | 7, 0 => 0x5c17928d35e8bdb9e6b54d1ebac1b6daeaba6e8312e7b9ae50e6e4b28d33f5abb8ee234c1723ee1
  | 7, 1 => 0x178174faf3bcaf28daf16541705ef0bb0c754c396d2ef54eeebb553bb0398a53b54c176d1d005c1b
  | 7, 2 => 0xe6fc0e6fb9aefa0e6f905cbdbe439be0cdbb83a3d13e68d3bb9ef7bd90405ef531017b981b34af4
  | 7, 3 => 0x5d03c0c5e40db6709e14c5c28d2edc09d07e701c02ff8d17505d1e05504bf8173d1e10e4a9bf6be
  | 7, 4 => 0xc2cbdc2b09c170854f07c181572f05bb41b69d1dc12efbc039bcc1b0e96b4f91dbb6f2b281705c17
  | 7, 5 => 0x47b10c3ef054eee5af060541b2851d30af78d2f205c39c3b0d0e6ec54e9d0eb0cc32ec654cebf8bd
  | 7, 6 => 0x6541738b0a5a2e954eecc6b192f49fc6317c5b1506f1440c39c4c1705c1534c17c4b1006f0fbbb11
  | 7, 7 => 0x54f24c8d03c88f4c87134fb2054c17479cbc7c15c7aecc4cf44791d54f1dc443ac71cb4113ebd31b
  | 7, 8 => 0x5ea74b2ae7ba953056cacaeca2b9b60e72ac60fdc8c1505f29ca03a05f10296e369c3905727c9b25
  | 7, 9 => 0xbb73005ee7b8c9f0572f2f504411d07841bc12f2c8cfdcb8174ee212f415c18392f72d0e9af05f2c
  | 7, 10 => 0xc14c9cd1f92f5f906ee1c0700be5e105eecc4ca943aed39ceabf33354ca643b3205d53c2b31b9d1e
  | 7, 11 => 0x5631abbcbd4531aaf914ceb393f417122fe3ddf9cdb304c6e3ce337bb736cd5af40c17be6eacad1d
  | 7, 12 => 0xe93b7e439d033f05705bfe74cfb31285b67403905f23b8f3dbb41705cd231b3cbf81b0eaf6ceef1
  | 7, 13 => 0xd2723654e2cff4896f47bdc1bb970f5d746346e78bcbdd16f1d13433d01706e740e91dc3f42bab41
  | 7, 14 => 0xca953d40ce05cbdbbb4fd3b41d36f1cd5744ec1705c5ecd11dbcc17d32e76db4b4ef4a05c1705c39
  | 7, 15 => 0x2f417d4d68d4af262cbdc5af254f454ede1b8c1734b188db36c24d234cd3c222117b5105c1705cce
  | 7, 16 => 0x4775830b5717b56bcaed05f553081b2f503d3cceb2b2fd4d144ec15c31d034d0e92af9d501b40d31
  | 7, 17 => 0x4796b65d53c25c2c1a6b41274d67124175b34e6bd262f54c17c91d0d26f24775ad66118851405c17
  | 7, 18 => 0xeb5d388c265f1540c397e75cbc439654bd45103b9f15b9903bb10306cc4b9d1e39cfdbb1e1c8417
  | 7, 19 => 0xcd0c4d8d53c3cbd9281b54cd39af62bb817c1307478170569ad841bbcb13d835f2a723d7a2f2f6f0
  | 7, 20 => 0x7870254f664ed14b9f29ba439b9ef1411954eee7d957ad901b8bc172a70aba4d3d5b4f055145a34f
  | 7, 21 => 0x1211ddaee565f5905ee9c24b105c17c8f6ad0cd3da417d83681e9536bf67b8cf405f25bdd3e784a5
  | 7, 22 => 0x27d5370ae7dbb69d9c171217540c5e05cfddb5040e5c2b8f050a4eadb1cb54c1b06c1734f3b8d83a
  | 7, 23 => 0xdc0fdc90bdb283a72f0706ccac5503b8d0edbc17c6dfa452f0bdb48c24398d327885534eca905730
  | 7, 24 => 0xd0f72055cb054d3d8715bb344d18bd31eed2f57505cfe3d0170e815dc4a9d6d1ec8e3478cce7e6f7
  | 7, 25 => 0x6f7472dcb450c2b9439d391405e34d9df9d791ec41f905c3a0e49f51b52056e90e4a5057732f62f
  | 7, 26 => 0x914bd06d044ef7505c3ab8762cb8d34513bbb417cef10478b205ccd4ec17bb84872dd07e439ba4bd
  | 7, 27 => 0x55e3de0d32f6f6dddd7ddb0705c15c411dbb83a8bca8d716ecf50ebeeeebc75f2f448bb10e0572d
  | 7, 28 => 0x65c175a0d341015d734fd9b7c69d0335736bdf7bc52e7c5730bc81705f7a338d5c56e30e4bdc2779
  | 7, 29 => 0x5c3a05f81c04396db80bd81705f4fb981bdff06cc0a9915b65eb7edf6f22a6fdc68390f039ce5d7
  | 7, 30 => 0xeb7bbd51edc4d23d017c4eb605cd3bdf0472cd3b9903c243acaeebbccc90e41b8849fc577bcac5e
  | 7, 31 => 0x47b49bf0c44ef43be41bc122fe11534ef28e0f52df4398d2e905cb26d815d25cbadb13ba7822f6ed
  | 7, 32 => 0xbb3644ec390eb4654d0305c17bcb0975f07d47851781778744d7d1daf8bdd68c2d8817474f434c17
  | 7, 33 => 0xba71d06dd705c170e9cb43b04e1d0305c3941710c89f9e1b41b8ef90a4390e4d30e83cc603a9ade1
  | 7, 34 => 0xc0c170e78a54d03c5719bab4905e348bd1e2f4d3c3f89bfc3933b5e449b6057656db5f2f41765788
  | 7, 35 => 0xe6ee0571cbb9b672eeae3417c8c15db9f905ee70eb8c786e33d1d0e2d1e0a5684f8a839ef1bcb62
  | 7, 36 => 0x784cebc2b64ef914123440c17cdd3ee40172f6e754cbdc8d8b0e727e3c3970b524c4c2e390374017
  | 7, 37 => 0xb9eee54c1bb9f6ab8716e010305f93d7f9206d3b5eb7bc8ef2bdaf174017d741706e9d9af26cc104
  | 7, 38 => 0x2f7965d795410c2d7c15e50390e43a06ef08d10305704e4d1d68f5272f0943a34294399af944ec17
  | 7, 39 => 0xe49fdb0bdb2a3472f98c28ca9ac17c33066eb05bdb8cd1aea8d039c193bba9530eb975eb6c05553
  | 7, 40 => 0xe4ce4ef13c9f9b45389e0f09c8c17c4ee7ce1c2e681b884a934cd3d7eec47b99c809f45017cc2f1
  | 7, 41 => 0x54eea0e49fd7af305f4f05439bc9facc6f2d3c1b72d8bad91e0e53105f64b91cb0e706657960e710
  | 7, 42 => 0x5c3adc62f54d1e2f4ceb878abc839c4c15bf4154ec1705d97b862f05f9de730bcf3275d53b5d4d3
  | 7, 43 => 0xbd95306ca540ee7de3a305cbd06ef2e8ba10eb21c9fa05acd3c9f9fb981705d03448d50e79e54f33
  | 7, 44 => 0x40cbde990305efe34af2c4cfe34ba572f520e4178d8ea40f6e38968d7ee3cac17e475b324a934fa4
  | 7, 45 => 0xe7a9da0bd9af98ea103be4cdbbacae9d1429905c2815c22eec251e4781ba86e60578cc885e30914
  | 7, 46 => 0x40c1bbcb57e822fc6b5f32634d9d04dd5afbc81705c17b9faa47770d44bdd9b50afaedb9c39b9417
  | 7, 47 => 0xc56ec0e74e7841744817bcb5deb0a13a995b8415d7ebe17995c63170e786ead030565d06cbd34c17
  | 7, 48 => 0x3d32b2841b4fb108d017479033d2e9324170e9532a13b05ee66d0170e70bc1f2cbd7272f70fbb158
  | 7, 49 => 0xeb4d233839bd81b0e7ad4771934958b9b28d27452f6210e6e6ca1b6348bdbbb6354d6806f27bd968
  | 7, 50 => 0x348179acbdc4327c31a706de172dd0b8ef9c56f272c1705f074f81706f28d3eeac25cbbb2e9d3d3b
  | 7, 51 => 0xd3ee1309cb05ee3be72c0e9d005ef0bb417ebcfd8841705fae05cbd5e817bc153bb5c20eabeea2e8
  | 7, 52 => 0x2f78534ee344995d70175b0170e7b19ad53cc2fb0eb52c2a6b05eedc4310c190e47abe0e7b072ef3
  | 7, 53 => 0xe41705cd2d511e657aa6d95306d53bfc172a70f05f6b27fb3c4ca9bf01706ee7eca6bddef9ba790
  | 7, 54 => 0x5d682a4c74ecbdbd8a5bd817bb362740397e70fb993bc2b7fcdf42dcc3940f545a103c8f520e724
  | 7, 55 => 0x5c15c56f705417ed8d2475a3c3c17b2aeee2d3b05d1ebd85e478d32f5b6ed6e46573b337b4bb707
  | 7, 56 => 0x54eab9815478c4ee792057b805d95be705c2726d4bb74ed042f6f2c643ae932b34c17bcb302a0c2
  | 7, 57 => 0x369033481517839bb81505ef2d8335ec595bbf16c23bab8c1b72f52c0112ea904b8f4abc9b631c1b
  | 7, 58 => 0x3285e30b1d27d3b05f61be4a9bc01768c3906ef772cbd4134fdf4d5055950e74f2f7060e7bbc2d14
  | 7, 59 => 0x5cbdbcb7d4770605cfeca2f95a09f54e119aee60e62f34c390eb130541547817c9eeaaf8ce4ef01
  | 7, 60 => 0x2f793ed1ab7e73dec8a5babbd05c150eae7d7c1705eca295b605eeab843acd3bcd2752b9c174791d
  | 7, 61 => 0xbe49fe432b6d974baeefb8c1b7841730ba0bc4bdc1ca105cbdcdc17654396564aecf4ac183a34fb2
  | 7, 62 => 0x5a34fd06f206ee3bc71334d1e34975bd33d41415d7fbec126bb8cd2da2e12f439de9586d30fc88ce
  | 7, 63 => 0xbf0e274175b28176ac1772fb9e8153d111e2f41705731e2715ba70f2d6e7e46f2bdc3ad3aec05504
  | 7, 64 => 0xbc3ac4ec15e181bc26f2b9104eb50354c176daca06dc240cf42c93e7e7bfb95f90e505ee340bb975
  | 7, 65 => 0xc9f3eb291e8872ad7db6d3b1905fc105cbd478d3c8c3978727f03820e41bb8facc575ab29c2d90fd
  | 7, 66 => 0xc1c39d5b06d5baedb11eeecfdba706a750306ee3c3b08db015708f405cd12f6f12f53b40ca8c272c
  | 7, 67 => 0xd491e0e5cb05d8b65f0a47746c2b8fb8c39db81740c9f05eee72cc78d1e3d83044383ae801734968
  | 7, 68 => 0xbdb09d701be83090eaec0e4d368c1b655535d0cec8e21bc7af7411e05f13475a347b07afb4d47761
  | 7, 69 => 0xcf4d33f6e717b30d5b52054b2c9fc205cced3c1705d1e06d31bab62ded53ba93d72db6ea5cbe27bd
  | 7, 70 => 0xbbbc3c577cd6553b9d75e2d5333817bd8a92f41754f7cc193bd4bbb0e439055043f42905417c8c17
  | 7, 71 => 0x65d315d5b634eee38afcd3eca41313d3597c5f09cd904b983905c5e05c29356ea3f41740d05df0e7
  | 7, 72 => 0x4ef150e707b983a34fb7de09f348a98d01705da7e34cae803a39dcb2999541355294bd5d4d2ba6ed
  | 7, 73 => 0x8db06c1386b9c173476805cd305ca58d338be5cb05cbd2f6fecc2e2d6f0ab8fc49d1143fb4405d14
  | 7, 74 => 0x543aee5cbc4398bc784cfe2fbdb6227c1754cbdbe76705c156d81727f8605d31b94172f70a5d7ae
  | 7, 75 => 0xe2bb647b10654d305eedbcef6056be40f0754c17bc4155d0a9ced030e51e7433865713bb09fd67a3
  | 7, 76 => 0x4ee344c41505dcbd35b6bc4c934d68056cac86f7c6367da97a2f4fd29953f090505d8bb856b34ee6
  | 7, 77 => 0xc570084417d3c15bcbc5884f4d4df9e6d3e34b4bd753ee3cbdbd2f30e70cb8dcb34968d4995d34d2
  | 7, 78 => 0x2f64ac12ea06eecb8e21ec953ba9e1561d7be417478bdeb017ba8d34fbb2c6749b9f44e043a2a2f2
  | 7, 79 => 0x7e4bd70815f1b9806f5b38ae8efd04bca344f81554ecac41af479b6d7f37286ca3f56b40eee6d2be
  | 7, 80 => 0xe4a9a8514bbb30ce5a30e98bc46e15ae4505fb5450176578d438eae8f2bdcd53bc017c183905f37
  | 7, 81 => 0xdbaeae153e2f4d3e81686bdcbc8f06412fcce32b34c15e7f3cdb25d30b072c9750566bc3f6cba575
  | 7, 82 => 0x5c3954c17b8c3930aca054bdce1cb3d0fdd4abeba4178bc39de35cbcae6e5f0dd92a1f1f22eb13b
  | 7, 83 => 0xe417bc8d2ad9cbe71b7c2b5df213bdb364b85fac9f524ecea6574b05f1354dcb75cf43f72e4fbb3
  | 7, 84 => 0x72c3a7e45ebcb5cb8c9fbd5cb914d3cc1cbde0170e9e341017e34f40e53ec1817c1c39325fae58ce
  | 7, 85 => 0xbc8d3bb50e05fb8bdaed5a11dea31354ccd5a38f05c3940eb674017c66e167d75e2c177434f40cce
  | 7, 86 => 0x450c2e5f6f72c3a40f6eca553054a5cd716c57bd2cb4405df944b0ae4ee3ecd0e05c17d52347e575
  | 7, 87 => 0xe80bd05cfdbb745f2ee705c1bdac3a72fca34f2b05cd3e32743090e743bf2f735f27b8b8f9b54c15
  | 7, 88 => 0xbd91e05417b9b460e417b9f1d06ca9d0aff4531072c175d017f30ce0ebc20e9534ee6bdcc17f2553
  | 7, 89 => 0xf2953b99d705c17bdf0972c1740fa3bdf7354d1de249f3d13ec5aea32710bc815b8705178390e417
  | 7, 90 => 0x33817bc9a7562348d308d77cd06d6bca01b05ee330b9cc1c3a54c1540ccac71b6914170e6b654f27
  | 7, 91 => 0x6d315cc4173d386c553e40c174faea05f86b9c156d8a575ef7bc0a105cd2844d1e566b06d030e4fe
  | 7, 92 => 0x3f78e70b62c2503709030e704e44c48d34f05fb131f5232abeec015be01540fcebe41bc2b0b06d75
  | 7, 93 => 0xba41705d5305f62bd995d72f2b91e105f10c42f02f41bd7f0d27c3969f5fd92a1c97810541b69c15
  | 7, 94 => 0x47b52d3f4c05c3905ef834b0f47b2cc1c1b6d90ec1b5c0e6e7f3c177e43a3d2f75d74d06f29d5df9
  | 7, 95 => 0x3d3200eae72f41727f67479e13d2e734fb40e41b5a03ac56eac341754fd0d7e4a0e6ca72cfd54f8f
  | 7, 96 => 0x6f2cf4b5c2f73b05c17c17738bcd34136e05cd5c45f9bc4170e72b6d817f4732bc55340d1e2a768
  | 7, 97 => 0xcbbd3bc817bc81772cfdeeb132f503cc30c8d11ec2c1bc8f37eb43ac56f2cbee14c553478bdbab87
  | 7, 98 => 0x573370b7b05ecac3ef26d9687435d43b1547817334a905f3005ef5e0ef105cfd708febc91cc9cd3
  | 7, 99 => 0x6d83a05dcb0eb060e709b8dcb05f023093bbc32354eecc2621b84ced481bdb221bd839bb2f2f510e
  | 7, 100 => 0x4ef090e45e54e21e066b411cb389cbb8c17d1c173d37abc2e7bd9af5d7ce30a6ba779470b4640ef2
  | 7, 101 => 0xc6d3154e5dc2015cf4392f70be711e05c39b8f1539d032f69dd7d0505f6dd5cd2f011e06cbd72f5f
  | 7, 102 => 0x54df9f4328be50ee08a805f123f8d3179b672f63be11d4c72a4ed1ebdc1be85530e4ca05dcb452e1
  | 7, 103 => 0xb86ebb8e2fd4b06297ce7e49f
  | 8, 0 => 0x34cbdb870cf5f9edc83906ee1b87dbf67daf64172f7c6f601bf5f72f5ba0e74bdf5b9df56ca0e4bd
  | 8, 1 => 0xf63a6f839d05f95dc8392f7def73d5e9bd7c3395e9bd6f81cbd4bdfdd3dee77ddf6795bdba0b8fdc
  | 8, 2 => 0xe57722f7a6c311eb87e4f86e42f503cafe3f78bd05cbdf8ae10e772f87dfe98bddd3d6dd3d872fe0
  | 8, 3 => 0xc311ef8c3ae83e2f8cbdf87d7f96e3b87d7f6fe1bd8bddcb9d057d8dd3e0dd3e4b2bd8dd3daf811e
  | 8, 4 => 0xf84d347b72dd3dadd3daf7b9ef5b72f5f72f61032f79df581bf8553f63e0f94bd2f7e172f95f6017
  | 8, 5 => 0x54fdfdd30cc2be0f6372e9be3f8cbde54bde9bd6b2ba6e7417b8772f63a6dd3dab87d5f67a606f72
  | 8, 6 => 0xb90bd2f7a6b850354fa0f8bdcf8772f672be781b2f7e0f5ee172f52e7774e57e1dd3c6f8fdb0e8d3
  | 8, 7 => 0xf7fdfe5774dd3a0f8b0cf7ba0f8bd7e83d8f679ef5fd7f93d9f73d9caee340c17f87d9e9bdde8153
  | 8, 8 => 0xd4839f1b74f6bd840fd5e7bd7e9b72bdba6f879ee98bdf97a6f5bdf40f742f79db930c40fde2f7d5
  | 8, 9 => 0xf1bd7f76e3e83e440ee1e83e22f7dbdd3da2f5cbf77e4f90170e7d7f70d3dcae1f72e4e9839e83e2
  | 8, 10 => 0xb2ba0f87740e7daf84bddcbe5e9be5f5f9ef601bdcbe3f93c605d1e47ba6f1b9edd3e3f5fd8f8903
  | 8, 11 => 0x2f7c6dcbd9c3372f60bd2f7e0f8fd8f5b95f58bdf1b9df677234f0c2f7ddf57a0b93e1f9503f77a0
  | 8, 12 => 0xe9815f770af93d8f7fa0dd3a0f8ae4b86e12f7e1f5fdbf830ab87ddb9374f6b95f7fa054cbddd3e4
  | 8, 13 => 0x40fdc34f72e83e2056e1e57dfe839eb9015f6fe4f603ae9bd7e77e3057d90ebe154f952f7d80e817
  | 8, 14 => 0xf94bdf67a60eb9e40c1bdd3daf18bdb9372f57e4f73e52f7def7cd372f52dd374f6817b84bdf6fdc
  | 8, 15 => 0xe8372b915306cbdb87dfb87e1dd3db2f7e505f9ef8fdaf93c6b8fe5f7fc6f870ae82e1f87dbcafe3
  | 8, 16 => 0xe83d7e9817bd91ef8795f60bdf97a0f88170e7dbc33e072ef6f67d7e9bc6f77a6f80bdf63d8f7415
  | 8, 17 => 0xdcbd605fdf05f9df6374f6fe1f639ef8417f57dff6fdeb90bdf7dcbdd3d7f77e2f7ba0f643af93e0
  | 8, 18 => 0xb87db2f6caf930cb86e1c33e1f703ae983adcbde47ae4f87a034fe50ebdef9503f8fdcdc91ee9bd9
  | 8, 19 => 0xf5fa6f86e172fd9f87722f7dbb84bdf5cd3f791e54fe0e55032f7c6f93e0f830c40c172f795e57d7
  | 8, 20 => 0xe7774f69cbd4b0af84bdf9772f54bd34fd6e9be1f7953f8772f7774f68bdf97a0f743ae83e2f6bdc
  | 8, 21 => 0x3e3cafd50eb0cb86e105c152f7dce9ae42f5530e417f5c17dcbd7f8fd60579e0ebd8
  | 9, 0 => 0x1032f5030e83a40d030e9030e9030e83a0e8bd40d0340c3a40d032f5032f5030e83a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 4 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 6 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 7 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 8 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 9 => checkCutEntry dom_39 roots_39 5 s ws hint
  | 10 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 11 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 12 => checkCutEntry dom_27 roots_27 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_304 : ∀ i, 304 ≤ i → i < 305 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 304 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 305 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 z5_256) (range_split z5_272 (range_split z5_288 z5_304)))))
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
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1286 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 1280 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1286 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 z6_576) (range_split z6_592 (range_split z6_608 z6_624)))))) (range_split (range_split (range_split (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704))) (range_split (range_split z6_720 z6_736) (range_split z6_752 (range_split z6_768 z6_784)))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))) (range_split (range_split z6_880 z6_896) (range_split z6_912 (range_split z6_928 z6_944))))) (range_split (range_split (range_split (range_split z6_960 z6_976) (range_split z6_992 (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 (range_split z6_1168 z6_1184))) (range_split (range_split z6_1200 (range_split z6_1216 z6_1232)) (range_split z6_1248 (range_split z6_1264 z6_1280)))))))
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
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1204 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1200 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1204 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 z7_960)) (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040)))) (range_split (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120))) (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200)))))))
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
private theorem z8_256 : ∀ i, 256 ≤ i → i < 271 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 256 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 271 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256)))))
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

def target (x : Fin 6 → Bool) : Bool := (6072256289604566954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_126938__k11_aux

theorem PEqualNP.Outside.V_meta_126938__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6072256289604566954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6072256289604566954 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126938__k11_aux.upper, PEqualNP.Outside.V_meta_126938__k11_aux.lower⟩
