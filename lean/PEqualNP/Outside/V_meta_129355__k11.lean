import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129355__k11_aux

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

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff0f00ffff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xaf00ffffaf00ffffaf00ffffaf00ffffaf00ffffaf00ffffaf00ffffaf00ffff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfcc3fff0fcc3fff0fcc3fff0fcc3fff0fcc3fff0fcc3fff0fcc3fff0fcc3fff
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5f555f55ffffffff5f555f55ffffffff5f555f55ffffffff5f555f55ffffffff
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xafcc3fffafcc3fffafcc3fffafcc3fffafcc3fffafcc3fffafcc3fffafcc3fff
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1fdd1fdd3fff3fff1fdd1fdd3fff3fff1fdd1fdd3fff3fff1fdd1fdd3fff3fff
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaf005f55af00ffffaf005f55af00ffffaf005f55af00ffffaf005f55af00ffff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xafcc1fddafcc3fffafcc1fddafcc3fffafcc1fddafcc3fffafcc1fddafcc3fff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(16, 0), (20, 4), (28, 12), (16, 24), (28, 24)]
def r1sG : List Nat := [16, 20, 28, 16, 28]
def r2sG : List Nat := [0, 4, 12, 24, 24]
def mpG : Nat := 0x1f
def pool6G : List Nat := [30907054424064]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000220022010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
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

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 28, 29)] (by decide +kernel) (by decide +kernel) low_28

namespace S_30
def pairsG : List (Nat × Nat) := [(16, 0), (20, 4), (14, 6), (14, 10), (14, 12), (28, 12), (16, 18), (16, 24), (20, 22), (30, 22), (28, 24), (30, 26)]
def r1sG : List Nat := [16, 20, 14, 14, 14, 28, 16, 16, 20, 30, 28, 30]
def r2sG : List Nat := [0, 4, 6, 10, 12, 12, 18, 24, 22, 22, 24, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 2
  | 4 => 36
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe45641826c2e3513
  | 4, 0 => 0xf07cf129ecbe9476e028efb8def16efbd727352ed3935756cbe2ed49ca205762c8c87686c08022b9b8ae3f5eb7a01356b3ea7dfbad69f779990b9b0d943eba598dc7532887b37cba812b85bc749c160863a7ba1b6188e16b604cc400586372363f3835163bc70fa53adbffac340e52432d9ffeca2d73ec1c24531d1e19065d3c13c324830f8b704b04b078cd03fa9c15
  | 5, 0 => 0xecbe9476e374b20ee17a4c91c9b6fb73c84f0f71bc639874b53bdad4aeb30c78ad69f779a757d74d8f1068278dc753288908f2205afd4e8e586372364f93a7ba3c68d64536e74ff5268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaab54000002222222255550000aa88888955551112aa22aa250005000
  | 0, 1 => 0xa0a0808015541556a80280005050505aaa0aaa111115556828282855005500
  | 0, 2 => 0xa0aaa0aa0000444682028205500440000aa00aa44444446aaaaa8050505000
  | 0, 3 => 0xa8a8a8a814001402aaaa82850500000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x830188203
  | 4, 0, 0 => 0x496674120054221e54424a74426474899254222054121e54220ae423525441587422c054425454105094400a74218054
  | 4, 0, 1 => 0x25cb34226534222e54424b64222a54124b34215934204054151254220ac4200b342224c422005420d094120ac4220124
  | 4, 0, 2 => 0x220ba4224b34251254ca3054
  | 5, 0, 0 => 0x221253a80884c908b424aa0121254221256280882b1088324aa4424055011002a111b495481424aa0424a74221382a91092cd624424aa2221255
  | 5, 0, 1 => 0x892cd324424aa0221254
  | 6, 0, 0 => 0x221254
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1ce20a1cfe3e3cfffe3ce3c
  | 0, 1 => 0xf3e1c3e3c0c1f3ea1cf3ee3c
  | 0, 2 => 0xfff000e3ce3c1c35e3ffff3e
  | 0, 3 => 0xf3e000ffff22
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fc80b4cfc0fccfccffc030
  | 0, 1 => 0x304fcfcb0cc9fbeb7f336cb8
  | 0, 2 => 0x377033334c883474b3ff8330
  | 0, 3 => 0xb7ec88ff6300
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 28 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 28 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 28 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 28 then wireAt i else 0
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
  | 4 => 10
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91ded9ff56dd7fd24dc84f0f71bd212104b53bdad49c109db461c2f0b03d4dffb603f3aa1e
  | 5, 0 => 0xe7827bf7571d9d084f658861360efcfa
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
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 36 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 36 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

namespace S_45
def pairsG : List (Nat × Nat) := [(33, 1), (37, 5), (45, 13), (33, 32), (33, 41), (37, 36), (45, 41), (45, 44)]
def r1sG : List Nat := [33, 37, 45, 33, 33, 37, 45, 45]
def r2sG : List Nat := [1, 5, 13, 32, 41, 36, 41, 44]
def mpG : Nat := 0xff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x55c27442
  | 4, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33330000000088880000888b30000003300c0c00000c0c222200000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x88b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffc4e6ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf857d4a650
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_31
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (20, 4), (21, 5), (14, 6), (15, 7), (14, 10), (15, 11), (14, 12), (28, 12), (15, 13), (15, 31), (16, 18), (16, 24), (17, 19), (17, 25), (20, 22), (21, 23), (21, 29), (30, 22), (28, 24), (30, 26), (28, 29), (30, 31)]
def r1sG : List Nat := [16, 17, 20, 21, 14, 15, 14, 15, 14, 28, 15, 15, 16, 16, 17, 17, 20, 21, 21, 30, 28, 30, 28, 30]
def r2sG : List Nat := [0, 1, 4, 5, 6, 7, 10, 11, 12, 12, 13, 31, 18, 24, 19, 25, 22, 23, 29, 22, 24, 26, 29, 31]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 29
  | 5 => 278
  | 6 => 214
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901f44cdec0ea509e98ea146f5de4251acad95480add9497f22d53c3910d0e0f03bcb72ff6ab75b9c4eb3bb592ca8e4f428a82f47e59511b8409507132565c6e9d26189ac97567b1d0e50d524963dea9bbe31b6e61e2e5934001e489d4d1c77b5a0149094830dda8ac80bcb28be03a04e2a
  | 5, 0 => 0x350d3d2934e4218034ade1b23424281433413e513311365a32f3ca58306ff6c0302ce6762fdcee3c2f6cd3132ea0f0322bc73ea82a529e2728f7e97628066cdc2565d7d12346a7b022c05eb221a9b33f20d08b5f20bbb07e203054331fb5ca211f047b6c1eb483321e33f1491de835521d1c39c61b3333781aadf19119db30fb17c271a217428cee17371abf164c8f2a16145c7414392a9913db9d6b12a81bdc11cbe63c1108a45f11031c0010a60fa2103905f40ef46d2c0e24eb630e1076140dc07dda0caec5ce0b12f7dc09b3068009a7fd0909286ed908d8769f0871e9ba032e4c67025dc5c701b535c901aacc5a0174bb57011480e400f814f70027d797
  | 5, 1 => 0x6f1ea2956e28a4d16d3267f56c6f13c16c1540406aaa10b36a537b2e6a0382f468ffa2e568f51cd5684073cb67c7486c671f8e1767035dc8660f5bc4633f9436632c2df1628f69c0623f7186612db6235fa65ee95ed8a8425b8117fa5ad72e8b58f770b158dbdd6458a222a757ccb1cb5756871055d6da12550d7fce53e27d74526e3f6d51e7c38651d7be1851c83e9351a243e1518ec82e516bb4234fd7d7484fc88c7e4d5cb00f4c72cea84c06f15e4bbf15c54a115ac6469586a64589261b44ae6f08433c455d42ec4d23428d989c41fc7f0f41f0a53841d7ccde3e8d0a05392a38fa38aa544638856c7f37b45682378c1b0b3760bd9935d93f8535a0f1f1
  | 5, 2 => 0xa6f4c566a6ba2748a5959dcca57d1fdca4f6d530a4c96bd5a4249164a2aeaeeca1afea60a1a53fbca09b4a5ba01be3fd9fec37c79fdbc5ae9d9473019d73a7da9d6c431499b3e2859903b80f98b3bfd595c0f2b295b6fd7c958fe1c7958edb969556cb7293f241e08fbd3beb8f348c1f8d43e94c8cf3f1128c99edbc8bf165c88b2aac9d8acfdfff8a93f45489ebadcc88c0f0ca884c0c6787d5401186b9a03584970c6b842d2a0f83429086825e80c88203cfd681c090f681b3d79c80ea46798070fc6a7d8d07447cd6ad037c02fcc9797721737934792378f2baf978ee2b6074fc4aaf74b2612274b21ad274a255737336c103733005eb72fdbff86f9e8749
  | 5, 3 => 0xe6946fc4e5632a44e38b9b62e1c6850fe00cf3ffdee9315fde7a568fdc85943fdb59c1c8db403163dac9111bda5c3dc9d9652b0ad94f82b8d6f63c5dd3f9f4f4d3e09163d32203add1f9b1f5cfbd835cce39eca0cd411603cc3c7f4ecc1e6727ca4375cbc9d0813cc9b38948c7a14220c600567cc5b05e42c5328e0cc51bba08c4e295d2c48378e5c3a697c8c36bcc95c2992c75c26a5805c15454a7c153ff1fc0d1327cbe82b3fdbe19dfc8bdf0b9f7bcd21682ba6b7f67ba1b872db93c5655b7c89aa1b7a3286bb68e57c8b60ad86ab4abcc26b4a73beeb3c864d8b3429a87af81fc54ae8e567ca9a4543aa8e4f428a84bc1f0a7bccb1ea7680dc9a744bda0
  | 5, 4 => 0xffafb849fec88cdbfe568b57fdfac46bfaf7c734fa5e6fdbf6f65b19f61ff3e8f5d60d4bf489cb05f333b5c6f0370f67efa0dd07ef317dcbee0f43ccecc6ab02ecbae960eabb74a7ea7e7151ea2e7917e7bfa2fae773e703
  | 6, 0 => 0x526e3f6d5171b7b950ce08e54fb414b64f6aa5084ad7f59e49a52f424975830c472e25f743e3189343932059428d03543fd137863f4a3df73f1826db3c94afaa393824c03623390134ade1b232d3405c315e8b5630b117c62f7dd14f2e71161b2e0794482d994d782c56ab272c50a23e2c4f21532c4e578929d57b0529bbdef928ff012d27bebc3027b9bfe125bdec562565d7d12515df972216817521c6893b1fe940211e754a051e69702e1e3bac671e2ba0b81e2551cb1d3eae291ceeb5ef1b2ce852151f25271495c9761463a74f1288ee2a10ad4cad105d54730ae759fb09c4ccf50974d4bb092faa2e08669b7e0728aace019d2ee600dfd255001d64ce
  | 6, 1 => 0x9e13164a9dccca159d7cd1db9d4bf3ff99c05aac992a284c957984ac94580ad7941bf3619407bc9691223d3590412fce8f5b40ab8bf7695e8b2aac9d8a836d5f8a5ce42d839f2b3c81788a917f95d5887f2d989a7d2e058d7cab4ef27c8480f57c02fcc978b3a66d78a547bc776eabe0764585d5736c0bfb7308fdf9712a8d6570300e636f89a1c16f5c38666e312aad6e28a4d16c6f13c16be43cfb6b17bd386add4a646ad94e7569478eab68adf97d63f4caac62c36fa262446dd561b03f6d6061f1ed6011f9b35f9423af5f84236f5e2e0e305c34cd135aa3dacd58ff8fbe58e6f25c58af9784579c512c573d80645606e488556b85ef52b9fb64528799f5
  | 6, 2 => 0xec16e3e1eba23326eb85ca54eb523aece9a3dbc4e67ee6c5e5a139cfe5514195e42ed18de264b1f3e214b9b9e20eb7c4e0ea08dede666465de2a5e55de17f42addad7359dadb07f9d8a342a5d8534a6bd6950074d4affca1d4876499d36f260fd33acc35d21f239cd1cf2b62ce52c4face39eca0cd89c22acd39c9f0cb3a316acaea9644ca3a6bcec9ea7394c5375be9bf55ea1abf431b9abce62531bcd21682bc0693beba91efa4ba33a998b9e3b15eb982c026b7f6a156b799c159b331484eb32f8d75b2b1ba1eb066581eafa8c772af19960bade2fa2faa9dcc29a99b710ca4249164a3a4acb0a2aeaeeca15198b3a0d53b08a09b4a5b9ff48b659f5f5890
  | 6, 3 => 0xffbd0d8efeb6f4a5fe96cb13fe66fc6bfd9f3052fd6bc8b9f9818a2df93d6d4cf8172bd0f65e095df609668af5573c97f4e7e3c8f4586a05f2c3a399f16c2f4cf1063df3ef362d54eef18982eea19148ee9983a6ecfb3426
  | 7, 0 => 0xea902df2e39fa026e269044ad5d7a2ceceef2316c3e14ac6b41bdfa3aacb8ff0a78f08149dcd98c6974979bd92b4184b7f5dffb962f7203659ebe1ec599be9b2569c8b90564c9356258c480e1e29e5df090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00f0ff0000c0ccc0cc0fff0fffffff0000ffccccccf000c000aaaaaaaa
  | 0, 1 => 0xffffcfcccfcc0ff00ff0f0f0f0f0cccccccc00ffff00f000f00000333333
  | 0, 2 => 0xafafafafc3c3c3c3f0f00f0fff0000ffffffccccffcc0000cc33cc33af00af00
  | 0, 3 => 0xf00ff00f00ff00ffffff0f00cccc3333ffff0f0fafaf0000ccccc0c0ffff0c0c
  | 0, 4 => 0x33003300ff0cff0c0f0f0f0f0f000f000f0ff0f0ff00f000afaaafaaffccffcc
  | 0, 5 => 0xccccffff0000ccccf0fff0fff0f0ffff0000f0f0f0c0c0c0ffffff00ff000000
  | 0, 6 => 0xf0f0c0c0ff00fc00ffffc0c0cc00cc00fffff0f0f0f00000f0f0f0c0ff00ffff
  | 0, 7 => 0xf0f0f00033333333f0f0f3f3cccc0000afffafffaaffaaaaaaeeaaeeff00cc00
  | 0, 8 => 0xaaffaafffcfcfcfcf0fff0f0aaaaafafaaaaeeeeababababfcccfcccc0c0c0c0
  | 0, 9 => 0xf000f0f00f0f3f3faaaafafaffff00cc0f0f0c0c00ff33ff33333030ccccccff
  | 0, 10 => 0xcccccc00fff0ff00f0c0f0c0f0fcf0fccccccfcf00ffffff0f3f0f3faaaaffff
  | 0, 11 => 0xf000f00ff00f0aaaaffaafcfcccccffffcc00333333000f0f00000c0c0c0c
  | 0, 12 => 0xccccc00000003333ff00ff33ff0fff0faaaabbbbccffccff00cc00cc00330033
  | 0, 13 => 0xf0faaafaaafa0f0a0f0fffff000aa00ff00ffccff00afafaaaaaeaeaeae
  | 0, 14 => 0xff0000c000c0000f0f0fffaaff0000a0a0f0f0f0c0f0000000ff00f0000000
  | 0, 15 => 0xcfcfcfcffccccccc0f0f0f00fff00000aaaaaaffff00c000afafffffffff00ff
  | 1, 0 => 0xfffcfffcaabbaabb0f0ffffffcfc0000fff0fff0f0f3f0f3ffc0ffc000ff0fff
  | 1, 1 => 0xff00ccf0f0c000030303030f0c0f0cf0f0f0ff00f000f0ff00ff0faafaaafa
  | 1, 2 => 0xfcf0fcf030303030ffffffcc33330000fffffff0000000fffff0f0f0aaffffff
  | 1, 3 => 0xfffffcfcfcfcf0f0fc00fc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18070b17403071600407150b004140c0b004131209004030c1100403090b1040209000f406090b004030e00044030b000d40c0b000a4030900084070605004030200044030201004
  | 4, 0, 1 => 0x70b0023403220b1741d070b214032001004031f0b0040605001e41d070b174070c1c0041b070b1a403090e004030719174030b10044030209004
  | 5, 0, 0 => 0x32034002553322320b0051312070c0050307310b00530090b000f52928090b00529280b00255070c2f002e52d0b001e0f5072c0b002b503072a0b0052902280c005220c0b000f503090b0027503260b00255030b00241e5
  | 5, 0, 1 => 0x30737003e503070c173e503070c0b42503072d003e50307414000503073f003e503073d0b005130c3c001e50307090b3b520090b000f5030c0b3a1e5030c0b391e50338370b00503360c0b0053507320b00503200934005
  | 5, 0, 2 => 0x3090b001e5030c473e1e503070b004b5030c0b004a503070c004950338010b005380c0b000f503070c480050307090b47503070b47255034640001e503020c001e503450b001e503070c0b445070c0b430f5030c05001e5
  | 5, 0, 3 => 0x302072a00503070b1025503070b0024503200940005032d0b471e50322320b005330732003e50307003e0450307090b50503070b502553303070b17503074f0b00503070b004e52d060b001e5070c0b4d0f54c0c0b001e5
  | 5, 0, 4 => 0xc0b471e0f503070957005030757002550356090b0051328090b00529280c003e5030755003e503540b001e507370b000f5070c0b170f50312090b005072d0b000f503070c5300503090b0052503070b00515073f0b000f5
  | 5, 0, 5 => 0x302070c005030c0b005e5070b00040f50307173e2550307450b00503070c0b5d51d070c0b00529283f0b00503075c400055b280c0b00503070c005a51b070b0059503070b4017503070c0b1a503070b1758503070c0b3a5
  | 5, 0, 6 => 0x30709670050709003e0f507003e250f5070c3c0066503022809005072d060b00503650c0b00518070b0025503640b0024503070c0b635030c620061503070c473e503090b006050c0b501e0f503090b005f513032009005
  | 5, 0, 7 => 0x30c0b171e5032d0b001e56c07320b00503220c0b005033f0b001e503070c0b6b50307091900503071900255036a090b00503070c503e5200c34000f503072d0b47503070c0b6951d070b0024503070b6825507550b000f5
  | 5, 0, 8 => 0x300c0b007156c07700b00503220c190050320090b00507320b006f5070c0b470f56c280c0b00503070c0b6e503070c0e0050309003e27503070b3b0450330090b005030c0b6d1e5070b17250f503283f0b00503370b001e5
  | 5, 0, 9 => 0x3380c0b00533320b001e503070e0024503073f57005780c0b00775030b00041e503090b002450307417600503070b1a25503070b00755030c0b741e5032055340051307093c005070c0b730f513073c002550307720b005
  | 5, 0, 10 => 0x70c57000f503550b001e50309003e1e503003e251e5037c090b00503070c0b7b5037a0c0b0050302090b00503070c0b79503070c0b4d503120c3400503280b0004503020709005030207002550309620b0051d070b00255
  | 5, 0, 11 => 0x3220b00255060c0b001e503020c0900503077f005850320380c005032009760050307370b00503072d0b00503077e0c00503070b6925503073f0b00503090b00775032809003e503070b007d503380c3c005032d05001e5
  | 5, 0, 12 => 0x3070c0b74529280c570050307373c0050381090b00503070c0b2150307010b0056c28090b00513380c3c00503070e00255030c3400605030b17251e5000302090040307003e24503070c0b6d5030c0b008050322090b005
  | 5, 0, 13 => 0x70b50250f5070c19000f5074f0b000f533070b008550307844000503830b000450307820b00528090b000f5030c0b501e50302380c00503070c000850320073700503070b00045090b001e0f50b00251e0f503070b17245
  | 5, 0, 14 => 0x30c57001e5038309003e503072d05005330732190050307550b005032d0b008a51307373c00503890c0b00503070b21245030c0b881e5070b00240f50387090b0050338090b00503380b0025507090b500f503070c0b865
  | 5, 0, 15 => 0x70c0b5d0f5030c0b008f503078e0b005032d003e1e503220c003e503200b000450307090b17503077e09005030740008d507060c0b00503280c5700503070b008c5290c0b005251b03070b17503070c0b3b503078b0b005
  | 5, 1, 0 => 0x280c0b0092503073219005032d090b00583090b000f50c003e1e0f50391090b005032009003e503070b2125503070c0b90503020c3400503070c0b735030b000424503090b471e5030b47251e5074640000f502070c000f5
  | 5, 1, 1 => 0x70c0b6b0f503380c003e503070c0b885070c503e0f5030c19001e503070c0b105
  | 6, 0, 0 => 0x3303070c003e6030c0b001e77603070c0b00716070c0b003e0f6036a070c0b006030728090b0060307280b002560307460c003e60307090b001e603070b00251e6030207280c0060003070c570050307840c0b006030c620b001e603070c0b00606070c2f0b000f6
  | 6, 0, 1 => 0x3280c090b0060364070c0b00600070c003e0f59303070c0b0060003090b001e500030b00251e5030c090b001e6030c0b00251e603070c0b008d6130307090b0062903070c003e603070c003e2760330070c0b0061303070b00256030732090b0060307320b00256
  | 6, 0, 2 => 0x3070c0b500f603070c620b0060003070b00245070c0b34000f603070c0b002469503070c0b0060003070c19005030c0b001e0f603070c0b008a6030709700b00603070c0b009462903073f0b00607460c0b000f6000328090b0055b03070c0b00603077f0b00256
  | 6, 0, 3 => 0x302070c0051b03070c0b0060307220c0b0061303380c0b0060307460c40006030c0b003e1e603070c0b007760307280c003e60013070c3c005038307090b0060383070b0025603070c003e1e629070c0b000f6037c070c0b0060302070c0b00633070c0b000f6
  | 6, 0, 4 => 0x32007090b0060320070b002560381070c0b006000383090b00500030c003e1e503830c090b0060307410c0b0060307090b3c006070c0b40000f603070b3c0025603070c0b009661303070c003e603070c32003e66c03070c0b006000307464000503072d0b001e6
  | 6, 0, 5 => 0x3280c0b340060307380c0b0060307090b76006330307320b00600032d0b001e50003220c0b00503070b002524603070c2f0b00607280c0b000f6032d0c0b001e6030c0b34001e6130307370b006070c0b001e0f603460c0b001e60364070b0025603070c0b006f6
  | 6, 0, 6 => 0x70c0b500f5072c0c0b000f60307990c0b006000c0b001e0f50307980c0b0062903280c0b0060383070c003e60307970c0b006000320090b00503200c090b00613070c0b000f6070c320b000f629030c0b001e6070c0b000f2b633030c0b001e60387070c0b006
  | 6, 0, 7 => 0x83070c0b000f60307090b000f603070b00250f603070c3f0b0060391070c0b0060320070c003e6030741090b00603075c0c0b0062903070c5700603070c0b471e60307090b002566c0307090b006030c0b40001e61b03070b002560003380c0b0050307320b40006
  | 6, 0, 8 => 0x70c0b3c000f62907280c0b0069a03070c0b00600030c0b471e513030c0b001e6030c320b001e603070c0b00276070c0b000f716000307370b0050003070c0b1750003072d0b00503280c0b001e603070c370b0060003073f0b00503070c003e94603072d0c0b006
  | 6, 0, 9 => 0x3070c550b00603070c09003e603070c003e25603070c0b00596003307320b00529070c320b00678030c0b001e60003070b0004533070c320b00620070c0b000f60307090b003e603070b003e25603070c0b000463303070c190060320070c3400630070c0b000f6
  | 6, 0, 10 => 0x320070c4000603070c0b172560307090b3400603070b340025603070c003e0f6032007550b00603830c0b001e603070c0b009260003200c34005030746090b0060307460b002560029280c0b005000307550b00500030709003e5000307003e25503070c003e966
  | 6, 0, 11 => 0x356070c0b006070c090b000f61307280c0b006070c0b00250f6030c0b3c001e603070c0b00856290307090b0062903070b002560003070c0b475330307090b0063303070b002560312070c0b00603070c0b0052603070c0b002b60003070b17255030c0b001e616
  | 6, 0, 12 => 0x30c0b001e8a603070b002558613070c320b0063503070c0b0061303070c3c0060003070c0b5053303220c0b0060307090b0004603070c700b0067803070c0b00603200c0b001e603070c7f0b0060007090b000f500070b00250f503072c0c0b006070c0b000f2e6
  | 6, 0, 13 => 0x3070b00255960307090b4000603070c0b005f603070b400025603070c0b00666130320070c006
  | 7, 0, 0 => 0x3070c0b4000600070c0b000f52903070c0b0063303070c0b00603070c0b340060307460c0b0060003070c003e503070c0b003e603070c0b000f6000307090b0050003070b0025503070c090b00603070c0b002560320070c0b00603070c0b3c0060383070c0b006
  | 7, 0, 1 => 0x30c0b001e51303070c0b00603070c320b0060307280c0b00603070c0b001e6
  | 8, 0, 0 => 0x3070c0b005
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
  | 0, 0 => 0xf80ff0fff20fa80df007f00ffff20ff80ff0f80ff006ccaa
  | 0, 1 => 0xdf0a80df007000cff0ffca80df007fdfff80ff007f00f
  | 0, 2 => 0x6fcaba8fdf3ff020cf80200fffffff80200affdff000ca0
  | 0, 3 => 0xf8fff307f00ffff20fa80000fff20f06f00ba80df0fff20f
  | 0, 4 => 0x500200f80ff000f00300000000fdf3f80ff006ccaaf80ff0
  | 0, 5 => 0xa80df0000df0ffffffff0ffc000df0f80ff0fffffff80200
  | 0, 6 => 0xff0ffcf80ff0ffffffa80df0ffffffff020cff0ffcf80ff0
  | 0, 7 => 0xff0ffc57f20fff0ffca8000007fcaf07fcaf06ccaaf80ff0
  | 0, 8 => 0x7fcafff0ffcffffff06ccaa06cdfa06fcabf80ff0a80df0
  | 0, 9 => 0xf80ff000f00306cdfafff20f00f00307f00f57f20fa80df0
  | 0, 10 => 0xa80df0ff0ffcf80ff0ff0ffca80df007fdff07f00f06cdfa
  | 0, 11 => 0xf00307f00f06cdfaff0ffcffffff57f20f00f003000000
  | 0, 12 => 0xa80df0000000f80ff0f8fff306ccaaaffdff00000007f00f
  | 0, 13 => 0x6fcab070cacffffff000df0f80ff006fcab06ccaa
  | 0, 14 => 0x7f00fa80df000f00307f00f060df8f80ff0000df0f80200
  | 0, 15 => 0xa8fdf3f80ff000f003ff020c06ccaaf80ff006fdfbfff20f
  | 1, 0 => 0xff0ffc07fcaf00fdf3ff020cff0ffcfffffff80ff007f00f
  | 1, 1 => 0x7f00fff0ffc00f003000000ff0ffc07000cf80ff007ccae
  | 1, 2 => 0xff0ffc57020cffffff57f20fffffff000000ff0ffc07fdff
  | 1, 3 => 0xffffffff0ffcf80ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4afc0cf58008b58303bf0fffff800fff8f0c40800c6ccaa
  | 0, 1 => 0x7ffbbf8f03ba0fccf0f3cab58f00b57c0c40f0000070f
  | 0, 2 => 0xf6fceb9ba833cf08c3f4a83ffff8f0fff800a008cff4acc0
  | 0, 3 => 0xc45f030b503ffff8c0ab5f0ffff8c3f6f800ab5830fff8c0
  | 0, 4 => 0x54a700f4ffc030f0c330a0c030f73cf4af00f6eceafffff0
  | 0, 5 => 0xab5fff0000f0cf5f3fcf0fff00073ccf0830ffffc0f4a800
  | 0, 6 => 0xcf0830f4afc0fff830a008c0ffff3ccf0800cf0f30f4afff
  | 0, 7 => 0xcf0f0054a70fcf0f3fab5800fffcffcfdcaacfdcbaf4a8c0
  | 0, 8 => 0xcfdcbfef5ffccf5f3cc6ccebc6ccfad6ecabef5ff08b0830
  | 0, 9 => 0xc40f3c30f7cfc6cfbefff83030f0c00b573f54a70cab58ff
  | 0, 10 => 0xab58c0ffafc0cf0f30cf5f3cab58f30b57ff30f0cfc6cfff
  | 0, 11 => 0x50030b503cc6cfeaef58f0fff8c054a70030f0002050c0
  | 0, 12 => 0xab580000070ff4afcff4ffc3c6cfafab58ff0b503000000f
  | 0, 13 => 0xc3c6dcabcf0c3cffff00c48fc0ffffc0f6fcaae6dcea
  | 0, 14 => 0xb500080080030f0ffcfd800c60f3ccf0f000007c0c40800
  | 0, 15 => 0xbbf8f3ef58f030f0c0ffa800c6ccbff4a800f6fffffff83f
  | 1, 0 => 0xfffffcc6ccaf30f7ffef5800ffaffccf0f3fffaff00b50ff
  | 1, 1 => 0xb5030cf080010a00330f0c0cf0f3f0b003cf4afc3cfccbe
  | 1, 2 => 0xef0ffc44070cfffff054a000fffffc00003fffaf3ccfdfff
  | 1, 3 => 0xfffffcef5f3ce40fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 155 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 155 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 155 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 155 then wireAt i else 0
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
  | 4 => 9
  | 5 => 298
  | 6 => 225
  | 7 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdc3de42b9eb03b8680781f387722955e7344de17661851ea47772bc11bfe166608f5ace2
  | 5, 0 => 0x3aacb4f7395667f337174e7f36872eec33f0837b334b84ef32fc6756326f0c5831464fe4312f14c22feb38c02f7dd14f2e637db42e4aa55a2dc1c4a52da1dd652d9a7ae42d4a82aa2c6baf662a7929102a75842029ed984f2856841225c4897d25500662254918ad2267d2ee22199ee720f79c9a20abe0a31f66a2d41f2e8eac1f16380d1d85073f1d0d7b201d0190f51ce2cf3c1cce295c1b311f2f1ae126f5176a667a173db3a2171a6e4015c7d12a15c06a0015af4bc5156bc72d156a6feb13b46c990fa19d2f0eb8ff550bdfbb5a094e604a08669b7e0660b5d705b8196304354a1e03e1829902eb82e802bf67a6027c6fe101000b9600b739ce00ac0315
  | 5, 1 => 0x75611ce673eaa062731d65317262329a7225db9b71ce4427719a643170ec50226f1675596ed8eb916ce4fc936a47435b69f3c1f66877543868753722654b2dff63f3ec2f623a5b1f620aabc061bab3865da972625da950305d90cacb5c85c7915a04388b59ec8f2e59ebe1ec599be9b259684dd358dc213d57eef6445600524a554f6acd53f9558e539627d952ae173c50329cd94fa04bcb4f8e5b594f02423c4eb24a024e613b164dd376be4bb90bca4a409dff4937dba8488542c2483986cb476d8a024653ee73446e60fc416be73841530ede40af1fc640a2e4684052ec2e3fec512f3dd7aaa83d87b26e3cf96d553ce90c383c6646073b226a033ad271c9
  | 5, 2 => 0xa51ced3aa3a4acb0a31052dea296f38da2581b50a2082316a1786d6b9f6779c79c9066309c778dd69bc763609b776b269ad2e21f99efd8c298acc690987efa0f9879f64a982f01d597b8fe7d97821777966691b99637d9f6955267ba94be9a6c9465419292b4184b922f5a4b922dcfdc9216d4e68f9a5f5b8f8e8a098e6344938d938b508d6400d68c692f1a8c5f10438c1936e08baf0ab38b0fb7b88afe87528a7a1ddb8a5ce42d8922658b88105a2087ca789b8576908b8526985183acf4d28351889082edf79c825980d980f5f3fb7f26f0c77e14b34f7ddddbc87dc4bb157d11fdda7cdd93a17cd46ea87b7fbdbc7a9031ff769fe107762d858e7562d4da
  | 5, 3 => 0xd6ba86dbd6a43cb4d4268c8ad396e601d356972cd2abdf32d29d45add147306ece7bf6aece395d8bcc7fcc7bcc3f0898cbc6b609caef5cd6cae08f22cabde411c9061393c837d537c7e7dcfdc684b492c5d31da2c58761abc5316579c455e448c41e0c58c40533fec3550988c305114ec2235902c1e36d3bc0377251bf94dc29bf56ec08be3ec6eabe27326fbe191f31bd2f2ab8bcdf327eba474835b9aca26cb8638d6db7d155a5b73b0e7eb6dce9aeb532f956b5213178b515e3a4b41bdfa3b2cab41eb29d5de0b27ef827b0b33733b00ac050afa8c772ae8049f7ad6212feac39b21fa9862d0aa912afb1a86e819ea80eb280a7c703f0a73edeb1a63a8704
  | 5, 4 => 0xfe43cedbfe31e2dcfdbef88dfdbb7285fd6f0053fcf902e1fc881907fa8bf8bff87e1985f82e214bf5f8dfbcf5f76117f5573c97f3a37907f35380cdf2aef7c6f1007706ef1c1f07ede85006ed53d943ecfc55ddecfa33e6ec90cac8eb3b6557ea902df2e6a33072e6992cd1e4bcd0e0e46cd8a6e42ed18de141c70fe12941aadfa68e42df8835ffdf467daedf0647dfde2a5e55dc4995cfdc13b583db2051afdb0eaba1d844b106
  | 6, 0 => 0x4bb75dea4aa0e6ac48f0c50c482fa5e947e1d63d47dfadaf47bdfd5c46261df444b8659c44686d6243b058e0433f09704279bd04420845544188c1e53f63e2d23e4f7537377f2b0436fa6d0435e85b8834868e8733d80d65317f0cfc3134c16c2fe39c9c2effdbd02eb518e42e2fb6a02d3640172d2c60c42cde55712c0bd98a2b00d0ed2829832227d98ae8273501e124daf21d24da2cc6248a348c23f203801f16380d1e50a10f1de4b22e1c27b8bd1b578f6c1aa82a521949af15142c985d13f52d3d129dfe45117fcf9b116b790410e6bb041070a54c0adc48aa0a629bfb0a03e2b5079fc0ce05cd3a89042f0bce03732ac5030200c9004cc024002ac174
  | 6, 1 => 0x887f5fa986b042d1859d00c88508766b840e858a82dce694825980d980f7dc4880abcf997f5dffb97f162ddf7e3a9e997d809bfb7c2690f279093126788001d4770f4e3f75cca94a752947177469da676f92c96d6f86756e6f367d346c0b39fc691e276e67827171670b0b7066bb133665d9036665871af3656abff2650d8ca26432baff62f7203660f1b9816029e0ea5da950305cc09c6d5c7e0bea5c56672d5c2e13b05b4f406c5b0569355ab570fb58c267945809953c57f58c9057647bd956b8c264564c935655e50f085582268853b9c923522a38b65193853b50b4f7954fb7294a4f6731104e9ea6914e94281c4d9ba0ef4c6898454c67d2ee4c17dab4
  | 6, 2 => 0xd4201d1ed4007e40ceef2316cd05042accb50bf0cba2ea2ccaaaf466ca5afc2cc9b67325c9b5adcec965b594c4ba6a74c459b9f3c307d8f0c2e94eaec13b0927bfe4b3a3beb7bba7bda86fa6baa62ab4b9fc9aa6b9aca26cb9ac9224b8cdcf28b7fd87f4b6ae09a1b6ad444ab65d4c10b58372c9b53566ecb1ed5575b1dd415cb0a6a580b0375f2aac6dc52bab95585aa9e72701a84eabcda583720da4154404a2ce3168a25fa3a0a252f922a096d74e9fd341cf9f9ebb499ee863539eb86ca49d5a4f729d2cc44c992ad46198a56a4c97d8addb9546424993cd9f949398e024921eebfc91c7c61d9143081d90b3b74b8d622b588d14c11b8ce78f53894af979
  | 6, 3 => 0xfed8b612fdde5180fc4bc64afb6ff64ff7af5776f75a3277f6a9631df51082ecf4642a65f414f67ff414322bf3c9e944f2c4d105f27721f7f2389a8ef1e8a254ed2257f0ec678715eba9b53be7436f0ae73aa1c6e5c07ab4e05b7550df6eb873dc94bc9bd96ae784d8d3f1efd8344ba8d74b0fead64b112ad6104274d55cb1a2d44fcaa6
  | 7, 0 => 0xed53d943b98e8086b762f0af922f5a4b8fd54a877f26f0c734b0cb8f2c35619121a8620b202fbf561f16380d14e17f6b0d59fc0a09e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2106290000100314800006201c40000104402000018a6210000002038800004081440000048c12000002442100000c12048000042014400000180a2000018a42100000c5018800006888040000304c02000000005080001013208000042814400000000000100102401000010430480000641084000024006200000a20510000000000000006200440000410812000020864900000d001880102609086014132084300
  | 1 => 0x708000085018800006080440000104022000018a0710000100324800008090840000344842000021060900000c4028800006481c400003200e2000018a0110000084038800000301c400000280e200001a0011000008121080000689004000030484200001820310000041210800002080c40000324022000018205100000c8008800004200c40000324c82000010a4210000084008800000100c400000080a200
  | 2 => 0x4008000000104400000018a20000000c9100000000108000000304400006490840000324062000018207100000c8018800004081c400002140e200001826410000041028800006210840000310062000010201100000d0210800004280440000344062000012203100000c5028800000000c20000304c4200000a207100000d1028800002081c400003240a200001020310000091038800000881c400003200a200
  | 3 => 0x3104000000190200000008510000000420800000020440000001802000000040100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x200000010000000
  | 5, 0 => 0xc68c982e58a942628907221c80f063868c0c3030b14244070c14203
  | 5, 1 => 0x3e0d1a8382d39b4c94b8c481119b44850080c7c6061878e893838d86
  | 5, 2 => 0x46817346618332623182f5cb4e0e0c2c1a408311213cb1590181d529
  | 5, 3 => 0x60f0f8a48b9d876e0d22218e86390e7d9310c3c38470319316ed9a86
  | 5, 4 => 0x363170986c8bc282fe00a3454a230cfdfb70c8c33e187cdba0cf4337
  | 5, 5 => 0x452641e58ac589481112134283150e507c7071a2882e6830c0c40f44
  | 5, 6 => 0x5e8270664c48499219fcd0c6e630385c74b183d7067524306942080c
  | 5, 7 => 0x18e8337a6311a04e1cf86a4304861746832383a78648111212a18623
  | 5, 8 => 0xc69f9528c072e0c18f0614dd806aac988f0e1d81f0c1a4865cf4554
  | 5, 9 => 0x1bbab27ac15ae244d6
  | 6, 0 => 0xb78e4bf7f8e4e00cfee0cc57463fc23300cbe32e5e0d76ddcb76830f
  | 6, 1 => 0xc3f2e31926dc9c726d06cc3f20c183306518331bf0c3ede3c96dfda
  | 6, 2 => 0xcfed861e331df923f1c97f8860cb527166b43c366c726e3fb6ff1c9
  | 6, 3 => 0xb63f10f183dfdb936c361b792e5e1f76de5bd8e4dfc81b1c9197835d
  | 6, 4 => 0xcc331867f6ed650cfeddcb631fc9ba3c3627f6eddfc0330860d78606
  | 6, 5 => 0xd8c7e393971c97f8e48f0cfc33f183035dc72700fbaff1c9cafc65a
  | 6, 6 => 0xbe3330fbc186630d2715bb78e48fc23f1e10c3ed86b43f36418fc7e0
  | 6, 7 => 0x64
  | 7, 0 => 0x3060c183060c183060c18306
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_272 : ∀ i, 272 ≤ i → i < 278 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 272 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 278 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128)))) (range_split (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)) (range_split (range_split z5_208 z5_224) (range_split z5_240 (range_split z5_256 z5_272)))))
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 214 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 214 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
def pairsG : List (Nat × Nat) := [(33, 1), (37, 5), (14, 6), (15, 7), (14, 10), (15, 11), (14, 12), (15, 13), (45, 13), (33, 32), (33, 35), (33, 41), (37, 36), (37, 39), (46, 38), (47, 39), (45, 41), (46, 42), (47, 43), (45, 44), (46, 44)]
def r1sG : List Nat := [33, 37, 14, 15, 14, 15, 14, 15, 45, 33, 33, 33, 37, 37, 46, 47, 45, 46, 47, 45, 46]
def r2sG : List Nat := [1, 5, 6, 7, 10, 11, 12, 13, 13, 32, 35, 41, 36, 39, 38, 39, 41, 42, 43, 44, 44]
def mpG : Nat := 0x1fffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 2
  | 4 => 52
  | 5 => 78
  | 6 => 23
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x12cffe8c04b56771
  | 4, 0 => 0xf8b014dfec881e58ec03cbcde97493d5e88a2fabe30ca233da05e56fd5c5497cd39df3cdb9fab453b5982a66b2f4a29aaab1dd49a6cc72e4a3f57dad9ce772a49a63f7fc9790f1da96914fb2912900388722a14c848665347f52d76e77e72042759448ab717f2ea06dd0197f67e8757a62a931e95b1d0b77588373f0560a207954c78bff4f8e68694cb91f294c9e58834947f2e6469b721342e001444173d14e38856f8b375ff10930f7ff672d8dbc432538bdd9243a010812f2360011cf01970eb60c690e14f06803bd18b202e019ab
  | 5, 0 => 0xa9e9279ca50bafd7a4a6df57a3f57dada3ae237097db75548a3f560485ab018f811ef2db7fec20777c1ba1ea78fd1a20748e48a2741dbda07167d63b6e2657006ce020e06affe49966782f3e661ccbc761dc2d5357be753e560a2079555eabc1542ec07851e56d81515ca51f506e7f2e4cfa1b324cf6d8ee49b826cb469b721343ce4bd33fb07b4a3fa8c003396f66ea3950ebeb375ff10933f5043a30f7ff672fac4c1c2deb890a2a156ae12548998823ad793f22c25e2822616193214b93ca1e8492181be8560019fcdcbd16b4c83a137fdc2e11dce564105c5daa0fa8ef620f49110e0b7944d80af1ee9b08e11f6c058fe46504267e7e02a1645a00d48175
  | 5, 1 => 0xff4a6646f34dcb92e47cace6ddfd62dfddc8aa21d9e1654ed6baa885d4683e24cec1e1d5cb6b1e10c859f033bb9bf1d4b33a3845aa5426cc
  | 6, 0 => 0xddfd62dfcec1e1d5cb56f506c859f033bcaa8a54a7be4e76a3f57dada2db35a496aaf7857f3856a27bde9db26bca2ef067219c7049b826cb3c6da0a33c08d0233b576e792c66de4114f99a1c0bf0396e058fe465058847cc05616d1d
  | 7, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00f0a00000f000cccc0000cccceecc0000ccccaaaa00000000ffcc0000ffccf0000000f000eeee0000cccc
  | 0, 1 => 0xff000000f000f0ff0000f0fffa000000f000f0a00000f0a0aa000000aa00ffaa0000ff00f0f00000f0f0aa0000000000
  | 0, 2 => 0xee000000cc00dddd0000ffff00ff000000ffaaaa00008888cccc0000cc000f0f00000f0fee000000ee00cccc0000c0c0
  | 0, 3 => 0xf0c00000f0c0e0e00000c0c0333300003333111100003333f0f00000c0c055550000ffffeeee00000000e0e00000e0e0
  | 0, 4 => 0xfff00000fff00fff00000fffc8c80000c0c0cc880000cc00ff000000cc00fafa0000f0f0a0a0000000000f0000000f00
  | 0, 5 => 0xf0f000000000ffff00005555ff0000000000ffff00000000555500005555aaaa0000aaaafafa0000fafa11110000ffff
  | 0, 6 => 0xa0a00000a0a0eeee0000eeeefcfc0000fcfcffaa00000000ffff0000ccccdddd0000dddd00000000ffffffff0000f0f0
  | 0, 7 => 0xffff0000aaaa555500000000ffaa0000ffaa000000003333fafa00000000ffff0000ff00f0f00000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x440cc20403
  | 4, 0, 0 => 0x1c551242450d541c1154408724041c94c341c50d241c1143425114341c940343c914341ce143434914341cc14340450cb428914841c61434
  | 4, 0, 1 => 0x24375541c50e041df14341c375241de14341c10dd41c915c408114341db14340450c8424551541c915a41d960541c910342405c541c95854
  | 4, 0, 2 => 0x9c114341c115a414349541c078540450d541c50e643850d541c994341c9903424015541c914348c915441e216141c015241c969d41c10054
  | 4, 0, 3 => 0x245695425714341c916841c56924
  | 5, 0, 0 => 0xb09a9d556c1c5aa051c9a9dc56c1df16a5c07bc5a94916a0d551c9143556e1c916a5b07a9d4947b4914351c9645a96c1c1a9d5b07245ad401c900541c5a834947a491435
  | 5, 0, 1 => 0x1c9143dd401c96454b09d9115472450eb5cc916a55401c50d241f52450d401c114341c914369741c916a5cc716a49671c91435cc7045a96c1c9c855b23245a947245a9a5
  | 5, 0, 2 => 0x1c5a92c56c045a9551c116ac56cb4116a51e22450d47e8916a500724569331db16a51c9d85c5791c91435b0716a996c1d816a5b0e16a556c1f816a5b072450d402450d54
  | 5, 0, 3 => 0xb0724015731c914350872450d401c914341c916bc5472450c85b07243754727664551c916a516c9c116a5245a95c56cf0914b51c91434947245abb5b05a9255472411435
  | 5, 0, 4 => 0xb02045a9472450e15007243752c245a9551c90050d6e1c916b5b070450d7e1c91435b0716a496c1c917d5b07045a96c3c916a52872450d6c1ce16a5
  | 6, 0, 0 => 0xb07b4916a60331c916a5b07245ab1602c1c9a9d5fac1c916a6b3c1c916a602c1c91435cec1c916a6b021c916a602c1c916a5b0726f16a6b07245a836b07245a92602c1c916b5b0724116a6c2c1c916a6
  | 6, 0, 1 => 0x2c245a95502c1c5a925b07d4916a602c1c116a5b271c916a6b07245a9560001c91434
  | 7, 0, 0 => 0x2c1c916a5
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
  | 0, 0 => 0xfe0fe7fc7fad81f9fc1fc6df81ff07f3f83f9fffff
  | 0, 1 => 0xfe0fe7ffffff83f9ff1fe6c0d47ffffffe3fcd8100
  | 0, 2 => 0xfe0fe5b03f007c06dbfabb607e003807f83f96c0fc
  | 0, 3 => 0xfe0fe7fc7f927e0600000ff8ff4903f3ffe07ff1fe
  | 0, 4 => 0xff8ff00f80ed81f96c0fcfe0fe7ffffdb620400000
  | 0, 5 => 0xff8817ffd5ff8201fff039202a36feafffffe000fc
  | 0, 6 => 0x6d8d57ffffffe3fdfff03fffffdb03f0001f9fffff
  | 0, 7 => 0x7ffeae48001fffff000007ffc0ffffffff1fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf84f8628700dc8787ec3c2d6007fb7f3003807ec3c
  | 0, 1 => 0xf84e063df3fa13818a1ca284d07eb7c31e39c50800
  | 0, 2 => 0x384187bdffc1ec1e5ac28372181c38c4e13606e40c
  | 0, 3 => 0xc70e603803323787813c3c7806694ffcfd8000e18e
  | 0, 4 => 0xffcff1ff8fc9c8186a430f841877f7381400070830
  | 0, 5 => 0xc78007ff953e1001ffe00d292a16b6afbfbdf813ff
  | 0, 6 => 0x50c51fb6ffdebfdfac00fff1e7bd9f0003fffffce
  | 0, 7 => 0x7ffeaf4a401fadfb000e1f7f003fffe18f1c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 21 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 21 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 63 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 63 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 63 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 63 then wireAt i else 0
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
  | 4 => 10
  | 5 => 16
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe47cace6e424dbeac14ce9e68037aa835e94e5f544adadb73fb07b4a33b560921a496e2f04267e7e
  | 5, 0 => 0xd73226becfe76057cb17515ec1c7f3fec028f959b2b3e83fa7e0bbc096aaf7857bde9db27b86ccb66b6a5fa754b7bbd03c18f4a93b576e792feb7fd111640a79
  | 6, 0 => 0xec19ac9c578aea253f42ac8c14de6d04
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc100c0100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1040
  | 5, 0 => 0xa822a86a
  | 6, 0 => 0xaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 52 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 52 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 78 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 78 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 23 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 23 → Z 6 i = true := (range_split z6_0 z6_16)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (33, 1), (20, 4), (21, 5), (37, 5), (28, 12), (45, 13), (16, 24), (17, 25), (21, 29), (28, 24), (28, 29), (33, 32), (48, 32), (33, 41), (37, 36), (52, 36), (45, 41), (45, 44), (60, 44), (45, 61), (48, 56), (49, 57), (53, 61), (60, 56), (60, 61)]
def r1sG : List Nat := [16, 17, 33, 20, 21, 37, 28, 45, 16, 17, 21, 28, 28, 33, 48, 33, 37, 52, 45, 45, 60, 45, 48, 49, 53, 60, 60]
def r2sG : List Nat := [0, 1, 1, 4, 5, 5, 12, 13, 24, 25, 29, 24, 29, 32, 32, 41, 36, 36, 41, 44, 44, 61, 56, 57, 61, 56, 61]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 5
  | 5 => 42
  | 6 => 21
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf14df0afac472406923547c05e920e720c8c4fdf
  | 5, 0 => 0xfed5ddd5faa50d48f71871dff68c5e80f66f8266f62dadc8f47d156af353d5cff2f4b397f0ba9832eaf833c0ea6c2061e335c3d3e092b277c6597ed7be12207eaf7648c1aeea3562986661ce913005408b84ec7a894840bd88e9900588ab1481860fb80c8538e25f7d28029e75f1a61061c1332d4441741443e2c35c41fba8d241a6179f4108eb63382135f53518ecbc30ead967285a20861e0f59af1bde044016d8fd21086a0b4b
  | 6, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2cc9e836fc7ac3e4dc50133acc2be4c71b9bca21d938a2981788d0285782e51cd75f1a610755479d46c6cc4666888f6dc653667d8390efd9130ead9672f8f293226460bbe
  | 7, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cf030303030300000cc00cc00cc00cc00303030303030303cccc0000cccc0003300330033000000c0c0c0c0c0c0c0c2222222222220000
  | 0, 1 => 0x8888888800000003300220033002200cccccccccccc0003330333033303330cccccccc000000022222222222222220ccc0ccc0ccc0ccf000300030003000
  | 0, 2 => 0xcccc8888cccc0003033303330333033c0c0c000c0c0c003030303030003000444444444444444400033330000333300000000cccccccf030202030302020
  | 0, 3 => 0xcccccccccc00cc03333303033333030cccccc00cccccc03333222233332222cc88cc88cc88cc88300030003000300000000000000cccf020302030203020
  | 0, 4 => 0xc8c8c8c8c8c8c8cb333333330303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc520040c100740c518040c500440c20404
  | 5, 0, 0 => 0x343148294b0c520a52c3153114b04a1d250c1287454b0c540a52c320a1d4304a3c7534304a1d4d0c504052c304a1d4b0ce04a5343146294b0cc20a52c3146294b0c52895
  | 5, 0, 1 => 0x3431414d4d0c528452c314a11400c504042c358a1d4b0c554a52c30531d4b0ca1075343081294b0c204a5141292454b14829250c520a454504a3d250c520a3d4b0c550a5
  | 5, 0, 2 => 0x2c314a694b0c558a52c5053494b14a11250c504a654314a11152c31484d4314a3c452c315829570c504a5
  | 6, 0, 0 => 0x7cb0c504a62de0c504a62c330504a634b0c504a62c3141284600b1412925003141291500b0c520a500314128f500d0c504a52dd0c504a600b0c504a52dc0c504a600b0c128752c36c504a62c314120a6
  | 6, 0, 1 => 0x2c3141287600b0c5053500b0c528452c316104a680b0c504a6
  | 7, 0, 0 => 0xb0c504a5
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
  | 0, 0 => 0x387ce7fcfc73e31e0c600c0e307fa4beb78f063039f8e7c1ada6b6
  | 0, 1 => 0x35b41498f06303fffffff3f1cf8fffc1486b69ad8e1f39fe3c18c0
  | 0, 2 => 0xffffffffffffff9f0e6c73f18e0ca4b2920b68290000fadf3f1cf8
  | 0, 3 => 0xffff1c9ffd7fefff2fedffffffff7b7dec000000000000073d1cf0
  | 0, 4 => 0x3dfdf7f7fffcfc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c07f4ec5003fe4fe02c4eb07fc03e01ff27c029d8a7c5a49600
  | 0, 1 => 0xb490001f927e03ffff807ff9ff8fffc0016925ad963f59fd3814c0
  | 0, 2 => 0xfc93e014edd3fe9c0a6053b14c04b6d29207f83fc000fffd2014b0
  | 0, 3 => 0xfffff81fec7fe3fe4fe07e49fb6ff93fecb122c0000007fd3814f0
  | 0, 4 => 0x2dfcb7f7fff4f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 34 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 34 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 34 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 34 then wireAt i else 0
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
  | 4 => 4
  | 5 => 32
  | 6 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3e94d24e092b277b92e2d2c052549c9
  | 5, 0 => 0xf6d67d42f6b9c127f3dfe92eee30414ee822043fe3c1d732ccf06f329ff4ad1b9fb4e36c87049659848fb5f97fc35f13788d0285782e51cd755479d46c6cc466653667d86455fb3359e07bb9456c2c50449fb97141b065993159427d2e5cb2342de2902e270d52a325a9ce35246e29ae1be960571aa932a1120450360182928b
  | 6, 0 => 0xdda09adcd3b21256c57e2f84c2a4578bb479dde1a323d1d68cff9f0a6921a5eb66c80b75433ec29136487f011acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200001c010100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x54
  | 5, 0 => 0xc380cebe8bc1082e
  | 6, 0 => 0x23f2a8c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 42 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 42 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
def pairsG : List (Nat × Nat) := [(16, 0), (17, 1), (33, 1), (20, 4), (21, 5), (37, 5), (14, 6), (15, 7), (14, 10), (15, 11), (14, 12), (28, 12), (15, 13), (45, 13), (15, 31), (16, 18), (16, 24), (17, 19), (17, 25), (20, 22), (21, 23), (21, 29), (30, 22), (28, 24), (30, 26), (28, 29), (30, 31), (33, 32), (48, 32), (33, 35), (33, 41), (37, 36), (52, 36), (37, 39), (46, 38), (47, 39), (45, 41), (46, 42), (47, 43), (45, 44), (46, 44), (60, 44), (45, 61), (47, 63), (48, 50), (48, 56), (49, 51), (49, 57), (52, 54), (53, 55), (53, 61), (62, 54), (60, 56), (62, 58), (60, 61), (62, 63)]
def r1sG : List Nat := [16, 17, 33, 20, 21, 37, 14, 15, 14, 15, 14, 28, 15, 45, 15, 16, 16, 17, 17, 20, 21, 21, 30, 28, 30, 28, 30, 33, 48, 33, 33, 37, 52, 37, 46, 47, 45, 46, 47, 45, 46, 60, 45, 47, 48, 48, 49, 49, 52, 53, 53, 62, 60, 62, 60, 62]
def r2sG : List Nat := [0, 1, 1, 4, 5, 5, 6, 7, 10, 11, 12, 12, 13, 13, 31, 18, 24, 19, 25, 22, 23, 29, 22, 24, 26, 29, 31, 32, 32, 35, 41, 36, 36, 39, 38, 39, 41, 42, 43, 44, 44, 44, 61, 63, 50, 56, 51, 57, 54, 55, 61, 54, 56, 58, 61, 63]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [51879698497536]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 230
  | 6 => 1321
  | 7 => 1499
  | 8 => 321
  | 9 => 21
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd49abaee9aa4de6c98110a8bb680e9d177e104b138db6c7
  | 5, 0 => 0x4a2bad5b491dae78479f00b045cde591437df16142cb534541dd8c0d412c52d740a3a0fc408e1df93fb801f13faa938d3e4ae2123cdee68b3c3c6bef3bf0399b3ae82e15393c3f5c38111555376d7562363944a6337f1c59335ec16e3354fd4a2f864b302f747ac52f098bf32e1564002cbf1e482c7663922b9980f4299824bb29445b3f29294cec28ccbd202866998b27a55ad126c4738a24f8065923b046db226ef273214d334120d27cd71f3151321ee9707a1e1362c81b2468e41ad4d1161935d0a817fa232c177871fc16132bc314742b55140baf471080193c0b75556a07f150c507321c3706179630050142e004e8fcb6040363b600932f310000b02f
  | 5, 1 => 0x8c0468538bc73e348ab515d38a8dd20c8a89ad808a15b21a89ba886e896c800287ead12d87bc6dd3878dbe4485cf5d4d80f1298580cbbd12800c05ac8009b0e47fe4f69f7f74e2f57d8216417d68f16b7d4f84c87d42f2d77bf49d1b7a8e90d77a3692737715b80b744868c973767d5572d9c83b7261e39f71a6c6146e7551d56d14bd266ce1d8d76c7f21b86c6d21e46aca78726a63c0c46a11c35b692b78046810d01666df64a165b0920261fb7f5c60a487ae5fbc04da5a60c52b5a29c18d596dbdc7588e01bc58773ecb5736b08356e5ae76569dcdbe56724bdf54dfa09a5322f1a45211343a5196f36c51688fab51620e7251276ace50a7ba034dcdb2da
  | 5, 2 => 0xcad0dd2aca7d4c95ca419fa7c9ff1134c99c9c14c859a582c6e08f72c6a916aac4706badc45f541dc3fa525ec340ba69c2cfecc0bef44e0ebe5e989cbc42b882bc412b42ba8fd7a8b908ce19b8ce76e3b8789675b6a2fb6bb69197edb6357f08b5af4804b439417cb3e62a5cb13483f9af49968bae2ce229ae282937ae16052fabfaeae3ab23472da9b3498ea7d5464ba732eda9a63d6bfca4e97a70a45753ffa37a6ebca3540f4ba33ad19ba2b85391a29926dba0fa266da0f920ec9f1e70b19e0078ec9d41f0a19d0614549badf7ca98720b41983a75f595c25f4f9547620d9386fdf092637562922567709168789490eee29090e338ef902b9c0f8f443881
  | 5, 3 => 0xff547760fb07c32cfa775951f9626b11f8dccd6ef58c910bf511cd04f4cfa0f3f1ce14c3f0d1b8f3ef6e951eef55576eef3eeecfeecda842edddbb3fedbf589deb52ef8fe93e87c3e8204c45e402c877e0ac39e1e05bddbfe01cfba3de7dfb35ddddc5acdbcad3bfdb8ad4fedaa9edb7d8f58076d811424ad799b026d58705d5d23cc611d1899c77d0f160cbd0c3574fcd632b8dcb090b09
  | 6, 0 => 0xa94c3f10a8dc9a90a59cd510a532bb409daaa4409b3cf9709ac229809a7e2cd09a38901099f26a009944c110959906b093d517a08f9c2fd086568780851456c084b7e3f081dc834080ef52b07fa333207f9fafc07e4185607a1fc98077582ea06eec6d506c6f82206914bcb065dc8a2062fbf1d05b45f7305af81a805ac776a05a06383047ba7a5043ed990042d6eb00417986603fcdf5e03f48efa03f15484039eafea03945fb703795164035acc7f0352145e0305e20a02b75ea702abf0640247a27f02285dab01ffc1c701ebc7fc01461493013248aa01185e3901137e9600eef864008e95ff00870fb90079c6ed0072904500453260001b1c2300095ea8
  | 6, 1 => 0x15273aff14e35b4914b3ba6d1466dce61461d137141a4b17140ebfef13fb055613f10d7513deb51913d424f413c9a47113b5db3613b13c8e1392977112ab4f8312a88b721257b2d711e030ec11dbd35711d53a7e11c2e03011a90acb11a20b2611a1de0e1161e45f114cf65e1123024910d37d6210b3f54b103c2c9f10392fcd102203c8101b84cc1000b3f10fb1791d0f96ac220f39231c0efe139c0eb8edca0eabb3050ea452500df8bacf0da501c20d776fd10d3508a90d0e62e50d0b926c0d052f780cf0b81f0ce04d1a0cd980e30cbe3a530c75d9fd0c69e7600c5ced720bc35d6b0b56d01f0b1308590b000d2f0aed80660aecc5b50aae5cfc0a9a5220
  | 6, 2 => 0x20f2681520d9990020ce14a5208f617f20580549202276e9200986401fef61f01fe205301fcedf871fc025101fa8103c1f90d1951f7f38e21f66ace31f575c471f09e1bf1ee197e31ede02431e5704281e4ea3141e3b42e71e162e581df8f2ca1d9d34d01d990eff1d1d7d881d10f2311d0f87361cf003bc1cc88cf01bf38ba11b4f4b331b42ab351b1d981c1aec24d01ae66ae91a61ee851a308ef31a2b6ce41a2967721a21f6cd1a1ff29019ba082e19a2c4d5199aba8f19978a7b19620a9618e378db18bb7f3d18851f47187e381a1879a81317f93c3117d158e71768d8c11760887917530c65172ff945172db98f16d7ea271632587915a071081557882a
  | 6, 3 => 0x2e99bc602e6c47aa2e179a652e145dfb2e1260c62da44ca62d51220c2d1a00c92ccfcd122cc63a712c703ac52c6ef2492bc2a7312bb203dc2ba7a0bd2b9644312b83a60f2b7ee9e12b533c942b183a8e2ad12fef2aa6546e2a86bf192a692d8e2a63ada1299b2d262988b53628e001202874a0e4281db75227ba301d277833d0272c34d227092cf126e26c0a26b7ac38267956172609d3f12608e95325fc571825f6535f25d9baee25d8a2a025a5e01a256bbc5c25619d81254f633224e47eca24bf2bf424a99ed624692913245efad6244ced54239e4a50239c90f922729202226689bd2263f6b12261b8742239213a2227bc8a219965b8216e254620f2be1c
  | 6, 4 => 0x38bc6e833891e7f6386d8a74384b253b383ef5c93826f62737fc8ae137fa9ff337cb6b65379a2436377ee7c73742a57f373c0349371eb3b337096c3c363e5dbd3631f54135e9111d35525527354bb6223540b070350a2e0934dd65af34b45c0f34b0c9a33463882a3436e141342a659533c5820833a8d621337da15033671c96334e389333340ed532e8a3263297b8cb326f8a293265f78832222acd320cd2ec31f2242a31e020e131c2be24318b374b31276bca310afcac30edd23630c08bd630bf797030a63bc0304542f630412073302d4a9e3022d3f2300491002fa9da702f670b4b2f5fb9a12f4bd8a02f48646c2f2fa5122eea26272ea683b32ea3fde8
  | 6, 5 => 0x43481c7c4329b2ae431ab22942e842e44288f756426b24c14260d48e4215edb142053a8241da758341d5305f4178653b41519481414c3ae2413ecd4440bdac2d4093f550407d7b214044a44d402be2db4018d31e3fa0df2a3fa021c53f0b14cd3ed1b8303ec3aea63ea450323e8da0723e8677293e74ed0c3e74c7453e5c2b9a3e51edea3e4ae2123e348aaf3db7ee953d6089e83d565ec63d54485e3d193c9d3d0946893cb6bfe83c4dad7d3c0ea96b3bfdba0f3bbf97063bace65f3b984c4e3b6c5d693b3b70523b2e3aba3af48c263a8c25c43a89a15339ffee8239f2383f39e2a2de39d4a99839aef3823966550839516156392782db3909f85f38dd624f
  | 6, 6 => 0x4ecd1a174e7dedf44e5f6a364e4095fa4e15942f4da4903e4cf098784cad02654c3145be4bdad7bc4bca02c14bc563774b70807e4b3bc4114b12ac0a4a73189a4a48324d4a17402549ae22a7497f611b49765e3e496f8d39496904024931c4c84929a40748eccb7a48ea767248dfdb3f48c2c41348aa4c8f48934d5a4816d7f5479e926b479889704731dd4f4719326946e2f9af46d81a12468a8b644689a42b4682d07e467fd565467bd93e4674383e467335a84639e10845b67c894562475545554d894545b65f451a7cea44bd3ff644b2fa0c44aedc3144a9f3f0447b8eea446df8244461c7d344589b4644424cff443410e3440e659043f1bb52439ba041
  | 6, 7 => 0x59b5557659af527659a433d9593b0fdf58c9505258867d05581e652958056ae758048aff57f8e15e57f1255257ad09cc579653b05792f74f577cf80d576a7b595741447e573ee69b56e5f14b569dcdbe56929d3a5688af665659e0f0560c460455c50fa755c1a08755a36fe55556809b5529fbd554dfa09a54b8f8255491bf2554761e8b5471d359544bf99753b0eacf52e6bfee52c745cc5291b896523b665551dbd5d251cabe4251c3593451b7a6a551ae4af45108b0895103ce4f50fb656750ac248e50873299508577da5076abf95044ba88502e59364fe7ef644fce4dcc4f9d08874f6ec1884f6d8dbe4f34bded4f14e5bd4ed8a9124ed216424ed0d276
  | 6, 8 => 0x67858651671d4c3d66ed703b66cde97166c1d42b66ab20516678d19b6665aa5b666370e96653eca765fd972365e685e3655931e2653cbfdf647db7786466e0ae6444248863e65258638011ec63738213637003b3630f846162b8f3b7627550d76247ad2a62124ff761b95bf961a4d290619d90fa616ac2cf611245b0610b633a605dda0c6058b83160508a875fe9a93e5f812d105f501e645f3c4d2a5f1b6aa65ef3ecd45ea1affa5e9a22ee5e86a1a75e5ccaf05e2ec1745e081e5e5da448165d5961395cf2a95d5ce704d55cc7d91e5cb15bad5ca291405c85ae625be933915bb980515bb131f55b24f2105b076bf15ace95b25a5c0a245a4a61e559fcecc0
  | 6, 9 => 0x7707254876bf5dd576b1416876a9f1e8768c454976173374758bb66a75428a9874e992f374e5bb137480e3f8747eb8ff7438d37c73d159eb736aa94c733f35e672b9c80071d596ed716e329c711bb92570ac95b87082e4a36ff14a9a6fee9ae76f9db7986efbd7726ed73f3f6e9ec6d06e95867c6e7113356e4d8bd16e32e0396e17a4066ddc109a6dd702686dc747e46db89fc66d9b8b716d8865c86d5b1f1a6d4e76156d0b6fa16ca861dd6c9126e66c756be86bbcee7f6b6cfc6e6ad5ca3e6a5e1e4e69e29fbd69cdfc0069a6816e699f814169363de468f63f2368e9ee9168bf1de068ac6e296867a1fd6841b73f681557dc67d59b0167bb5db467aa88ab
  | 6, 10 => 0x823b0b1882254ac381fa6abd81e51e2281dc786681d74e9a81a39f6280c34c42809f1f2f808d70748077b112802106187f969f737f8a21047f7740147f3e0bc87f39b5777f001ec17ec482ed7ea758777e7a12177e1457087df79f057dd3d2397dc4f6d37d7c64ca7d5a15497d4f84c87ce92b537cad3c347caa58f47c72959b7c3d2d367c3912677c2cfebf7c2b0aeb7bf72e347bd8b0027bc583277baf4a2d7b824a297b631c5f7b4ee9eb7a68cbbd7a26e98c7a03061879fe727e79f646a779c6eba57958bb4f79497dc0792f557a791a686b790132f878be59b478a33c0278995610782b0d587820fc0e77dfb05877b5ca4277919d4e776b596c7725da81
  | 6, 11 => 0x8fbe19e68f8bdd228f6d91a98f66dace8e91d4568e71c3148e6f18718e4ed5fe8ddfe1e78daec4508d7f62478d59a8068cbfe1858cafd5908c8a0f7b8c7e01598c6666178c1279af8bd505418b8b07818b86141c8b83d0d68b7eb8958b3d14748acd114d8aa7be778a9c88e88a934e708a8c3d068a6a5ce68a51a20b8a4405e98a1c45d689b4199588f90f7f88f3d6cd88cfa9aa886b58a8885dae03881f883d87e2c37687bcc14d864aef5b85deb879858b0f57854f455585247e3284eda30484983626847637e6842d1b6c841d117b83fcaadf83ee133983c4ad6483b285c0833bb76a832f75e082f7fb3082f3571482e917ad82e4b0ba827d372982496b8d
  | 6, 12 => 0x9c1a15d69c0335799bdf1a989bd07f189bbf1e349bbbe39e9ba24f159b31ae1d9b2460f79a6688a69a0ed81a99e3f5cb99d16fcf98e0bf8f9862743b986198a19801b88e97d8ffbe977a04e89772c0cd9770724797223f1496c5563596b29a3f9690e5ce967c4a549660a55c962921b79627bcd29625225f962064d795b678159577e7ad955cbaea95466c8e953b443f94efffbc94953acb94168c169357cffb932a65b6931ed8ba930852fe92f9ae4292f7b8f492c2b72492637562925a313e9212a6db920b950d91d7f0bd91ab4193919033409147ff5a912053dd9112dd28910ff31c90eee290907a8a12904b54a29038f04f8fff4c7c8ff960e38fd95b07
  | 6, 13 => 0xa8641acca8403b3ba827425ca76c6601a75f6ca1a732eda9a718a85aa6af628aa6a5eda8a67ba414a651fb28a64b0fd9a629458ca5e48862a58e4902a556cc45a5522ef9a5365d9aa5309a59a5053c33a5043332a4cf1a56a4c03351a48e81d0a47c3b74a44f15aca3977de0a37e95e8a366a659a34fa5c2a2edb7dca2a9a9faa260e8a4a213c148a2038509a1fcc95aa1e64c92a1d36385a1bfaf8aa1bf9626a177196ca1299d819fcb70a29f9ab60d9f712ce69f5e93e59ed209319eaf58959e88ff769e5b35969df5b0e79de332769da175a59d90bee19d8fd0c49d8266819cdb69409cc5271b9cbf2ae59cb770629c8751089c79d42f9c733c9e9c7097d2
  | 6, 14 => 0xb56a19b1b55bdbb9b54f3547b545b91eb5177c0eb4f26a23b4e178b0b4d5010cb4d47291b474102cb440d4efb4402b35b42b21a3b3f78009b3c1cc6ab3a4706bb3817822b350c671b34ebaf4b11bb100b0a35657b07d6b99b0543032b02a9940b0244568af77bef7af02d31caed1e61baec8a252aeb89d66ae8b98d2ae881cb2ae6945c9ae6248efae6232fdae5bdaf2ae114767adb0c883acb86571ac9cbb57ac648f02ac54da9fac2d654dabf778f6abeca7fbabe90ca6abd1eb87ab92c81dab23472daa232fe8aa221a35aa126a17aa11e468a9e3c180a9c70650a9b862a5a9515cd0a93db95ba93bc40da92a9325a8e85f9ba8de661da8a1b13fa88fd309
  | 6, 15 => 0xc1b94128c1902921c10956afc107cc06c0ca2b93c0c0676fc03b9ee3c026f819bfdad07ebfd17429bf6b9406bf666da2bf04b412be8cb0f2be84e218be63144abe559771bdf3f257bdb5b7cdbdad66e2bd90f7c4bd4686eebd242d26bcf1b555bce99221bcd131e9bcbdadffbca2397abc74f618bc48b084bb80ce25bb128e58baabe237ba8d7f95ba8ca394ba74be23ba724392b9cb3a81b980104bb97c4e18b97674c0b95ec9e6b913c7f5b8cf5271b8cae755b8375e9bb823f8d8b81c3f49b7d518ddb7c85a2cb7c5583ab7bc5548b7747781b75d53a8b7212958b70cba31b6afc564b694b711b67ecac6b6680ddbb66056fdb634992eb5f24f58b5dad976
  | 6, 16 => 0xcc54dde5cc47c8d0cc3aeb9bcc22a61bcc0081edcbb59b10cb98709acb9034e6cb787aaecb6b2a3acb6aa950cb57b348cb157372cb0c7241cb0811e2ca60ff1dca0ee50ec9f06c15c9da4376c9c0c485c98f41a1c93cbb00c91e7a09c90b6e02c8a400bdc87bb3fbc859a582c82251fec7f74a2ec7f6f96fc775c4c3c7629b16c6fa342cc6e30cd1c6a7891dc66a1fcfc660c4d6c6552c83c6414ab4c63e5f4dc600ab2dc5c6b530c59262d4c5734122c549db4dc537dad7c4e60d4ec4dc135ac4a01549c482b571c474c6c1c414645cc3f0b0e1c3ef848ac3a4aecbc3334cf0c2c7ab7fc2aec2d5c2a65717c27050bdc242e08ec1e93f95c1d6d336c1ba9ae2
  | 6, 17 => 0xddfb4188dccab5a0dc6dea7cdc2ee3fddbe1a6e5db966693db8ad4fedb53152fdb47570fdb46631edb391cffdb32cd10db0c44b3da4ac029da4a05cfd9b5be49d9a47bd8d89de4a6d853555fd840a72ad7be2970d7971780d74e9279d7303dadd72af889d6f913b2d6d1e623d6ce2d65d6672655d565d657d55d5aa5d55af9f1d548bf2bd4aff760d4556171d3e939aad39f2d81d3315ec6d27c277ad278a9afd2592edbd23613e6d1ff31c8d1f5245cd1a3e491d18aa6e1d12fc961d1214657d0d18aaed0a46594d077b66ad0506d15d036bd6ad032d28dd02ccf8dcfffb34acf48634fcf2a6590ce43bdd4cd7cbe51cd2d3e9fcd1b4ad5cd15fdb2cca6c93c
  | 6, 18 => 0xea1d6cffea03e114e9b1a1bfe98eb7b0e94da2aae9374517e872ec00e863828fe7cc2f50e7b606cee757a0c9e71e4c29e6d927ece6c4b3d0e67d32f8e6364ebbe61d4b10e5f921c1e5e0401ae5a9d92be56bb67ae5130393e4f2d0b1e4f03ac9e4a5b796e48b65ffe48a8617e451189be429c270e41ea3d0e40937e3e3d89c31e395a151e395046ae37f6fa9e36d6277e348b04be31914c9e2d4f104e2b9a5e3e286264ae24b0abfe2479b9fe235ffa2e18a7737e178809ee16a6a1fe112cc52e1073a11e0ff7af6e0db9b65e0b33483e07cda5be05bddbfe023fe85dfae8f63df6d084fdf3c9af7decd7897decba8e5de9c59b6de92d4f3de7ed416de3da1bd
  | 6, 19 => 0xf6a97ac8f6631c95f5f5bf48f5f476e5f5f0455cf57d9bd8f57c3a3bf5746fa5f52ebca3f524d58ef51a5c59f511cd04f5011ea9f4d6f53af4c5eb36f4b778f2f4b12c79f4908ef9f36fc47ef32fd032f3122c0bf30425ecf2af2963f2686607f24decf9f2267a7af223e7ddf21cd864f20e95cff1c43a28f1a00d3df160d5c7f13f9b1bf09fcf26f09d5447f08e10e8f07bef95f078fcd7f063303bf0532ca9f0060d04efd90e04ef66e981ee5bb3bfee0ff1d3ee05fc0dedda1bf9ed7d0b00ed276effecfc8273ecf604fcecca592fecb73138ec6e8205ec31dec7ebe45292ebb009c9eb94d2e0eb0f4f15ea9a4d74ea928dc8ea7fc1f5ea2a432eea227a07
  | 6, 20 => 0xffe4cffbffcd4dc4ffbf6ecdff5c65effea74555fe6c15dcfdb6fa3dfd6e1994fd6ceefafd6a0c39fd64db48fd38812afd08dfbbfd046914fced2c35fcd3cf92fc7745b2fc2ca49dfbede444fbe0bbfafbbd14fefbb606f8fb313baafa8c4dc4fa80274bfa4d42fcf9bca8d8f9a23a77f9677e37f9185333f8f61f5af8c7272bf8675426f854cbb1f84ee67af842e997f835e297f7bc2cfbf7b6f4d5f77d2d80f71c9c46
  | 7, 0 => 0xd04b4ab0d0209980c9328990c7515ce0c3025590c2225300c1b94cd0c0be1630b902f9c0b8e7acd0b7770420b19df0c0acc9fe20aadd59f0a3f5b1d09dbbd9309daaa44098a34cd0924bfcf0903130308e4aa6d089c4a3d0871ef10084c4a9c07f2e66c07e13361078cc032074e4c280741793606c4257406a32aa5069abf9f063a5d3a0620bd3c05f6b71805dba0bf05b2eac505a82a2b058ca52a056af0ba055f7da805406a46050df541050cdc2204da22f204b7811a0496e2140451cc9a03b5ab9d039e9771036355ec0336fad602adf4bd0254fd18020eb2de020a3495020343d9016d7b8200f401fd00b36277009978f500870fb9001c45a100161144
  | 7, 1 => 0x19084dea18f17e4118917f94180060df17af700e17a6633e1769b9701747ce4016e3f63b1699027b16749e4c162a8e2c15ee518115e3d4b915d7940915c9182814cd083e149a4ea1140640e713fad12613eebce213b13c8e138f94061383ce7913650d92134a229e1332ca0113315a4f13181fe3128628ed122854791227f09d1203045e11e1a20b119a205711887ba01182c6e91158bc8d11391be4112565b210e829b910b35790107eac71103e1b85103915950fcc143d0f7d0cdf0f4f503c0f39231c0f250b2c0eeac9300eddba560ed51c0e0eabb3050e7fee610e55445e0e4fc0710e3cb2ed0e0a89540de5c3200dd3027b0da5fa6d0d6c83c30d4e5523
  | 7, 2 => 0x23b0b50723a49e282379a87f235fed822342ad96232fdfb723289f852317cee322f22a5922a6ae6422a6614722a39c5a22272e9b220099e7219e81df21701c68212acd6b20e11eae20c4fae5202d96911fe205301fcedf871fc846b61fa76a351f8fe7ac1f7d5fd91f435ae21f2bd86d1ec106fc1eb80c511eb51be91eab76571ea89fbe1e62bed11e5db8e11e0058df1dd645d51dc0306b1db3762d1daa88951da432d71d953e331d7550671d64cb081cfe81b51cf9bf5a1cdbc0801cb918541ca711891ca4980d1bf318101bde1fb41bba40231bb5a1481ba767941b5aa7ce1b3609e11b01b5dc1a939d131a21454a19cc001019b45c24199881841929eff6
  | 7, 3 => 0x2ed106232e9b3ab82e79a6882e7580902e55d47d2e12e0fb2dca65fb2d0620322cc6b4a22ca863242ca651be2c5e76922c44ec3d2bb4b08e2babaa682b7c891d2b32a9b92afb3ae92ac5b9242a88612a2a7f6c962a62b2842a3e98622a2a950a2a20277c29f77cbb29f2bb2d29dea6c329d8170d29d523c129ca31f729974162297f4b1a296c5440296883742920d6ee291c552e290c466228e13c0c28d6b9ca28d4d794288fcb1c2822a2ec27d27a5a273c4f3c272c34d226e599cc26bea96526144d3626099ed525ce8def25ca9e5225b7586925b7331f259c4a16258bc88925651281254469e3252fa4c324d5fc07246a0b8a2430c05a23f4b53323efb985
  | 7, 4 => 0x3962e31b393fefff393c29eb38ed460a3899b8e13843800637fc8ae137d189163765534836b36007363e5dbd362670f83622fc1e35f71da635ece7ae35dc57f1358231293574f688351fe3e4350e8d43350a9d5834fea1b034ce483534aeaf243477943434641e84340d29f0340559ee3403b3df33f8b6f933c88a7233bd654d338b1457334b791132fa9f5332e598ee32d4864e32674c6c325efc5732447a0d31dd193231da1a7e31cf9c5931af17ac316156cb313507a63134e2c2311c4634311656bb310afcac30edd23630c08bd63074800e302f8f992fc7fa742fc216982fc1b40a2fbbd2e12f94bfb42f7e31ac2f76da822f2fa5122f2b004b2f15f2d7
  | 7, 5 => 0x442d00d1441e6a7c440bbfca43f1bb5243cbc12243a6d475435368dd4340b35a432588e842fc4e1d42a5c7fd429bb670423d3c4e4234135941dfcc2541df7a5141c3487d41ab955a41588a444144107740f9299a40e6327b40e06b1a40db27b540ba3bb340ba251940a1669c40954fbd4093cf934053abe3403006323fa021c53f5f859e3f4b062b3f1cfa913f1275823f0364cf3e71d90e3e2424c43ded95d93de681683dd346403dccbcab3dbf9a573d9603653d8362ea3d5edcee3d4d45463d138b0c3cc1064c3c6e3d413c340c773c121cd63bed95723b9f59253b901f663b7a7d2d3b3a508c3b20ac953afa570f3aefc9ab3aa0418d3a53efb239e2a2de
  | 7, 6 => 0x4cad02654ca0b7c64c980e0e4c93aeed4c7de44c4c17e98e4bfbeabe4bce7e6f4b9330ee4b92cec84b60c7774b5b13894b5b0e5c4b18d1074afc9a304abb17904a65bfe64a48324d4a4690744a40b0044a2a36374a2198354a0da39f49cc1a8349b4c2b249a68b814999aeaa49638f0849547ee648f220d548e7cc2148d75f8d48c2c413483be76747ef23c5478d5981477912bf472f49f746deefd346d41703468655004653b4374653357e4650a5194646e00c462698db461e683b4615193845e42abb45dd1c1545d333c345bd00e6458bc1a6457f5883457ce1024559b20f4553c501454de4cd44e1feeb44cc476244af6d2d449286474489826f447f5f9c
  | 7, 7 => 0x59213d7c590cacf058ee2d0458ec85ee58d6137558c7185158af6f985880dd97587751ae5874c9ef58048aff578a7e97570f095256fcdbbf56fb2fd856f51c3656f25adb56e5f14b56d3c25556c2b53356261d7e5615950755f7ea8955c50fa7557ff44154dd9363542a9fec53d589f4539fb7ea533d603a5310cae852f219fd52a402e85250435052477d7f52267abf520b52db51cea8ce51bb968e51b7a6a551529dc4513f899f50b5442c50a7d0d1506f731950099d8b4fe7ef644f441adf4f3e1f5b4f2fba634f24ab4d4f22f2e64effd9ce4effcb014ecd1a174eafe4014e8393474e8144a54e3c11704dbe7cd64dac7bda4da2473f4cd6fe2b4cc3be47
  | 7, 8 => 0x649ba7d26483cd406455bf086438e66363668026632afeaa62e6278762ddcc1362d4ecdc62d1407c62bc2e5c62adb27b6296db27627112ff61a8479b619f1ea661959ca0615cf930612e0d7f60d3573560c395916074e69c602ebcf15fecffb25fcef7565f83829a5f7741105f05686d5e6d15f35e318f2c5e0fcfb95dfc82eb5da84a085da448165d9e3cb25d97f1e35d8190c05d37c7f85d1784d85d05a0265cf0c0825ccc20845c8704475c7c04cf5c4850ef5c05a82b5bfedc645bd1ec345b799ad45aef23a75ae82afe5aca5d735a86b4fa5a757c235a357ed25a1c22fa5a0f56b15a06e3f659e3c8af59b332f559a1e079599d23675997d10e597460c8
  | 7, 9 => 0x6efc04706eac48236e9fdaee6e73d1506e6ae51b6e5a34d56e2ca2d66e0d8dc26dc747e46da5f5c16d11b0616ce729ed6cd730016ca5bfe46c6c74b46c58c5776c383a706bbcee7f6ba6340c6b9ca6a46b9513516b924d1e6b66f60b6b504f2a6b3804a96addba7d6ac5e7666ac0491a6a49655b6a3a5f1d69cae70769bc6b2669b46fdc69a8c8e76991695b698ea82c697b8f496954d60168f63f2368e6746468b2c134689eda766877aed8686e170c68025c1d67e20fe067be173267adb0e3676cef0a673d759c6684c08566321c6b6610b5e06604d82465df9c0165df366565d0f28d65c7f1e165bebf8465889ab7658297b7653e3f10650c780064a6aa8e
  | 7, 10 => 0x7a36bada79e0877079bc3e8279b5f001792e645b7929869078d0df78788c2ff57888ea1c78740b5278225a4c7806e96477dfd53c7779794d776f4b39772fb08576c34116767bdbb5767a28457631638f75e78e8a75d2542f75bb541d75a2edc7759a62227582c11274ebb28b74e4177e74415c4d742d675f740114a173ec552173e89d1d73e5a4f8739d6ef273964a897394462073353a747311c72972c7a5f272ba3b1172a8708c7280092672214a3d721121bb71faf0d171a437ce71a075537155f40571106c8c710533a271006e8f70e0d1a870b2861270a1cd2a70827fab707dcbb870403b946ff14a9a6ff0d9016f79c33b6f300be06f29ed786f172c54
  | 7, 11 => 0x84dbe95284abe5fc848d35118488066b8469de99842e27318426b5d983b6318783b377ea83ae73c283a366408379d2b5832f75e083240ce482f711c782ca2daa829f1014827d3729826c8033823c975a821c969e8200c01581f9f34981c8c2f4817e5fd98167be34810886ac80ceed0080383f3b7fe08fc47f79fff47f6227847f4d070a7f31e7b87eee8de77ec9c7b37eb222257e98f4b87e62c7897e5eb0787e2ed4767de466fc7d8a94607d7e53b07d6f894a7d6b8e997d4a419d7d22d1117d20a7bc7cd3c63a7cca0cc87c7fc2207c7f02d67c164f257bf919a77bcf9d887bc583277b50240a7b28e4477abb7e1e7aa5bbb37a68cbbd7a5120837a471740
  | 7, 12 => 0x925b9ccb9227fb5891d3170e91aa43b591248d7d90f2ef9690e8dbaf9097827090880b659078869d9061903f90211671900c104f8ff9fb1a8fed66408fc8b38a8fc281498f81b9038eb1e6fc8ead3fb68e98649a8e902fad8e64b5868e171fe38daa93db8d9ebf6c8d7869e68cbb13f68c10cb318bd780018b90331e8b7a0b718b6d2c9d8ad5765e8ad0456d8a7a9db88999da748970749f8952d794894c23d68916dc0f88fee804889ca5cf87f92e4087f92ca187e29fff87e0e1ce87baf9a787b698fb8763502a874f8de98746a1cb86bb989c865fd91e86519f6a863291508618a37a85d1b7bf85cccd538577d88585725e5585695839851faa5584eda304
  | 7, 13 => 0x9f0c24059efdaaf79efc6afe9eacaeb19e4ff7719da65c4f9da499f29d8d6ded9d4f28a99d0216479cd4811b9cb54cea9c7303149c0945a09baa73869b65def89b6424f49b53791e9a852c3d9a78a26b9a67f3379a4707359a27778699fc2b8699d8c2f499bb987e99b4d66a9991cfe9998e521e9952a78898ceb7f09855066897fd6b5a978f79579773f4429770af10974a5a399728c2da970c9b3696dd23e596ab2fe396a8bb9f9691d3cb9603bfef95fb950995e4b78a95dce18f957a9ecf952b22c5951f69179512b28594e03be89458a618944f22cb940a32c9938b73e29350940a93444da193384e8a9322152492f9ae4292ae190992a5dd55926d5bb7
  | 7, 14 => 0xa83a8f3aa7e03bcaa7c8dcf2a7b0e629a7a89095a77f2ac0a76b4f4da7534e34a717aa71a70d7892a7096697a6f7a638a6ee8fbda6ae84b7a697cd48a6762452a6592d5ca64b8413a5f0896ca5e15154a5bd451aa57737dda561f73da5447680a53cc30ca5053c33a4dd2ab7a4c4e036a4b7b929a4484375a3c73aaaa3bd8ff3a3a74f86a3731f65a335d7c9a31efd93a2c26954a2b06926a2a9a9faa27ef77da266a05ea2642b0fa24ec56ea23d3a6aa1c22db6a17ec228a177ed5aa143ec0aa13deac6a13530fba0ca5129a0ba2447a0a58af5a09f4f5ea06bbb55a05ae948a03a73baa014be799f846c869f78800b9f4b9b119f2debc79f1792e29f0d4833
  | 7, 15 => 0xb3562109b301ce03b2f9fb01b2e61f3db2a359d7b296ff79b28f99edb28ec94bb28c1e08b27af886b222452eb21e551ab1ce41b3b1ca64fbb1a525d5b197c2b1b1908a5bb177d426b146c193b14512a9b0f097c7b0c74a2eb09ca619b08e6291b08bd20bafe9653dafb5dacfafae9a9daf8c21beaf770d74af470c66ae940c08ae7a07f8ae397ecaadcdf49aada685f3ad74f065ad09eef0acbf819aacb62ed3acb391a9ac749abdac261f43aba47bb8ab645cefab2d826faab8de38aab60831aa844201aa82d705aa7c5c56aa6bfa8ca9c30347a9b862a5a99bceb9a9979d70a9925c3da9781c6aa9631605a8d0e661a8d05791a8cc5a0fa8bab558a86de80d
  | 7, 16 => 0xbbc972e7bb96819fbb7be6e9bb49c479bb245619bb12f295baabe237baa52b5cba98dc13ba98d9a4ba856cedba506113b9b21282b9720cd1b93c22e9b905c68eb8f95d6bb8d9e297b8c7e9b5b8b5b5acb8ad8c6db8a0635cb89f0619b82841cfb815601eb7bc51e7b7b6ff89b7b2fcb6b79ae05fb758a4ccb737b8cab6f86a26b6c4937ab6c22164b6bbff2ab6af85aab6ad8349b6700d87b65e1225b62b8f22b5e529a9b5dad976b58ff299b57ac8adb5259a42b4fdd866b4f26a23b4f0c84ab4d32803b4d28f2cb4603763b44f35e9b437600db42e8dbfb41d317db4122ae2b40dfa38b3c24a54b3a5aac0b3a2aa65b394a505b38aaa03b3842a74b3753e16
  | 7, 17 => 0xc4b98e87c4b86710c4b52f51c4ae0fa4c49e2c96c44c184fc422c476c421d5b9c3ef848ac3e97801c3d7f3c3c3a85e1ec39d5f66c38bd864c368bb42c35a978dc3547b42c2e81ec8c2ddf763c2ba88afc2aec2d5c273d935c21c3bcac1f7f2dcc1f081bbc1ba9ae2c1a1f633c19a451bc195cfbac130ec2dc12f60eac10c93d2c0e90b75c0ae4188c00bc7c9bff60ab6bfe75e4fbfa57f07bf907b7bbf654938bf54dca4bf4b8b06bf4a4801bf04b412befa817ebe92d5efbe7b3d7abe49b3e6bde751e3bde508e2bdbb02bebd5c6ceabd5bcd54bd4686eebd3004cebd1857eabd0a06e7bce99221bcce83cebcce2230bcc3dd08bc9e6e98bc570937bbfcd59a
  | 7, 18 => 0xcf54708acf45dfa8cf2e0516cf2cecafcf249d9acef39fbcceb7a507ce95b829ce8dcdf0ce0c0558cdaf83bacdae86e1cd5b5eafcd3ae17acd29575eccc52a17cc5e9a47cc2a8ce7cc0081edcbf15696cbdfa60acbc8b130cb7d8f0bcb7c3922cb53dfaccb0f48bccac1c8ebca9937b6ca7bac83ca7074eeca6c5fc3ca62ee03ca23e985ca17d2a6ca04774ec9e8e892c9e39e8ac9d34933c9bb24ebc9998624c928a34fc8de0601c85561cec836e293c7b5b44ec7a9a766c6fa342cc6e637d6c6d9a3e1c6af14d6c69e7be3c673f56fc6720e5ec66f499fc660c4d6c5c82ef5c5c197f6c5b68f60c5b34d4bc57d4818c524134fc5182a83c4f17c22c4cca2ac
  | 7, 19 => 0xdad4760ddac02a51da7c2b47da48fb0bd9804c5ad92ea3f0d9137c0cd8c3bfbfd8bf10e2d8b7b395d8a72e36d825c4b2d81c9bbdd80f767ed7fb9027d7f17e9ad7e10ea1d7ba10b1d76bb5dbd74112a8d72af889d70b1f32d6b13ff8d6950e2cd65829b5d64b4564d61a90f7d5ce9639d5429448d4ef98fad4d3b822d43d9a79d3ff0dd7d3f5f589d3e74363d3d3e2c2d3b5450fd379eceed35e178cd348fc3ed321e6aed3172ba3d2d905dad2b65212d2a6e32cd28c47b6d27f6d55d257e8b9d1d58eced1c4056bd171a6aed16ca0bed0b2fbe9d0b1cce0d0951cd3d07fa50ed06ac56ad00f6b6cd008a737cff10b82cfb6afd6cfa91bc4cf70a4a7cf6baa1b
  | 7, 20 => 0xe6343ff9e6341ff9e62b425de61c5f1fe6098730e6048775e5728106e5644b83e54ed277e4e86232e493496fe46027d7e448279ee4269aa0e40937e3e40862a6e405ac2be3c6fa69e3b180c3e38f2d78e38d55f2e364a704e3144500e2d452cfe2cbffe1e2c3e572e2a3a791e28a04cae2760958e26e9800e24b0abfe1f74cd8e1e47322e1d5d790e172e9bce15b3794e14d27b3e1410c7ae1309fe6e11c54f4e10d0180e0c772e2e0a276a2e07c8c05e0779f1fdf38302cdea9e572de8ede08de6f3874de38bddcde20735bdd52a862dd2587bbdd22cdcfdccedae9dc8e32f7dc3c3c9bdbe1a6e5dbbbbc27dbb5b57bdba8edfedb73afb5db24685edaef1085
  | 7, 21 => 0xf0eeabedf0db6dd8f0d41a31f0c61ab8f0c49457f0aea816f05e0487f053fd4bf0245ddcefe444efefb3174fefae6c75efa703a7ef95be8def61b94eef52b4eaef335fc1ef08fb1fee459ecdee28865dee05fc0dedecc577edbb694ced5cd378ed36437becf958ccecd2c037ecbb8889ec9a04c0ec83f7cfec7745f0ec72facaec6e369fec303564ebfd3c28ebdf6cefebda579eeb9c5f34eb98aba3eb49207aeaaff6e4ea720840ea4304a0e9b2b78be9a37503e987797ce9827d08e9799f20e96f829be9060583e8905c35e884d77ce7c483fbe79d5b38e7590b5ae74840b9e7381f58e720bf9be6f5d7f9e6a67a04e69551c9e6936f92e673c6dde669c3c7
  | 7, 22 => 0xf9c5a654f9c5698cf9ab8732f9846b9ff983ac7ef96548b8f9008fb6f8d86693f8c94a3df8bdf346f880c6d4f87e8759f8604737f85b0967f848f742f833943df7a72054f7a500cdf7681821f760f6a9f7566a5bf74e09e2f71695e3f6c05a35f6bce05bf6b5bc52f6a97ac8f6833c25f5c1fe84f5b4f1e4f5b29c5cf59f4fabf542c7dcf52ebca3f525060cf51f298df51729e8f4f0f076f4cec5e7f4b9f515f449be90f42bd9dcf4081177f3fbd0c7f385e334f33eee0ff336f2c5f31b8797f313ec44f30425ecf2d7cacef2abe031f28ad33cf26baf2df22de2fdf2215d5ff1e257c1f1bbfcddf180c0ebf1476d5df1409a1bf13efbbbf1153c05f108aff1
  | 7, 23 => 0xff945926ff4da10aff1f3ecefecd8eb0fe6faf54fe69f639fe17ffddfdb6fa3dfd977f69fd3711d2fce97492fcc3aa8ffcc1f12efc99186dfc8aea43fc731467fbefdb6cfbc7748afbb606f8fb71c623fb6b201bfb296313fae284f3fa979e16fa72eb60fa0187f4f9f85eff
  | 8, 0 => 0x2f1086872d2b64b72ad2a9b42a36041229ac83962877dd4e27d93e0027c93ad127b164f52781934226dddbc7268e2ccc2547379b24f1d90e24c639ab244d7067239e97c522b3913a21f40ce0214b27411f28e87e1d22f2e51d0c61251c1160c61c02e4e51b22957d1ae554351a6beff41a28899f1983ef5b18572f9f17c2485d1742223f1723715416ed244d14b7efae14445611141f8fdd13b478a212766fe6126ac74e11c9fc591106cdc710dfc44d10af5719108a262d0f1c517e0ecd7e060e9187990e532e160de1f81f0d4c5b2b0d359d660c9500f207f0d02407695452046cf47e0451cc9a0402104d0327c54502fbbdeb020fff7e011dc73700f26ece
  | 8, 1 => 0x6167758561356e3460c081b75ff63ef25fecffb25f938c875cfc81f05bfedc645b1760205ad310425a9a33625a0f56b157833ccb562852a0560409b2555e780a54bb116254aaa4ce5310cae852b235145223ea5a51529dc4509f8ca34fc5f4ae4d2e4be94cae6cf64c8d80f44c034b734b43cfa04ae5bac349dfd61947e5621747aec13b46f3f1d646cd9c5045d1eda143cfd0224307780a42a809fe414c634940f62fdf3fd89f2f3ecde4943ce83b323cc117773a2919be3a1aa6c239c95bf0382614fb3818317e36ce802a356a86a33463105d33c0c90033549545331f83ef327eb8fa327c9e7a3265f799315f0dca313507a630a94148301873802fd10e1f
  | 8, 2 => 0x97aac54294ea215093a06ffc923c7675910f431b90c13cd390c0e84590970119907613238ed4acb68dbf9f568d452c7b8c6c5e0d8c0b847c8ac1d328895dd9a1895198f186bb2776861a5c8185b3ccb184fccbd184d2c17584d0ab2d83b8206d83b31a7d836cb1a6824f20f68124f5e781127705810644fc7f087fb57e67abc27d55c27b7a3e2a5c78e4f5a278ba6f2e779b444e773a3b4c76b0ffbe76374ac7740114a173a4843a71e3fb21719204c5711184516f300be06ee525036e04382c6d7b8cdc6d7263e76d6ed5cb6c96dad26bf88c416bf2d3266952e2d9690b0d39684ad96a6608c41364ede01564d6e24c64c172456482b4d963d8096f630363cc
  | 8, 3 => 0xc98e47ffc8bac5fac88323f1c82a4e78c66c1ee5c634e73dc5ca4838c58557c3c4cca2acc1ad5ec7c0510313bf942fc8bf75efa6bf488357bed51344be769f18be620e8cbe2c3e52bcc844cbbb5f66ffb9a45e1db981579cb7f96484b6c414e4b4552c9db40dd47bb3c7f7b0b25ec8e9b19e29acb110084db0b62913b0b06ff8af0a244eaef48215ae9fb3e9ae745bf7ab768fc9ab75d046ab1ee052a99d0106a8fc3611a888922ba77db8c7a7376a35a64e8b36a58567cea558841ea54e664ba467d71ea3c73aaaa3bd12ada156df12a022680c9dc6e8679ce2885c9bed4a379bce994c9b4c7f429a02cdee98e639c8989ed467985000ef97e4107297de4ccf
  | 8, 4 => 0xff0a3806fee73185fdf4a2a0fd13df5cfb34fe8ffa359d84f9dd0963f8efc2edf899af3df867a7ecf8037aa5f7a272fef72878aaf542c7dcf4da989ff2f404dcf28c5bebf1dccc71efdc7d24eeca28f2eda087bded5a8c58ed36436aece046c1ec85e6b5ec4ae460ebeba476ea4304a0e884d77ce62388c3e47a7377e2760958e1edd638e010dfbadee0faf3dd44ebefdccedae9dc851221db7c6105db27b5cbd982c8fbd8fc9c9fd7fdd228d7b2eb4bd7a6873cd753c3f4d64ef1c4d6363344d5f72ec6d5eb17e7d5053b33d4c65289d1c37e0ed189d4a1d0fb95a8cff609b7ce63f497ce00b9e2cdef810bcca5cfb7cb78c448cb41d630cad7f953ca1e5d15
  | 8, 5 => 0xff123350
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c02871deba47a138b749d50ab158ad0fb03b1c5fa42346308f8b65ae77cbd1826356820c5dbd09883ef2c9303e51fe3b3d084ce73ba45360242a74e0043aed2d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00afaaafaaafaa0000f00ff00ff00ff00fccccccccccccccccffff0000ffff0000cfcccfcccfcccfccaaaaaaaaaaaa00000fff0fff0fff0fff
  | 0, 1 => 0xf0f0f0f0f0f0f0fff00ff00ff00cc00f000f000f000c000aaaaaaaaaaaa8888f000f000f000f0000ff00ff00ff00ff0afaaafaaafaa0f00ffff0f00ffff0f00
  | 0, 2 => 0xffffccccffffccccffccffccffccffccaaaaaaaaaaaaaa88ff00ff00ff00ff33f0f0f0f0f0f0f0f0ffffffff00000000afaaafaaafaaafaaaaaaaaaaaa008800
  | 0, 3 => 0xf0ff0000f0ff0000c0ccc0ccc0ccc0cca0aaa0aaa0aaa0aaff00ff00ff000000f0f0f0f0f0f0f000cccccccccccccfcfffff0f0cffff0f0cafaeafaeafaeafae
  | 0, 4 => 0xff00ff00ff00ffffffffffccccccccaaaaaaaaaaaaaaaaf0f0f0f0f0f0c0c0aaaaaaaaaa88aa883333333333333333f0fff0fff0fff0ff0f0c0f0c0f0c0f0c
  | 0, 5 => 0xf0f0f0c0f0f0f0c00f000f000f000f00f0fff0fff0ffc0cc00ff00ff00ff0fffffffffff0f000f00cccccccccccccc00afafafaaafafafaaf000f000f000f0f0
  | 0, 6 => 0xff00ff00ff00f0fff0fff0fff0fff0ccccccccccccc0c0f003f003f003f003ff00ff00ff00f000f0f0f0f0f0f00000aaaaaaaaaaaaa0a0aaaaaaaaaaaaaa00
  | 0, 7 => 0xf0f0f0f0f0f0fff3033303330333033ffcceeccffcceeccf0fff0fff0ff0000ff00ff00cc33cc33ffffffffffff0000f0f0f0f0f0f0f0c0f0fff0fff0fff0f0
  | 0, 8 => 0x555555555555555500ff00ff00ff00ccfffcfffcfffcfffcf0c0f0c0f0c0c0c000ff00ff00ffff00f0f0f0f0f000c0005055505550555055aaaaaaaaa0a08080
  | 0, 9 => 0xf0fff0ffc0ccc0ccaaaaaaaaaaaa0a00f0f0f0f0f0f0f3f3f0f3f0f3f0f3f0f3f033f033f033f033ccffccffccffccffaaaaaaaaaaaaa8a8ccccccccccccffff
  | 0, 10 => 0xaaaaaaaaa0008000ff00ff00ff00fc00ff00ff00ff00ffffaaaaaaaaaa000a00ccccccccccccccff0f0f0f0f0f0f3f3fffccffccffccccccff00ff00ff0000ff
  | 0, 11 => 0xcfffcfffcfffcfff0fcc0fcc0fcc0fccffffffffcfcccfcc0f0f0f0f0f0ff0f0ffff0000ffff333300f000f000f000f0fff0fff0fff0ff000f0f0f0f0f0f0c0c
  | 0, 12 => 0xf0ff0000f0ff00ff00ff00ff33ffaaaaaaaaaaaaa000fff0fff0fff00000ffffffffffff0f00f0f0f0f0f0f00f0f00330033003300330f0f0f0f0f0f0f00
  | 0, 13 => 0x3333333333333030f0f0f0f0c3c3c3c30ffc0ffc0ffc0ffcffcccfccffcccfccaaaaaaaaa8a8a8a8fff0fff0fff0f0f0ff0fff0fff0fff0ff0c0f0c0f0c0f0c0
  | 0, 14 => 0xf3f0f3f0f3f0f3fff00ff00ff00ff0fccccccccccccc00000ff00ff00ff0000333333333333330000ff00ff00ffffff0000ffff0000fffff0f0f0f0f0c0f0c0
  | 0, 15 => 0xffffffffccffccff00ff00ff00cc00cc0f0f0f000f0f0f000f0e0f0e0f0e0f0eff00cc00ff00cc00000f000f000f000fffccffccffcc0000f0f0f0f0f0f0f0ff
  | 1, 0 => 0xfff0aaa0fff0aaa0cf00cf00cf00cf00a8aaa8aaa8aaa8aaffffffaaffffcc8800ff00fa00ff00fafcccfcccfcccfcccf0f0c0c0f0f0c0c00000000000003333
  | 1, 1 => 0xffffffffffccffccffffffffff00cc00ffffaaaacccc8888ffffffffffffccccaaffaaffaaff00000303030303030303eeeeeeeeeeee0000ffaaffaaffaa0000
  | 1, 2 => 0x33332222ffffffff00005555ffffffffffff005500ff55ff00ff55fffafafafafafafafaaaaaaaaaaaaaffffffeeffeeffeeccccfffffffff0f0c0c0
  | 1, 3 => 0xffffffffccddccddfafafafafafa0000000000000000ffffcccccdcdcccccdcdf0f0e000f0f0e000ffffffffff000f00f0fff0faf0fff0faffffffff05050505
  | 1, 4 => 0xffffffffffffff00ffffffff0f0c0f0cffffffffffff00fff0f0f0fff0f0f0ffa0a0a0aaa0a0a0aaf0f0f000f0f0f000ffffffffffffffccf0f0f0a0f0f0f0a0
  | 1, 5 => 0xf0f0f0f0c0c0c0cff00fa00ff00fa00f000f0fff000f0ffff00ff00ff00ee00aaaaaaaaaaaafafaee00ee00ee00ee000000000033333333ff00ee00ff00ee00
  | 1, 6 => 0xc8ccc8ccc8ccc8ccf0fef0fef0fef0fefffffafaffffc8c8aaffaaeeaaffaaee0000000000000f0fffffffff05550555ffffffff11111111ffffffffcfcfcfcf
  | 1, 7 => 0xf0ccf0ccf0ccf0cc5555555555554444af00af00af00af00f0a0f0a0f0a0f0a0fffffffffffffcfc0000000032323232fafafafac8c8c8c8000000000f0f3f3f
  | 1, 8 => 0xfffffffffffff0f0faaafaaafaaa0000ffaaffaaffaaffaaafafaeaeafafaeaeffffffff00550055f0f5f0f5f0f5f0f5ffff0500ffff0500cfcfcfcfcfcfcfcf
  | 1, 9 => 0xff00ff00cc00cc00f0f0f0f0c0c0c0c00000000003030303ef00ef00ef00ef005555555554545454ffff0000ffffff000f0f0f3f0f0f0f3fffffffff0f0f0c0c
  | 1, 10 => 0xcccfcccfcccfcccf0f0f0fff0f0f0fffffffffffffff05055555555555555050ffaaffaacc88cc88fc00fc00fc00fc00ff00f000ff00f000fa00fa00fa00fa00
  | 1, 11 => 0xffffffffcf00cf000f0f0f0f0f3f0f3fffffffffccccddddaaaaaaaaaaaabbbbfffffffffffff000f000f000f0000000f0f1f0f1f0f1f0f1fff0ffc0fff0ffc0
  | 1, 12 => 0xcdcccdcccdcccdcc0f0a0f0a0f0a0f0af0f0e0e0f0f0e0e000ff11ff00ff11ffffffff00ffffff00ff000f00ff000f00ffffffff1010101000ff00ee00ff00ee
  | 1, 13 => 0xf0f0f0f5f0f0f0f5ffffffff000050500f0f0f5f0f0f0f5f0f5f0f5f0f5f0f5fcccccfcccccccfccfefefefefefeccccffffffff00110011050505050505ffff
  | 1, 14 => 0xaaffaaffaaffaaff00ee00ee00ee00eef0fff000f0fff000ffffffffcdcdcdcdffff0300ffff0300ccccc8c8ccccc8c800000000000000fff000f050f000f050
  | 1, 15 => 0xf0c0e0c0f0c0e0c0ff00ff30ff00ff30afafafafafafafaf0f0f0a0a0f0f0a0aaaaaa0aaaaaaa0aaf0f0f000f0f0c000aaaaaaaaaabbaabb0f0f0f0f0f0f0000
  | 2, 0 => 0xffffffff00500050ff00ff05ff00ff05ffff0000fffff0f0f0e0f0e0f0e0f0e055555555555500000f0f0f0f0f0fffffffffffffffff0f0fccccccddccccccdd
  | 2, 1 => 0xff00ff11ff00ff11faff0000faff0000ccccccccffccffccfaaafaaac888c888fcff0000fcff0000fff0fff0ffc0ffc0ff00aa00ff00aa00ff00cf00ff00cf00
  | 2, 2 => 0xf0f0e0e0f0f0e0e5555555555445544fcfcfcfcfcfcfcfcfffffffff000c0000f0f1f1f0f0f1f1faaaaaaaaa888a888cccccccccfcfcfcfccccc0ccccccc0cc
  | 2, 3 => 0xfcfcfcfcfcfc0000ffffffff03000300fff0faf0fff0faf0ccccccccfcfcfcfc0f0f0f0a0f0f0f0aaaffaaff88cc88ccffffffff05000500afafafafafaf0000
  | 2, 4 => 0xcccccc88cccccc88ffff0f0fffff0f0ffffffffffcfcfcfcfafafafafafac8c8f0f0f0e0f0f0f0e0ff00ff00ff00aa00f0f0f0f0f0f0ffff000000000000f0f0
  | 2, 5 => 0x333300003333f0f0a0a0f0f0a0a0f0aaf0aaf0aaf0aaaaaaaaaaaaaa00aaffaaffaaffaacc88fffafffafffa000000ff05ff00ff05ffaaaaaaaaaaaaffaa
  | 2, 6 => 0xf0fff0fff0fcf0fcfffffcfcfffffcfcffffffff00005500f0f0f0f0f0f3f0f30003000300030003f0f30000f0f30000fff0ffa0fff0ffa0ff00fe00ff00fe00
  | 2, 7 => 0xccccc888ccccc8880000000033223322f0f0f0f0f0f0e0e000000000f0fff0ff00fa00fa00fa00faffffffff0f0f0f00ffff0000ffff00ffffccaa88ffccaa88
  | 2, 8 => 0xffffffccffffffccfffffffffffffff000ff00aa00ff00aafffffffffcccfcccf000f000c000c0003333332233333322ffffffff010101010f1f0f1f0f1f0f1f
  | 2, 9 => 0x5500550055ffff0faa0faa0faa0faaf055f055f055f055ff00ff00ff00fa000000000000330033ffffffff000500050f0f0c0c0f0f0c0cabaaabaaabaaabaa
  | 2, 10 => 0xffeeffeeffee0000ffffffff00000f00000000000000ff00ffe0ffe0ffe0ffe0f0f0f0f0f0f0f0a0ffffffff00ff00ccfffff0f0fffff0f0f000e000f000e000
  | 2, 11 => 0xffffffff000000550fff0f000fff0f005555555555555500ffffffff00000505f0f0f0f3f0f0f0f300ff00cc00ff00cc00ff00f000ff00f0ffff0000ffff0f0f
  | 2, 12 => 0xaaaaaaaaaaaa0a0affffffff00001111fefefefefefe00000f0f0f0f0f0c0f0c00fc00fc00fc00fc000000000000ffaaf0f0f1f1f0f0f1f13333323233333232
  | 2, 13 => 0xf0f0f0f0f0e0f0e0afafafaf8c8c8c8c000000000000fafaffffffff11001100ffff00ffffff00ffa0a2a0a2a0a2a0a20e0e0e0e0e0e0e0ef0fff0fcf0fff0fc
  | 2, 14 => 0xfcfcfcfcfcfcccccfcfffcfffcfffcfff0a0e0a0f0a0e0a0aaaaafaaaaaaafaaff10ff10ff10ff10f000c000f000c000aaaaaaaaaaaaaaffaaaaaaaaaaaaafaf
  | 2, 15 => 0xfffff0fffffff0ffffffcfcfffffcfcf0f0f0f0c0f0f0f0c0000000000ff33ffaaaaaaaaababababccccccccccffccffff00ff55ff00ff550300030003000300
  | 3, 0 => 0xff03ff03ff03ff03fffffff0fffffff0ffffeeeeffffeeee00550055005500550505050505050505eeeeeeeeeeeeeeeeffff0fffffff0fff0101010101010101
  | 3, 1 => 0xfffff000fffff000faaafaaafaaafaaafffff0a0fffff0a00000550000005500fffffc00fffffc00ffeeffeeffeeffee0000303000003030fefefefefefefefe
  | 3, 2 => 0xfcfca8a8fcfca8a8ffffffffffffffaaababababababababffffaaaaffffaaaa1111111111111111fffffafafffffafaeeffeeffeeffeeff00000f0f00000f0f
  | 3, 3 => 0xfffffcccfffffcccffff00f0ffff00f0feeefeeefeeefeeefafafaaafafafaaaffffffffeeeeeeeeffffff0fffffff0fffff0055ffff0055f0f000f0f0f000f0
  | 3, 4 => 0xf0f0f0f0f0f0a0a0ffff0505ffff0505ffffffaaffffffaa0000505000005050ccfcccfcccfcccfcffffffffffffaaaaaabbaabbaabbaabb000000ff000000ff
  | 3, 5 => 0xaafaaafaaafaaafaefefefefefefefefff00ff00fc00fc00fffff0f0ffffc0c0feccfeccfeccfecc00000000303030300f0f5f5f0f0f5f5f0000555500005555
  | 3, 6 => 0xa0f0a0f0a0f0a0f0fffafffafffafffa0000000000005555fafffafffafffaffe0e0e0e0e0e0e0e0ff05ff05ff05ff05ffffafafffffafaf000000f0000000f0
  | 3, 7 => 0xffcfffcfffcfffcfc0f0c0f0c0f0c0f0fca8fca8fca8fca80000003300000033fff0fff0fcf0fcf0ffffe0e0ffffe0e0fffffefefffffefe1100110011001100
  | 3, 8 => 0xff00fc00ff00fc0000ff0fff00ff0ffffcfcfc00fcfcfc000000330000003300afffafffafffaffffcfcfcccfcfcfcccaaafaaafaaafaaafffafffafffafffaf
  | 3, 9 => 0xfcfcececfcfcececffff0033ffff00330050005000500050cccccfcfcccccfcfffffaaffffffaaffffffccffffffccffaaaaaaffaaaaaaffffff000fffff000f
  | 3, 10 => 0xccccddddccccddddfaeafaeafaeafaeafffffffffefefefe0000111100001111fff0fcf0fff0fcf00000005500000055fafafa00fafafa0003ff03ff03ff03ff
  | 3, 11 => 0xffffffffffffeeeefffffa00fffffa00e000e000e000e0000000000033003300ccddccddccddccddf000a000f000a00000000f0000000f000000000f0000000f
  | 3, 12 => 0xfffffffcfffffffcfeaafeaafeaafeaafafafafafafaaaaafffff0c0fffff0c01010101010101010fac8fac8fac8fac80500050005000500fffffffffffffafa
  | 3, 13 => 0xffaaf0a0ffaaf0a0fafaeaeafafaeaeafffffffffffcfffcffccf0c0ffccf0c0ffffffffffeeffee033303330333033300000fff00000fffcdcdcdcdcdcdcdcd
  | 3, 14 => 0xffffee00ffffee00f0f0f5f5f0f0f5f5fffefffefffefffefef0fef0fef0fef00030003000300030fffffffafffffffa0555055505550555ffaafaaaffaafaaa
  | 3, 15 => 0xff00ff0fff00ff0f00000505000005050005000500050005fcecfcecfcecfcecffff0303ffff0303fffffaaafffffaaa05ff05ff05ff05ffccccccffccccccff
  | 4, 0 => 0xffccfcccffccfcccffffffeeffffffeeffaaffaaffaaaaaafe00fe00fe00fe00ffaaeeaaffaaeeaaaaaaafafaaaaafaf0000030300000303ffffff00ffffcc00
  | 4, 1 => 0x11001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0b00801400c040040a4020070100940200701006400c0501001400c02004004
  | 5, 0, 0 => 0xc040300f09d42600c040940a500c070900408d40301c2100422500c070840403140301c040042050480707c1e0754030701b01001500c0704c1a0054120640701018505c030580b0314030381301015500c1404c0403141200c0204400500c070101003d4030380d0100c5
  | 5, 0, 1 => 0xc07004220b940301c2107801500c1c04c2a0c140301c2f0100c500c070100c0b94030380b0100c500c2d0102509d40304c040042c500c130101009d40801c040040f50ac0801c0404540301c1b0a801500c1b0100109d4120200701029500c070a0040054030042203c275
  | 5, 0, 2 => 0xc240100c09d4030ec130102550e80801c0404540301c390100c500c380100109d4030381301030500c13010010dd4030d80400400500c070d40103d41200c3401025500c070080103d40301c010880050480801c0204540301c040300050980302c020954030cc32010315
  | 5, 0, 3 => 0xc071100400540301c040182e500c130102510d42600c0501025500c0704c040194030cc1300422509803008250014030cc130100c500c07108040414120200701041500c0702c0410140301c040043f50480801c0404541200c0b0943e5098030f40b0954030f00b010255
  | 5, 0, 4 => 0xc1c0100100140301c2401049500c1c06c040c140301c040242e500c0702c2a00540302c0400427500c0e04c4809540308404004275048030943e00141200c0411c0a500c0704c0402541207c0b0101d500c130d40109d403038040040f500c24010251194031140b010015
  | 5, 0, 5 => 0xc5102c0400540301001000275020070104e0b94031401301025500c3602c0108944f07c0409427500c2102c040054030d80b0100c500c040042e09d40801c130104e50480302c0211d40301c4d01001500c0b128040054030cc040040f500c071300400541200c4b128255
  | 5, 0, 6 => 0x48030140411d4031640b01001500c070100116140301c0b010575048030102502940302c040042e504803008470014031581301001500c5502c0400543a00c040940a500c070105403d42b00c0b00825500c0e0900400540301c1314c0150480802c0209540301c04004525
  | 5, 0, 7 => 0x480801c1108940301c041382e50e80302c0209540301c040046050480317c2517940301c0b0101050ac030082500140304c04004465048080082500145d00c0b00825500c3c0782509d40301c040945c516c0704c4809540301c2401015500c210100116940305024010255
  | 5, 0, 8 => 0x1740300825001403038040300f50481f0781d09d4030381301023500c070b4040954031900b01001518c0801c0404540301c6201025500c04004000b940301c1b01001500c0b0100118540301c240103150480302c020954030700b00422500c1c02c040c14030700b0100c5
  | 5, 0, 9 => 0xc69010010b941200c0501025500c070e0040054031a0040042750480300825001403058040040050e8030140409540302c01088275048070101119d40301c0d01001500c130100119940302c0403027500c210042209d403084040302750e803008250014030700b010655
  | 5, 0, 10 => 0xc070100903d40301c0403052500c0702c350054030501301001500c071b80409540801c1301001504803010251b540301c041000f500c210780109d41200c6c02c25500c0e0340400540301c240106b500c07090040c14031a80b01001500c070100603d40301c4d0100c5
  | 5, 0, 11 => 0x48080101109d41200c6c09400500c070c83500540301c020042e500c070100c16140301c2101001500c0704c011cd403158130100c500c0b010011c940301c13008015048040940a1c540304c1e00427500c071c004031403038240100c500c0704c011bd40801c040042e5
  | 5, 0, 12 => 0xc0706c0108940301c1b0100c501c4f07c04095403070130a801500c07010010b94030380b0100150980801c0404540304c041002750480b008251c540304c0403046500c070904809540801c041380f500c0702c7500540302c0400474500c070a80103d41200c250880a5
  | 5, 0, 13 => 0xc3304c0400540301c7801001504805010251c540301c041380f500c070340403140304c0403066500c130a80109d4030900400427504802094001c541200c0b00811500c070e4040054030cc0b01001500c07010011dd4030cc130d401500c7604c0400540301c04004005
  | 5, 0, 14 => 0xc0b010011e940301c3c07825500c330c80400540301c320d431504803014250894031e40b010015
  | 6, 0, 0 => 0xe80301c130a830604803218040940060e80304c040c02760480301c210108562100301c130102560480304c040948360e80304c040302760480301c822042560e80301c240100c600c0704c0403080604803010250002761fc0304c040947e60980301c040947d60e803038240102560480301c040947c6048030587b1a0256
  | 6, 0, 1 => 0xc130108b0942760ac0301c250880f600c0704c040048a60480302c02094006048030841d08827600c07224040940f60480301c130943e6048210104709c71600c8801c1309422604807094220b8716048070841e0947160480321c0b010256098030f40704c25600c070f0130102560e80304c010882760480801c250880f6
  | 6, 0, 2 => 0x4803010251dc276048030140b0102560480302c0409494605c03038130100c60e8031581301025604808010250002e60e8031540b0102560480801c930102560e80304c0424827600c9101c130102562400301c1301047623c0301c240102562380301c0b0102562340304c040942760480b0104709c716230030380d010256
  | 6, 0, 3 => 0x2300305013010256048031280409400604803264040942762600704c040947160980301c040942e60ac03010250002e600c0704c040949762580301c040940f60980301c0b0100c62540301c130102560480301c250f82e6048070082503c71600c0720813010016098030380b010256048070942200071600c0704c48010926
  | 6, 0, 4 => 0x23003038130104760480301c132702560e8031640b0102560480301c9b0102560480302c470882760980301c0b0106b618c0801c040940f62680301c130102562301700c1602c2562300301c130101560980304c0408c27604803084470882760e80301c04094586048070841f0101d60e80302c040942e6048130101d09c716
  | 6, 0, 5 => 0xc07084040042760480301ca4010a360480304c020940060480301ca211c2262840301c130100160480301ca001025627c0301c1301025600c1602c040949d60980301c04094006048030580411c00600c0702c040049d604836010250007160e803084040945a600c072780b01025600c070942203c9d60480704c04044716
  | 6, 0, 6 => 0x4803084aa0102560e80304c4708827600c0702c0400427600c071c004094a96048070841f0104760480801c040440f60480304c1d088276048032a00b01025629c0301c040040f62600301c130942262980301c1301025600c0706c040949d60480301c040a40f60480312c0b010256048031a00411c2762940301c13010016
  | 6, 0, 7 => 0x2c00301c04094af600c4501c13010016048030d8250880060980328804094276048031a40411c2e60480301c13044226048032b80b01025604803084040940060480304c050102560480301cad0102560980702c0411c716230032b01301025600c0704c042ac9d604803084040945a60ac0301c040440f604807010110b8716
  | 6, 0, 8 => 0x480304c042d02760481901c040940f600c0704c04004b360480707c130101d62c80301c0b0102560e80301c040946060000301c0b0042250e80301c130d401629c030701b0102560482107c2508827600c0704c240100c6048030841e0742760e80304c040944660000301c0b0100c504803008250002e62c40301c0b010256
  | 6, 0, 9 => 0x301c6801001505c0301c131202562300301cbc0102562ec0301c240102560e80301c2101001600c0704c04094ba600cb904c0409427600c0704c04094b860480301c212dc256048070102503c6762300301c210102560480301c110882e60980301c39010256048032d8040942762d40301c130102560480801c04044256
  | 6, 0, 10 => 0x480801c13010476230030102503c2760480301c043100f630c0301cc20102560e8030700b094226048c101c13010256048030841e11c27600c07300040040f60480301cbf01025600c0702c0411c9d60980309004094276000030d80b0100150e80301c13010be60480302c042f425616c0301c040940f62300301c13010316
  | 6, 0, 11 => 0xe803010250002e60ac0301c1301047631c0301c130d401600c8801c040940f6048081a4040942e6098030d80b01047629c030701301001600c073180b010256048032b8130102560e80301c1b0102560480331413010bd60e8030100103c2760e80302c040946160480301c020440f60480707c130104760980301c70010236
  | 6, 0, 12 => 0x480304c1e0742760480801c0411c2e600c0704c4809480600c130100109c7462c80301c130102560e80301c210101d600c0733804094cd604803330040940f601c040940f1c4a960481700c1602c4760e80301c13010ab60980301c13010cb60ac031a4040942e63280704c040949d60480301c04094c963200301c040940f6
  | 6, 0, 13 => 0x4803010250002e60e80301c130d447604803010250b85a600cd301cbc0102560ac0301c0411c2e631c0301c0b01001609803038130100c62400301c0b0102560480334821010256048032a8040942e600c13224040942760e8031900b01025604803344d001025623c0333c0b010256048030587b0940f60481f04c25088276
  | 6, 0, 14 => 0x2580304c040942760480301c130101860480301cd9010256048033600b0102560e80301c040440f60480302cd70102560e80301c210104760482107c1e09427616c0704c040948060480301c25088d663540301c130102560e80301c13010d46048031a4130082560484502c0409471600c0704c4a01001600cd301c0b010256
  | 6, 0, 15 => 0x48030101d03c276048210102509c6760e80301c040042e6048031a4020942e62300301c2f0102560980302c040947a62300301c040942e62300301c0b0100c60ac0801c130102560480301c13008476230030380b010256048031a42101025600c073181301025618c0301c040940f60480304c1e11c2760480301c0b0101d6
  | 6, 1, 0 => 0xe80301c0d0102560e80304c040946660e8ca01c1301025600c3601c130100c6048bc0102509c7160980301c04094de60e8030842508827629c030701301047630c0301c0b0102563740301c1301025600c0704c043708060e8030104703c276048210102509c71600c130942209c9d630c0301cbc01025636c0301cda010256
  | 6, 1, 1 => 0x480301c041040f604803010bd0940060e80301c0400400600003038130100c50ac0801c040942e60480301c0211c2e62300301c0409400637c0301c040940f60e80301c1b01030600c3601c130042260e80302c25088276098031c00409427600c07084130100160480301c040440f60480b0102509c7160480301c21010476
  | 6, 1, 2 => 0x36c0301c0b01001600c130100103c27604803394040942760480304c04094e460e8031a0040942760480301c1e0940f6048030584b010256048e33881301025604807130040947163840301c13010256048030102508027600c5101c1301001629c0301c130a80160e8030580409400629c0304c040042760480304c04094e06
  | 6, 1, 3 => 0x480801c130082560480301c040940a600c073a81301025600c070c80b0100163a40301c1301025604803058860940f60480302c250882760481f04c1e09427600c0704c04094e860480301c1339c256048070102539871631c0301c32010016048032f0250882760e80301c380102560480312c040946160480308425088276
  | 6, 1, 4 => 0x480301cef0102563b80301c1301025604803344210102560480b128040947160ac0301c130082560480301c0411c7d600c0702c0411ca960480301c04094ed604803058040940062300301c1301030604807010253b07160e8031a4040942e60980301c1312025604803348040942e60e803038130100160480301c133ac256
  | 6, 1, 5 => 0x98072f004094716000120200701011500c1c04c04094f160e80301c0411c2e60480711c2203c71600c0702c0400400609807084040947162300301c390102560480301c040742e60480801c210102560480302c020102560480301025000616048130102509c6762300301c130106b60480301cf00102560e8031a80b010256
  | 6, 1, 6 => 0x2300309004094276048033d4040942760ac0301c0b0102560ac0301c020942e63d00301c13010256048f301c13010256048031a4040942e60481602c0411c7160480707c0b0102562300301c1301092616c0304c040942760480301c25088e660ac0301c210102560480801c0b0102560480301cf20940f60480801c020942e6
  | 6, 1, 7 => 0xac030102503c276000030700b0100150e8030841e0942760480301ca40942260e80301c0411c00600c8804c04094276048040942e09c716098040940f09c71636c0301c1301001600c070100103cf860481f0102503c276048080102503c2760e8030380d01025600c5501c130100160480304c043dcf660480301c25088ec6
  | 6, 1, 8 => 0x4803084040442760480301cff0102560483602c25088716048033f8130102560480301c2f0104760480301c043f4fc604803084043ec2760980301cfa0102560980301c13010f960482102c0409471600c0704c040042e604c04094271c4a960980301c13010dc60e80801c130102560480301c0411c2e600c0704c350949d6
  | 6, 1, 9 => 0xe8030cc130100160480308404104276048040940009c71600c07084040949d631c0301c32010476230030cc1301025600c5901c130100160e80301c130d43160e80301c1340c2260480801c040947d600c0704c040050260e80301c0b0d42560e80301cc20102560e803050130102564040301c040040f60480301c13400256
  | 6, 1, 10 => 0x480801c1301025604803420040940f60e80801c040942e623003038130100c641c0301c1301025604803094220b82760480302c04094206048034181301025600c0704c0400400600c0704c040c49d64140704c040949d600c0704c040045a60480301c0411c0060e803038130104760e80301d0401025600c072f0040949d6
  | 6, 1, 11 => 0x480301d04010256048032880411c27604803344040942e6048030942200027604803424040940060480301c04044e66048030f40b0102560480301cc20102560480301c0b00825600c040940f09c9d60e80301c130946f60e80301c0b010316048030840b09422600c1601c0b0100160480302c1e0942760480301c21008256
  | 6, 1, 12 => 0xe80304c1e0942760480301c0411c77609807010250b87160490b084040942760480707c040942e62600304c040942760480801c040942e60481700c0b0946160980801c040940f60e8032b0130102562980301c04094206048030082503c27629c030700b010256098034280b0102561740301c1300825600c3601c040040f6
  | 6, 1, 13 => 0x480343c130102561740301c020942e60e80301c130947362ec0301c130100160480304c040442760490e0840409427604803008040940060480304c043ec2760e80302c040947260e80301c130082562940304c040947460ac0301c040942e60980301c13434256098030840407427631c030cc1301001600c074300b010256
  | 6, 1, 14 => 0xc07070130103060e8030cc130104760480304c1e0942760000302c040042750980301c0b0111260ac0301c0409400600c07070130100c60980301c134442560e80301c210102560480301c21440256048030580b30025609807010250007160480304c0410427600003084040042750480801c04094006048033880b010256
  | 6, 1, 15 => 0xc074540b0100160980302c0411c2764500301c0b01025600c0704c0400461600c070c804094b3604803010110b82760480301c0409513600c070844f0102560480301c1300825600c0707013004226098030840411c2760e80301c320d42560e90501c130102560480b010250b87162300301c040040f60e80301c020942e6
  | 6, 2, 0 => 0x980301c020940f60480301ca00942260480301c040951762300301c13120256048032a0e50102560980301ca201047604803078250b827600c07120040940f60980301c130111662840301c130100c600c073481301001628403038130102560e80301c2a0940f6048210102516871600c07010250b89d600c070102503c806
  | 6, 2, 1 => 0x1740301c130102560490e04c040942760480304cf209427600c0702c042489d600c07011180940f600c6401c130100160481311c2209c71600c07010250009d60980704c041ac7160480302c250882e60980304c04074276048030840b0782560e80301c0b1d42560e80302c040947460490b04c040942760480301c020942e6
  | 6, 2, 2 => 0x982107c040942760481700c1609400600c0708404094a960e80301c0440c0f629c0301c1b01001600c130111a0942760000301c130a80150480301c020940060000301c2401001505c0301c040300f64640301c13010256098030d80409400600c6901c1301001604803084250885a631c0301c320d42560980301c13010116
  | 6, 2, 3 => 0xc0704c010889d62300301c0411c0f62300301ce501025600c0704c040c09d600c07278130942260980301c040442e600c0704d1c094a960480301c0501025631c0301c320103160480301c040951b61740301c040942e600c0704c040309d60980301c2401047600c0e04c040949d600c072f004094a960480302c020940f6
  | 6, 2, 4 => 0xe80301c0b00422600c0747c1301001600c0704c040302760e80301c0b0103060480301c040602060e803070130a82560e80301c040942e64780301c130102560e80301c0b0100c6048034740b010256048030102535827600c040940f09ca960e8030380b0102562c40704c040947160480302c0411c7a62300301c13010dc6
  | 6, 2, 5 => 0xe8031d8130102560e80301c6801001604804094000b87160e80301c040940060480302c040442e6048032b8130942260e80301c1b0942262340301c0b0102560e8034880b01025629c030701301030600c07484040952062400301c130104060480b0102518471600c0704c042489d600c0704c010882760480338804094006
  | 6, 2, 6 => 0x980301c0b0102360981f04c040942760e8030cc130d42560492601c040947d600c3604c0400427604807084040747160480301c2f0102564940301c130100c60e8030d80b0100160480301c4b010256230030d80b0102560480301c250f80f60e80301c0b01092600c07490130102560480301d2301025629c0301c24010256
  | 6, 2, 7 => 0x2680301c040940f60e8030cc1301031600c07010250b8a960e8030cc0b0102560980301c04094d660480304c040952960e80301c0409477600c6a01c1301001600c07070040040f604803094220002e6048030841e0945a631c0301c0409502600c0704c044a09d600c3304c040949d60480301d270940f600c0704c32010316
  | 6, 2, 8 => 0x980301c700104762300304c040042760e80304c044b02762300301c2401001600c0704c0422c25600d2b01c130102560e80301c3901025600d2a01c130102560e80301c0b010656048030580b17c256048031a40409420623ccf04c04094716048070101103c7160480301c21074226048070840411c71600c0704c470889d6
  | 6, 2, 9 => 0x48032080b1282560e803090040942760480411c0f09c716048030580b0952f62980301c040940f600c130102509c8060480301c0409477600c070900409480600c0701025000a9600c0713404094806048031b00704c2560e80301c130109260480301d2e3c8256048034b4040942760e80301c0b11c22634c0704c04094716
  | 6, 2, 10 => 0x48034c01301025600c0704c0b0100c60480301c110880f60480b0942209c7160480301c2111c2260480704c0407471631c0301c130100c60480301c9901025600c13120040942760e80301c6801047604803010253982760001200c040940a5048210942209c7162380301c040940f60e80304c2a0942760480301c0411c206
  | 6, 2, 11 => 0xe80301c78010256048680102509c71600c210f00409427630c0704c040947160480302c0409533600c072e40b01025600c0e04c04094a96048071313201025600c0704c0b0042260481601025000716048034c40b0102560980301c040300f631c0301c1300422604803010253b027609803038040940f60e8030d80b010476
  | 6, 2, 12 => 0x980301d3401025600c070100103c9d6098032f00409427600c0704c6801001604803010110002e605c0304c0403027605c0301c240100c600c07278040940f60480311c2203c27609803084040942760e8031e40b0102560980301c041ac0f604803084250f82760e80301c130112860e8030cc1301025636c0301c32010256
  | 6, 2, 13 => 0x48032b8133c82560480801c0411c0f62300304c0411c27630c0301c130942262300301c240104764d80301c130100c600c070100103c276048032a0040940f60e8030cc320102564d40301c1301025604869010250b871600c3604c0b010016048034240b0942260e80304c0440c2760e803038130100c60980302c04094276
  | 6, 2, 14 => 0x480301ca249c256098034dc040942762c40301c040940f6048030d8040940a600c0704c040047260ac0301c0411c0f60980301c04094e6623c0301c130100c6048070841f0942260480301c210781d604807010470b871623c0303813010256048032b8040940f604803314042f40f6098070104703c71600c0704c04004f16
  | 6, 2, 15 => 0x48031300b01025600c3c04c040942760480701047000716048030587b04c4764e80301c040947d60480308404214276048030585f0940060000301c010880f50e93901c130102560980301c04094ec600c0702c89010256048031a4250882e60e80302c040947a60000301c040300f5048034e00b01025601c13010471c4a96
  | 6, 3, 0 => 0x480801c043f42560983602c0409471600c0704c320042260480301c470882e60480301c2107847631c030cc3201025600c0704c3201030600c0704c040953c604803084040953b60001200c0b0082550480304c250f82760980301c4d01025600c0704c320100c6048210782509c716000030580b0100150980301ca4010256
  | 6, 3, 1 => 0x4807410040947160e80301c130682560480304d2709427600c0704c04005206230030700b01025600c0704c040953e600c070104703c9d604807308040947162580301c0b010256048031a4020940f60980301d3d0102560480302c040947a60480302c040945e60ac0704c040947160000301c1b0100154e80301c13010256
  | 6, 3, 2 => 0x480801c1309422600c0704c040047460ac0801c040940f60482107c040742760480301c0211c0f62380301c1301010600c1c04c0400427600c07010250b93c600c0702c250889d60480301c4708800609803010250b82760480301c040600f60480301c040954060480301c020942060480301c0b4fc2560e8030700b010016
  | 6, 3, 3 => 0x5040301c130102560480304c0421427623c0333c040940f600c3602c040949d60480328004094276048030d80411c00604803014040947a6098030102500027629c0301c0b0100160480301cc209422600c071a0040949d600c070a0040949d60ac0301c130942260e8030701b0102560ac07010250b8716098030840b010256
  | 6, 3, 4 => 0x2380304c040942760482107c0411c27600cd301c040940f6048070841f0782560480801c250882e6048130782509c71600c0702c040040f60480304c043dd4565100301d430102560980301c040945262940304c040042760480301c1309542631c0301c040040f62400301c040940f600c1601c68010016048031a4040442e6
  | 6, 3, 5 => 0x480301c040a47d60480301c040740f62300301c130102360980304c0403027604807084040946760980301c240100c618c0801c1301025600c07038130100160e80301c0409420609803038240102562ec0301c130100c65180301c130100160ac0301c250882e6048e3388040940f60480308404094f660480704c02094716
  | 6, 3, 6 => 0xe80301c130c42260ac0301c020940f60480301c130114860980301c700102560481f04c040742760980304c041ac27651c0301c130100c60480800c070101160e80301cbc09422604807008250b87162300301c040300f60e80301c210942260480801c020940f60e80301c13010dc623003038040940f60480708404094716
  | 6, 3, 7 => 0x2300302c040942760e8030942203c2765280301c130102560e8030840400427618c0801c040942e60001200c020940050480801c1301011604803084b709427623003084040942760492601c0409549600c130100109c9d616c0301c0b0102560480301c1301029630c0301c040940f600c9e04c040942760e8030700b010476
  | 6, 3, 8 => 0x1200c05010255048032fc040942760480301d4d0102560e8035301301025600c8801c0b0102560980301ca001025600ccf04c040954b60480301c2109422600c8801cbc01025604803010250007a604803010250005e60e80302c040042760ac0301c13010116098031581301025629c03070130942260e80301c28010256
  | 6, 3, 9 => 0x480301ca049c2564040301c04094f860000301c240100c509803084040945a60481901c130102562c40304c040942760480801c040442e60e80301c1b0a82560480301c040954e60e80306c04094276098130104709c71600c1c04c0b0100160481f04c0411c27601c0b010251c4a960980301c040945860980302c040942e6
  | 6, 3, 10 => 0x480301c250887d600c0704c040954f600c0704cc00100160e80304c040942c60480301c0411cd6600c070104703ca9600c070cc130100160000304c010882750e803084040742760480704c0409467600c070100103c2e6048030587b02c25600c070c8040040f60e80801c040940f60000304c040302750ac0301c040442e6
  | 6, 3, 11 => 0x48035500b0102560e80301d530102560480707c040940f60e80301c130a801604807010250b86760480801c040940f65480304c040942760480301c130081160e80301c2401001600c0704c040048060480304cb709427600c13128040042760495100c070101160480301cf50102562300301c4d010256048032a150010256
  | 6, 3, 12 => 0x2600301c0b0102560480304ccc01025600d5701c130102560980304c040944665580301c13010256494073380409471604803058040945e60e8030840411c2760e80301c250882e60e80301c210782562300301d3d01025600c5504c0409555600c0704c48010016048031140b01047600c130104709c9d604807010250b8716
  | 6, 3, 13 => 0x4807010250007160480301c0b010116098032b8130102560480301c020442e604803084040955a604803084040955960e95801c130102561740301c020940f600c0704c920889d6048030d8050102565100301cce0102560480301c210101160e80302c0411c27600c3602c04094a960480301c21010fb60480302c04074276
  | 6, 3, 14 => 0x2400304c040942760980301c13010be60e80304c0407427600c2104c04004276048030101103c276048030840411c2762300301c130110360e80301c350940f60480301c250882e6048031ec130946162380301c4201025600c7901c130100160e80301c020940f60480301d5b0102560e80301c250880060480301c21010416
  | 6, 3, 15 => 0xc1601c040040f6048030782503c2760e80301c130115d618c0301c130102560e80304c040943760e8030d8040940062300301c040945260e80301c1301011631c0301c3209422600cd304c0409427600c1302c040042765700301c130102560480302c0411c2760480301c0b07825600c0704d0d094a9631c0304c04004276
  | 6, 4, 0 => 0x23003038240102560980301c210101d60e80301c2401047600c0704c0411c8060480742c210102560480304c040742760e8030e0040942760e80301c130c02260480301c4c0104760480301c020940f60480301c040955e604807010251dc7160e80301c040c40f600c1c02c040949d609803010250002e60480301c25088006
  | 6, 4, 1 => 0x48030d8040940060480702c4708871618c0301c040942e600c0704c040047a60480301c130101160480301c043f4e660480743821010256048032b92e01025600c0704c480104760e80301c040442e629c03070040940f62300304c040302762300301c240100c60980704c0408c7160e80301c130a84760000301c130d4015
  | 6, 4, 2 => 0x48030580b1282560480301ca4010476098210102509c7160480301d61010256048030101d0b827604808084040942760480301c130956060480302c4a0104760480301c130104162300301c700102560000301c210100150e80301c132482260480301c0b3c825657c0301c13010256048032882508827637c0301c13010256
  | 6, 4, 3 => 0x230031581301025600c6901c040040f60480302c4a0946160483602c0411c7160480301c040442e60980301c040440f60980b0102509c716048030840b0101d600c0704c040956260980301c2101047600c0704c040055560481f02c0409427600c0704c240100160ac03084040942761740301c040940f6048071a00411c716
  | 6, 4, 4 => 0x480301c0404400600c130c80400427604803010470b82760980301c040956460e8030cc1309422600c07454040040f6098030104703c2760480301c1e0942e62300301c040945860492600c070101160480301c041042e6048030581321825605c030580704c0c6000030100103c2750e80301c040943f60480308404095636
  | 6, 4, 5 => 0x4803010470002760480301c043f569601cb904c04094716048035a00409427600c210102509c9d6048030d80b11c226098034240b010256048030840b01047600c130104709ca9600c1404c0409480623c0333c700102560e80301c0459c0f60980301c0d0102560980304c040946665980301c1301025600c0759413010256
  | 6, 4, 6 => 0x480b010251e87160ac0304c0409427600c3601c0b0100160496b04c040955a6098070841f0102560e80301c44010256048031ec2101025600c0704c04004f860481f04c0409427604803084020942762840301c240102560480804c0409427600c070109203c9d600c130100109c5a600c0b0102509c9d60480301c4c0116a6
  | 6, 4, 7 => 0xc0704c040956d60481f010250b827604808010250b827629c0304c040947260480301c04094d66230032a0130102560000301c040042e5048034100409427600c07484130100165b00301c130102560e8031140b0102562300304c040944664040301c13010016098031a4040942e60480302c040940a60480301cc0094206
  | 6, 4, 8 => 0xc07090040949d62300301c0b0100160e80301c010880f60480302c250887a60e80301c130117060000301c040040050e80301c040c00f60980301d6f01025604803420130102560e80301c040300f60e80304c350942760482107c0b0102560980301c0411c2e60e803038040940f600c070116e0940f60ac03010250b8276
  | 6, 4, 9 => 0x48035cc1301025600c1604c0400427600c0702c040948060980301c0411c0060e8032f0040942762300301c13010496048034241349c256048030580b5c82560e8030580b0100160e803084040942760480308510094276098030380d01025604803084040745a600c0704c2a0949d62300301c13010be60e80301c13011716
  | 6, 4, 10 => 0x480304c040940a6048031b0070940f60480301c130117460480302c0411c2e600c0702c480102560e80301c042480f60980801c130102560e80301c1b01001600c0702cda01001600c2113c040942760480304c020942760e80301c0b0a82562300301c1b0102560e80304c040c42760e80302c040942762340301c040940f6
  | 6, 4, 11 => 0xc0704c0440c9d600c075dc13010016048035d80b010256098030381301047604803424a00102560980301c0408c0f6048030840411c5a60480301d750102560e80301c4c01025629c03070130a82560980301cc201025609803050130102560e803070040940062380301c1301047600003038130100150480334021010256
  | 6, 4, 12 => 0xe8030cc040940f6048035e40b0102560e80301c0b0110360e80301c04094ec62580301c130942260480302c040957860481901c040942060480302c86010256098071c00409471605c0301c0b0100c64940301c240102560e80301c04094e660980801c040942e6048031ec040942e604803008250b827636c030700b010256
  | 6, 4, 13 => 0x480301c040945e62300301c0b010476048030588102c25604803010250000a60e80301c470880f600c0704cda0100160480708425088716098032b01301025600c210102509ca960480304d100942760e80301c4d01025604807010250807160e80302c4a0102560480301c4c01025600c07038130100c60480301d2d010256
  | 6, 4, 14 => 0x29c0301c130042260e80301c1b0104760ac0302c040942e60480301c825c825629c0301c130100c60480301c04094ec60980301c1300825629c030381301025604803010251f42760e8030580b0104760e80301d3d01025600c4f04c0409427600d1504c0400427600c0b0102509ca960480802c040942e6048072f025088716
  | 6, 4, 15 => 0x980301c210102560480301c210943e636c03070130102560980301c130117b60980301c135e825600c0704c040300f60e803010250b827600c070843c0102560480301ca4010256048250880f09c7162300301c0d010256000030cc130100152300304c0409466600c0704c044602560482107c040945a600c0728804094a96
  | 6, 5, 0 => 0xe803010250002760480304c0b0082560980301c1347025604803340040942e631c0301c2401025600c5502c040949d600c1604c0b0100160480301c040957d600c072e4040940f60980301c020942e600c130109209c9d60e8030d80b09422600c0704c040957c604803114040940060e8030840b01025600c0704c010880f6
  | 6, 5, 1 => 0xc072080b01001623003038130100164940333804094276048210101d09c7164e80301c040940f60480301c0b49c2560480302c04095456048030bc040942760480301cbc49c25604803010470002e60e80301c0409452600c070102503d3c604803010250b827600c0704c1b0100160480302c0411c6160e8031440b010256
  | 6, 5, 2 => 0xc0e04c040948060e80301c1314c2560480301d500102560480302c020942e631c030c80409427600c070700b010016048030840b01025600c0709004094a960ac070102503c716
  | 7, 0, 0 => 0x980304c0409427169c1200c07454040940070480301c1300804095c2600ccf04c040942770e8031a80704c04095c3a00c07070040940f70495100c0702c25089c1201c1312804094717048030d8d004c04095c1200c3602d820102570498100c0701025001c2600c13010f70942770480301c1301025601c0004803010250002760497f00c130102509dc125f80301c13010257
  | 7, 0, 1 => 0x2300301c1301025201c120580704c0411c7170480301c0b0104703dc1200d8701c130102570498600c0704c25089c126140301ce50102570495100c071a004095c1238c0304c0411c27700cc534c0704c04095c1200c134b8040942770980301c1301025335c1201c130102561071704803058071a00411dc125440301c040958370480301c210782509dc1200c3604c04094277
  | 7, 0, 2 => 0x2600c07010250b981200c0704c0409589729c3a00c0704c0411dc1200c07008040942e70481700c1601c0b095c7f0980304c040942770e8032200704c04095c1200c076200b0102570495100c07010fd095c1205c0301c0b0104770480301c820102503dc12544030d80b0102570996b00c130102509dc8c0e80304c04094277098030d80702c04095c8c0e80301c24010257
  | 7, 0, 3 => 0x498d00c072f004095cc70e80301c130942270480301c1301025631c1201c132f0040947170483601c13094221c5c1200c07010110940f70480301c1309422611c1262c0301c130102570e80301c130104703dc2600c13338040942770480708413010251c5c1200c0702c040958370480301c7b0102503dc1200d8a0580b0102570000301c1c04c040058125440324c04094277
  | 7, 0, 4 => 0x1200c072800409581200c130102509d5970480301c1301047641c1263c0301c04094007048c504c04094271c5c000980301c040940060480324c210102509dc1200c0702c043f42572301700c0704c04031c8f0980301c700102570e80301c1302c25089c3a00c07620130102570980301c131c004095c8c05c03038130102570480301d8e01025001cc300cc501c13010257
  | 7, 0, 5 => 0x8e00c0704c0409583a00c070102503c9d70480301c1339404095c3a00c0704c680102570001204c0411c271c581200c043f42503c2770499200c0702c04095c1200cc501c13010fd70001200c0b010250b983a00c0704c040958370480301c1301025081c1200c9302c04094277048130102503c271c5c1200c130102509d5a70480304d910102509dc8c0980301c0b010257
  | 7, 0, 6 => 0x2600c0e04c0409581201d1504c0411c717048030f40704c04095c0301c13010252752070e80301c13010fd095c0004803084040945a6098e300c0704c0411dc1200c0704cbc0942270980301c134b804095c3a00c3604c0b01025704803114070102503dc1200c0724ca2010257048031a4040940f0b9c1200c07084130942270480301c130782509dc1200c070102564c0f7
  | 7, 0, 7 => 0x301c9e04c0409583a00c0704c040947270001200c1311c2209d8265440301c930102570e80301c13010253c5c1201c0b010250007170480301c0411c0f0b9c1200c130942203c2770481700c0704c25185c126500301c21010257048e300c0701025359ca700c0707013010257098034280704c04095c1200cc504c250882770e80324c130102509dc3a00c070102503c277
  | 7, 0, 8 => 0x480304c4a0104709dc000e80301c0b0100160480301d9704c04095c002300301c0b0102560003a00c070942203d81200c0704cc00104770480301ce204c04095c12650030102503c2770480800c070102503dd960e80301c130102570492600c070104703dc1238d2601c040940f70000301c130100127581200c07340040940f70498d00c0704c04095c1200c0704c04654257
  | 7, 0, 9 => 0x480704c040942e1c5c2600c0724c0b0102570980704c040940f1c5c126680301c040940f70499900c0704c04095c120200704c040940f70000301c130100109d81200c1604c4a0942770480301c860102503dc1200c8202c040942770001200ca804c040958000e8030580b0102560480304d980102509dc263140704c040947172300301c1309004095c1200c1601c13300257
  | 7, 0, 10 => 0xb100c0704c0409581200cc501d040102570980301c130104709dc1201c13010f70947170001200cae04c040958000e80301c1b0102560480301c043f4250b9c000980704c0411c7160ac0301c130102503dc2600c07010fd0940f70e80301c130c825089c1200c2104c04074277048033140730804095c3a00c07608040940f70480301c0b09422001c8c66c0301c13010257
  | 7, 0, 11 => 0x480301c1309422681c000000301c130042250480704c04094001c5c12020070102503c2e70499f00c0702c04095c1201c13010251687170499e00c0704c04095c1238c03084040942770492600c07010fd095c3a00c0704c040952070480301d9d02c04095c126180301c040940f70480704caa010251c5c1200c130102509d6370480301d9c04c04095c125440304c0411c277
  | 7, 0, 12 => 0x4803084130104709dc1200c07128040940f704803058690102503dc000480302c040946160480301c13094220b9ca700c0704c040949d70480301c2104c1e095c120580702c040947170480301c13011a1095c3a00c0704c040947470ac0301c040940f0b9c1238c0302c040942770480304c040948a09dc3a00c1c04c04094277048030d80b01025001c1201c9304c25088717
  | 7, 0, 13 => 0x999400c070102503dc0000c0704c0411c9d604803208130102509dc120d8070102503c717231a200c0704c04095c1200c070102503d8470492600c0704c25089c3a00cc501cbc010257048030580701025081ca70e80301c0b01025700c0704c040940f275c1200c1302c0411c2770480301c133dc25089c0004803010250002e64942600c0704c0411dc033140704c040949d7
  | 7, 0, 14 => 0x480301d1504cc0095c3a00c0702c040940f70480301c132880411dc1200c0704c25088007048031a413010251e9c125440301c133c82570480301c1309422169ca50e80304c0409427704803058070104703dc1200c071a00409477731c3a00c070102503dc3a00c1601c680102570001200c070840407581200c1368c040942770499400c07010250b9c3a00cc501c0b010257
  | 7, 0, 15 => 0x480301c13010471e9c126500301c040940070480301d9d04c04095c1200c3604caa0102570480301c0b01025641c1200cc501c210102570496b00c0704c25089d460e80301c13010257049a500d0904c04095c1200c7b04c040942770480301c1301025691c8c0980301c130100c70003a00c0702c0411d88c09803038130102576500301c13010252a5c1200c0704c020940f7
  | 7, 1, 0 => 0x498500c070102503dc000480301c040440f60001202c04094271c58000480301c210104760480301cbc0102503dc1200c3601c250880f7048030d81301025001c1200d1d01c13010257048e300c0729004095c1200d76084040942770995100c0704c0411dc1200c3604c040945a70480301c210102503dc00048210102509c7160e80301c0e04c04095c1267c0301c13010257
  | 7, 1, 1 => 0x480704c04094611c5c0000cd301c13010256098e300c0702c04095c0000c0704c0b01001604803314040940f09dc120841f04c040942770481700c072f004095c1200c071a004094617000c700c0704c0400581200c360580b0102570009000c0704c0409581251c0301c680102570481700c0708404095c1200c0702c040940f70008f00ccf04c0409581200c070082503c2e7
  | 7, 1, 2 => 0x1200c0411c0f09d81201cd204c0409471700c0704c4801025275c1200c4504c040942770498f00c0763804095c1200c07288040942770480301c13010110b9c1200c6901c0411c0f72580301c13010256a1c3a00c07488130102570e80301c1369c04095c1201d1502c040947170480304c040959309dc126980301c130102576508d00c0704c04095c3a00c130102509c9d7
  | 7, 1, 3 => 0xe8030701302c04095c1200c070102503c7d704803085820102509dc002300301c130100c60480301d150104703dc0023003038130102560001200c0b0942209d800048034240b0102560480301c13010256a5c3a00c3601c130100170001200c210942209d8125452601c040940f70481700c040940f09dc2600c0704c0b010477230030d80704c04095c1200d8a01d04010257
  | 7, 1, 4 => 0x1201c2107c0409582600c0704c04095aa70e80301c040940f0b9c3a00c070c8040940f70480302c4a0102509dc121a40704c040947170498600c0728804095c1200cd004c040942770001200c680102509d80030c0301c130102560480301c0b30004095c1200c0b608040942770001200c07288250898124d80301c040940f7048030844a0102509dc000480305804094006
  | 7, 1, 5 => 0x2303a00c0704c04005c2600c076b4130102570495100c210102509dc000980702c0409471600c0724c9e04c04095c2600c070840409427704803300040940f09dc1200c07289820102572842600c0704c04095c1201d8e02c040947170480304c0411c27169c3a00c070cc130102570003a00c130942209d8266b00301c130102570480301dab04c04095c1200d7604c04094277
  | 7, 1, 6 => 0x48030d8d204c04095c3a00c13128040942770496b00c130104709dc1200cc501c040942e709803314070102503dc1238d6b04c040942770480724c040940f1c5c125440302c04094277048030d80702c0411dc3a00c0704cc00102570480301c040940f681c000000301c040040f50e80304d820102509dc1200c364540b0102570980301c0b0102509dc00048031a4040942e6
  | 7, 1, 7 => 0x480301c043dc2503dc0000c0704c3201001604803628072f004095c000480301c0411c2e60e80301c1312004095c000980301c0411c0f6048e300c0704d27095c1200c1601c130952f700cc501c13010252a5c1200c6901c130942270480301c040940f3f1c1200c076b8040940f70480301c13010474bdc8f0980301c1301047766c2601c13010251c5c3a00c0704c04094807
  | 7, 1, 8 => 0x49b100c0704c04095c1200cae24c130102570000301c13010472a581201c130942209c7170499400c13010f709dc1200c2102c040942770492601c1301025641c1200c0704c04095b070481700c070bc04095c1200c13011af0942770480301d8e02c25089c1200d8a01c0b0102570480301c1301025359c1205c0301c040942e700c0704c040940f2a5c126180304c04094277
  | 7, 1, 9 => 0x1200c070104700181200c361a4130102570480301c930942203dc1200d3101c130102570480301c040940003dc1200c070102503c5a7049a500c0702c04095c0301c13010920949d729c3a00c0704c040c1c3a00c3601c130104770498f00c0702c25089d250980301c0b010257048036c80704c04095c1200c072a8040940f7049a500c072f004095c1200cc501c04094007
  | 7, 1, 10 => 0xe8036280704c04095c000480801c13010256048174980704c04095c1200c4504c0b01025700c0704c040949d555c1200c366380b0102570e8031e40704c04095c1238c0301ca00102570980301cd004c04095c1201d8e04c04094717048030589302c04095c1205c0301c040940070001200c210782509d81200c0704c040953370480301c0b6cc04095c0000c0702c040949d6
  | 7, 1, 11 => 0x1200c073080409581200c07424130942270480301c810102503dc1200c07300040942e70480301c21010251e9c000ac0301c1301025604803058130104709dcc70e80304c040942770e80301c13010256d5c1263c030d80b0102570002600c3602c0409581200c076d0210102570999400c130102509dc3a00c2104c040942770483604c04094271c5c125ac0301c040940f7
  | 7, 1, 12 => 0x480301cbc010253b1c1205d6b01c130102570e803058070102503dc1200c0704d82010f772303a00c0704c0411dc265440301c0b0102570001200c074100409581200c07010bd0940f7048036d8072f004095c3a00c0704db30102570480301c0b010251e9cb00980301c040940f72300301c9304c04095c000481700c1602c2560e80304c0b0102509dc1200c0704c25089a87
  | 7, 1, 13 => 0x998600c0704c04095c1200c132f0040942770003a00c0704c3509581263c0301c13094227048030d8130942209dc1200c0704c04095b870480301cd104c25089c000ac0301c040942e604803084130102509dc1200c040940f09c7a70480301d8e04c25089c1200c13010256dc2770480304c0409427515ca700c0704c320102570001202007010250b981200db601c0b010257
  | 7, 1, 14 => 0x4803084040942e09dc000480304c1e0942760480301c4c04c04095c000e80301cbc010256098036ec0704c04095da200c0704c040949d7049ba00c0704c04095c000e80301c210102560e80301c1301092095c3a00db601c13010257049b900c0704c04095c3a00c0704c040947a7048034e00704c04095c1200c0704c043dd8470480304c0b0102509dc126140304c04094277
  | 7, 1, 15 => 0x983601c13010251c5c2600c0704c040958476883a00c0702c04095c1200c076d0130102570e80301c1301025555c1200c0704c04095bc70980301c0b010252a5c3a00c0704c2401025704803084043dc2509dc1201c130104703c7170001200c0704c0209581200c070102503c617000030580704c0400582600c0702d43010257048030d8d104c04095c1251c0301c040940f7
  | 7, 2, 0 => 0x48030840409427169c1201c1302c25088717000a700c1c04c0409581201d8804c040947170003a00c040940f09d81200d1504c0411c2770480302c043dc2509dc1205c03058071a02570480301c13010251e9c0301d2104c040949d70480301c13010254edc3a00c6901c040940f70480301c1301025399c1200c0728804095a072599400c0704c04095c1200c07348040940f7
  | 7, 2, 1 => 0x480301c0b17c04095c000480301c020942e60e80301d150102503dc1201c130102560c7170480302c040940009dc1200c0b0102509c5a70480304c0b12804095c1200cc504c043dc2770480304c046f82509dc3a00c0707013010017048e300c070942203dc124d80304c040942770480301dbd04c04095c8c00c07070130102570001200c070840409581200c0704c04094ec7
  | 7, 2, 2 => 0x480301ca401025681ca12300301c13010257048030581302c0411dc1201c13010fd0947170496b00c0b0102509dc2600c0704cbc0102570483604c0b010251c5c1200c6901c040940f70e80304c043dc2509dc1200c0704c470880f70980301c2104c04095c125ac03084040942770480704c68010251c5c1238c030580b0102570e80304c320102509dc1200c0729013010257
  | 7, 2, 3 => 0xe80301c13010253e1c1200c13010250b82770499400c07010fd03dc2600c130102503c2770499400c0739404095c1200dc001c040940f700c3601c1301025275c1200dbf01c040940f709803314130102509dc3a00c130102509c5a70489304c04094271c5c1201c040940f09c717048031141602c04095c000000304c040042750480301c0b010254bdc8f0980301c0b010257
  | 7, 2, 4 => 0x480301dc228804095c1200c3604c0b094227048030841302c04095d250980301c130106b70499400c0702c25089c125fc0301c210102570480301c13011c1095d9b0980301c040940f70480301c8202c0411dc000480301c040947d60e8030d80702c04095c0000c07454130100160002600c130104709d80000c0702c04094a960480301c9304c043f5c1200c0704c25089837
  | 7, 2, 5 => 0x480301c040940f6a1c1200c16084040942770480301d090102503dc126500301c680102570480301c1317c04095c1200c13010250002770003a00c07010250b981200c0704c04095c470e80301d2104c04095c00048070942203c7164043a00c0704c04095c1200c0702c0470c2570480304caa0102509dc1200c0704cfd0942272301700c070102503dc124980304c04094277
  | 7, 2, 6 => 0x480301dc504c04095c0000c0704c042489d60980301c0b01025001c1201d820102503c7170e80301c9e04c04095c8c00c0704c040949d7048030580b0102509dc12650030d80b010257048030d8072f004095c2600c0733c0b0102570499200c0704c25089c125f80301c040940f7000120580b010251c581200c3601c210102570480324c130942209dc1200c070942203c277
  | 7, 2, 7 => 0x48030d8040940f09dc1200c07344040940f70480301c040940f525c1200c13204040942772303a00c0702c04095c1200c1601ca2010257048032a01360804095c1200c07008040940f70003a00c070102500181200c07638040940f7048e300c0702c0411dc1200c074b80b0102570480301c1301025719c1200c0704c0411c8a70e80301c1c04c0411dc3a00c0704c040049d7
  | 7, 2, 8 => 0x480301c4c01025185c1200c454540b0102572600301c130102560dc3a00c1604c040942770980724c13010251c5c004940301cce0102560980301c1301025681c127200301c130102570480301dc704c04095c3a00c0704c040042770001200c070bc0409581251c0301ca20102572300301c130102509dc000480301c040942e6048030580713004095c1263c0301c040940f7
  | 7, 2, 9 => 0x3a00c0e04c040958127380301c130102570480301c1301025735c125fc0301c130102570480301c1373004095c2600c073380b0102570480304c4a01025169c1272c0301c13010257049ca00c130102509dc2600c0704c040942e704803114d204c04095c0031c0301c320102560e80301c0b36804095c1200c0704c047242570480301c8204c0411dc1200c0708404074277
  | 7, 2, 10 => 0x481601c68010251c5c123140702c040947170495100cae04c04095c000e80301c1300422604803058071ec13095c264980301c13010257048c501cbc010251c5c1200c0773c130102572312500c0704c04095c1238c0301ca209422704803058d004c04095c1200c071ec130104770480301c13011c3095c2600c0704c043dc2570001200c070102500181200c0717c04094007
  | 7, 2, 11 => 0x495100c1602c04095c1200d1502c040942770001200ca20102509d81200c1302c040942e70008d00c0704c040958000480702c0411c7160494700c130102509dc125440301c250880f70480301c210104709dc1200c0704c04095d0704803454210102509dc1200c0704ca00102570480702c040940f1c5c2600c0704c040940070e80301d7704c04095c2600c0704c040945a7
  | 7, 2, 12 => 0x98030d8070102503dc1200c07454a201025704803314072f025089c1200d5401c13010257048030841301025169c7f0980301c130102570e80301c1301047275c1200cc501c043f40f70001200c07010251dd81200cd204c040942770480301c040940f081c265ac0301c1301025700c0724c1301025275c000e80301c130109260498500ca804c04095c1200c0702c0411c277
  | 7, 2, 13 => 0xc3601c13010252a5c1200c0704c040742770480301c0b0942203dc1200c07620040940f70480301c0470c25001c3a00c07010fd0940f7048e300c130942209dc1205c0301c0411c0f70481700c0739404095c3a00c0704cda010257048033140702c25089c3a00c0724c0b0102570480301c1301025749c1200c3601c040942e7048031140704c0411dc1200c0774413010257
  | 7, 2, 14 => 0x480301c1301025565c000e8030cc130102560480301c680102503dc1200c3601c0409400729c3a00c0704c25089cbb0980301c130102570480301c9308404095c1200c6904c040942777542600c0704c04095c1200c0704c04095d4704803314071a004095c1200dd301c130102570001200c0702c4708983a00c0704c0411c2770e803454130102509dc1205c03058070940f7
  | 7, 2, 15 => 0x48070841f0102509dc8c00c0704c0b0102572318500c0704c04095c3a00c0704c250880f731c3a00c0704c04005c1200c3602c040940f70480302c04094000b9c000480301c680104760480301c1375c04095c1200d8e02c0409427731c8c00c0704c04095c1200c07758130102570002600c210102509d83a00cc501c130942270480301c1364404095c1200c363140b010257
  | 7, 3, 0 => 0x499200c070102503dc1200c1601cc00940f70480301c1301025765c126480301c133c82570480324c040940f09dc1200c073000411c0f70480301ce20102503dc3a00c1604c0b0102570481700c3602c04095c000e80301c1311c2262302600c070102503dc00048030d80b0104760e80301c1302c04005c1200c0704c04095d870498f00c0b0102509dc000980302c04094276
  | 7, 3, 1 => 0x4803424130102509dc3a00c072080b0102572303a00c0e04c04095c00048130942209c7162301700c130102509dc8c05c0301c24010257048070102503c2e1c5c1200c0702dda0102570495100c0702c0411dc0301c1c04c040949d70e80301c1306c04095c033148801c130102572300301c13010252a5c1200c0704c250899070002600c072880409599b0980304c04094277
  | 7, 3, 2 => 0x980301c1301025771c1200d8e04c040942775102600c0702c04095c1200c0704ddb0102570480304c0b01025185c1204c4a0102509c7170499400c0704cf2095c8c4d80301c130102570000301cb904c0409581201c13300040947170481360804094271c5c126180301c130104770480301c0b01025229c3a00c070700b0102570480304c04094276a1c8c0e80301c130100c7
  | 7, 3, 3 => 0x8c00c070102503d81200c0702ddd0102570980301d8e02c04095c3a00c0704c040948a7048030580704c4a095c1263c0304c040942772308f00c0704c04095c000980301c2401025604803344130102509dc1200c0704d980102570480301c250880f0b9c1200c0704c4a01047730c0301c1301025611c1200c13010250002e7098031a40704c04095c1200c0704d82010fd7
  | 7, 3, 4 => 0x480301c93010250b9c1200c0704dda0102570e80301c1302c0411dc2600c0724c040940f7049de00c0704c04095c1200c071ec0b01025731c3a00c0704c0411dc124980301c250880f70480301c1312825185c2663c0301c0b0102570483601c13010471c5c000e80301c040040f60001200c0b010251e982601c130102509c7170480301c2104c04075c1201c1f04c04094277
  | 7, 3, 5 => 0x482104c04094271c5c1238c0301cbc0102570480301c1301025785de00e80301c130102570498a01c13010251c5c12618033441301025700c0724c13010252a5c1200c1602c040940070e80301c130c804005c3a00c0720813010257048e300c0708404095c1200d8a01c6801025777c2600c0704c04095c8c00c0704c320102570480301d153002503dc1200c0704c04095637
  | 7, 3, 6 => 0xe80301c0b01025275c1238c030102503c2775102600c0704c04095c1200c07788130102570495100c130942209dc1200c3601c1311c2272300301ccf04c04095c1200c0724c040940070480301c130101103dc1204c0b0102509c7170980301c13010256a1c2600c07424130102570480301c2104c0411dc0000c0704c890102564942601c13010251c5c124980301c93010257
  | 7, 3, 7 => 0x4803084130942209dc002580301c13010256098030d8130102509dc2600c07344130102570480304c0411c0f09dc2600c07638130102572943a00c0704c04095c3a00c07084040942770480301c1368c04095ca10e80301c130102570495100c0734004095c1200c4501c0b01025700c0704c0409427275c12058070102503c7170480301c0b0102564dc1201c136cc04094717
  | 7, 3, 8 => 0x481700c1604c2509dc1200c3602c040947a70480304c0b0942209dc1201c13010251e871704803620130102509dc1200d0904c0b010257049a500c0704c25089c1238c0301c040947d70481700c130104709dc3a00cc501c040940f70480301d0460804095c1200c070101103c2e70e80301c0b0102509dc1200c0704c04095e370998f00c0704c04095ca70e80301c040940f7
  | 7, 3, 9 => 0x1201cbc010251c581200c130102560c2770480301d7608404095c1265003084040942770003a00c070104703d81200c1604c040940070001201c21010251c588c00c0704cce010257048030581301025169c0000c0704c250889d60e8031140704c04095c1200db60d80b010257049b601c13010251c5c1200c07308040958470480301c1301011095c3a00c0704c04095937
  | 7, 3, 10 => 0x494700c1602c04095c3a00c0704c320104770e80301c13010252cdc1201c2107c130102570480301c0b01047001cbb2300301c1301025700c0704d8201025275c1200c07670a20102570003a00c0702c250898000980301c700102560499400c0b0102509dc1200c072f0040942770493600c0704c0411dc1200c131a0040942770480301c210102509dc1200c0704ca2094227
  | 7, 3, 11 => 0xe80301c0b60804095c2601c1302c040947170480301c13094221e9c000480301c040942062302600c130102509dc8c0980301c24010257000120102503c271c581200c07208040940070480301c04044250b9c1200c07798130102570e80301de504c04095c0029c0301c13010016048030580b01025185c1200c13010fd0942770486901c040940f1c5c127900301c13010257
  | 7, 3, 12 => 0x48e300c070bc04095c1201d150102503c7170003a00c3602c0409588c51c0301c13010257048e300c07010250b9c000480301c210942260e8030580704c04005c0301c13010252a5aa70499200c130102509dc2638c0301c040940f70000301c130100103d81200db601c130942270e80301cd004c04095c000480301ce50102560003a00c071a00409581200c6904c040942e7
  | 7, 3, 13 => 0x1200c250880f09d8c70e80301c130d42570480301c2112804095c1200c6901c250880f729c3a00c1c04c04095c1279c0301c130102570480301c13010470b9c1200c070858201025704813010f7094271c5c2600c0704c0411c0f70498600c0702c04095ce300c0704c04094a970e80301cc00102503dc2601c13010251c4a970480301c1301047681c000480301cbc094226
  | 7, 3, 14 => 0x480301c1301047001c1200d820102503c2770480301c1301047169c1200c0702c04095ea70480301c0b010257a5c1200c075d81301025731c0301c1301025275c126c40301c040940f70480800c0704c04095c124980301c13010477048130102509c5a1c5c126780304c040942770480301c0b12804095c1238d2601c130102570480301c137a004095c1238c0301c04094007
  | 7, 3, 15 => 0x499a00c0704c04095c266500301c0b0102570480301c1321804095c1200c361a4040940f70483601c0b010251c5c125440301c2101025704803128040940f09dc1200c0702c040958477ac2600c0704c04095da20e80301c1309422704803084130782509dc0016c0301c130102560480301cbc01025611c3a00c130102509c74700c0704c0b01025275c2600c0704c04095837
  | 7, 4, 0 => 0x980301c13010fd095c125ac0301c13010477048e35ac0704c04095c1238c03288040942770008c00c130102509d82600c3604c0b01025723c2601c13010251c5c1200d7901c130102570008c00c070900409581200c133dc2508827700c0724cb904c04095c1200c1601c0b0104770495100c072f004095cc70e80301c130103170480301c13010255e1cc70e80301c0b010257
  | 7, 4, 1 => 0x480304c2508827169c000ac0301c040940f60980324c130102509dc1200c0704c810104770980301c040940f09dc1205c030581302c2570001200c210101d09d8120200301c040942e7000032200704c0409580004807010250b87160002601c040940f1c581200c07308130102570e80301c1312804095c000e80304c0400427600012020070102503d81205d2601c040940f7
  | 7, 4, 2 => 0x480301c2102c04095c0301c130102509ca970480301c13011af095c120200704c040942e70480301dee04c04095ded0980301c13010257048037b00704c04095c3a00c0704c040958470e80301d1504c04005c0001c13010251c4a960999200c0704c04095c1200c1601c132042570480301c1341004095c12544030102503c277048030d8070104703dc1200c07010250b8277
  | 7, 4, 3 => 0x480301c040940009dc1200cc52f004094277048037bc0704c04095c1200d8a01c040940f7048030586904c04095c1205c0301c8202c2570001201c04094001c5800048030587b04c25604803314210102509dc126140301c0b0102570ac0301c13010250b9c125ac0304c25088277048030d80702c25089ddf2300301c130102570e8030580704c0411dc126500301c13010f77
  | 7, 4, 4 => 0x481700c210102509dc12058130102509c7170480302c040940f09dc126940301c040940f70980733c13010251c5c00048030840411c276048030d8071a004095c1200c0704c04095ea7048030598e02c04095c000480301c250882e60001200c070841e0959250980301c040940f70480301c13010257a5c1200c161a004094277048033140b0102509dc1200c210102503c277
  | 7, 4, 5 => 0x29c3a00c130102509dc1200c07288040940f700c5501c1301025275c1200df001c130102570480301d82010250b9c1205c0302c040942770e80301c132f004095c1200c076cc040940f70000301c040940f27583a00c3601c13094227048033140728804095c000480302c0411c2764940301c13010252a5c3a00c07084130102570498f00c1602c04095c3a00c0704c042489d7
  | 7, 4, 6 => 0xe80304c040940f09dc1200cc501c04094e6700c0704c3201025275c1200c0702c04095f170001200c070082503d82638c0301ca20102570480301d1502c0411dc000480301ca20104760e803314130102509dc000480301c250880060480301c1301047185c1263c0301c930102570e8031440704c04095ca70e80301c130a82570480301cd124c04095c1251c0301c13010477
  | 7, 4, 7 => 0x480301c040940f1e9c1200c076080409400705c0301c1301025201cc70e80301c320102570003a00c130104709d81200c070102503ce670493600c0702c04095c1200c0704c04095b770001200c130101d09d81200c0704c040954570980304c04094271f9c002600301c1301025636c3a00c0702c04095c1200c07348130104770499200c074b804095c126500301c1349c257
  | 7, 4, 8 => 0x48037d40704c04095c1200c130102509d907048e300c0704c47089c1200c0704d2e0942270480301c13008250b9c1200c077d0130102570001200c0704c040458125440301c040942e7048036d8070102503dc3a00c070c80b0102570980704cce010251c5c265440301c040940f70480301c13010257cdc1200cc501c04094ec7049f200c0704c04095c1200c0708413010257
  | 7, 4, 9 => 0x480301c0b01025681c000000301c0b010015048031a40704c0411dc1200c0704cc00948a704803058d104c04095c126500301ca001025709803314072f004095c000482107c040942760480301df604c04095c1200c07758680102570480301ca201025359c1200c0702d720102570e80301d1504c0411dd5100c0704c04094a970001200c360102500181205c0301c8204c257
  | 7, 4, 10 => 0x491504c04094271c5c1200c0702c040942e70001200c07010110b981200c07084043dc2570980301c0b0102503dc127dc0301c1301025704807010fd0940f1c5c125452601c13010257098e300c130102509dc125440301c930942270e80301c0b01025001c125440301c04094007098033140702c04095c1200c8701c130102570480301c21010250b9c1201c9302c04094717
  | 7, 4, 11 => 0x492600c0702c04095c3a00c070102503cf87048030102503c2e09dc2600c070102503ca970480301c1301025251c1200c07084040945a70e8031540704c04095c1200c0704c040947d70480301c13010257c5c0301c1302c04094a970480301c0b010f7095c1200c0704c04095f970498f00c0702c0411dc1200c0704df80102570002600c0702c0411d81201c130104709c717
  | 7, 4, 12 => 0x2301700c0704c0411dc3a00c0704c040942e70480301c9302c25089c1201c130942203c71704803010f70940f09dc1200c0702c040945a70003a00c1c02c0409581200cc501c13010f770480301c13011be095c2600c0703813010257048c501c13094221c5c1200c1601d040102570480301c93010fd03dc1200c0702caa01025736c3a00c0704c04095da20e80301c040940f7
  | 7, 4, 13 => 0x4803010250000f09dc3a00c5901c130102570e80301c1301025409c1200c0704c47088277048030102503c27169c1200c13300040942770499200cae04c04095c3a00c0704c043dc2574043a00c070102503dc120581302c040947172301700c1601c13095c000480704c470887160480301c040940f5a5c1200c073f4250880f70496b00c0708404095c12498030102503c277
  | 7, 4, 14 => 0x48036d0210102509dc1201c8202c040947170002604c04094271c58125ac030102503c2770001207c130102509d83a00c0724c13094227048030d89302c04095c3a00c0704c04094007049a500c0728804095c3a00c0704c040945a70480301c8102c04095c030580704c040949d70e80301c132a804095c1200c0724c680102570980301c1301025641c125ac0301c0b010257
  | 7, 4, 15 => 0x48033140704d27095c127e80301c0b0102570499400cae04c04095c8f00c0704c04094a974940301c1333804095c1263c0301c13010477048030d8130104709dc1200c07344130104770480301c130bc04095c1200c072a0130102570e8030580702c04095c1200c070102503d2f723c2600c070102503dc12650032a0130102570480301c13010253f1c1200c0704dae010257
  | 7, 5, 0 => 0x31c3a00c3304c04095c12650030580b01025704803058072f004095c2600c070102503c2e704803628130102509dc1200c1601c210102570480301c1301025001c126500301c250880f70e8030d8070102503dc000480301c04094d660000301c040940f2a581205d6b04c040942770480304d82010f709dc127ec0301c130102570480301cae04c04095cc700c0704c32010257
  | 7, 5, 1 => 0x4803058040940f09dc1200c0704c04095fd70001200c4502c0409582600c0733c040940f7048033140728004095c1200c136cc040942770000304c04094272758bb0e80301c130102570480301c0b01025185c124980301c040942e70480301dfc2f004095c264980301c040940f70494700c0702c04095c126940304c040942774942600c130102509dc1201c1301025228717
  | 7, 5, 2 => 0x480301c13010bd095c1200c077081301025709a0000c0704c04095c1238c0301c0411c0f70480720813010251c5c1200c074b8040940f72c02600c0704c04095c1200dff01c130102570480301c13010257f9c2600c0704c040948070495100c0704c47089c1200c1328804094277048030d8070102503dc1200c07010250002e70003a00c210102509d81201c1302c0411c717
  | 7, 5, 3 => 0x49ca00c0704c04095c125ac0704c04095a070480301c1301202095c1200c0704c04096017048e300c0702c25089c2600c0704c040954b7048036d0130102509dc3a00c0707013094227048036d8d004c04095c8c0e80301c040940f70480301c13010251ddc1200c0b0102503c2e700c074541301025275c0000c3601c130100160003a00c0b0102509d81200c362080b010257
  | 7, 5, 4 => 0x48031a40702c04095c1200c0704c0b11c2270e80301cd204c04095c00048030840409427623c2600c0704c0408dc1200db604c040942770995100c130102509dc1200c0781013010257098030d80704c0411dc3a00c074540b0102570480301c0409400169c3a00c0704c040946170480304c04094271e9c127e80301c130102570480380c0704c04095c1200c130102509d3b7
  | 7, 5, 5 => 0x480301c13010fd60dc1201c0b0102509c71709803084130102509dc3a00c0704c89010257049e400c071a004095c1200c07454210102570e8038140704c04095c1238c030d80b0102570498100c0702c04095c1201c210102509c7170001200c0b0102509d82600c07338040940f72600301c9304c04095c1238c0301c680102570001200cbc0102509d81205c030580704c477
  | 7, 5, 6 => 0x484501c13010251c5c3a00c6901c13010257048030d81302c0411dc1201c130102564c7170001200c071300409581200c4501c680102570980304c0b0102509dc266940301c130102570480301dfc04c04095c12314070102503c7170008c00c0704c0400583a00c6401c130102570480301d152f004095c1200c0704c6801047723c0301ccf04c04095c1200c690102503c277
  | 7, 5, 7 => 0xe80301d8e02c04095ca70e80301c1b0102570001200c07010253998125440301d8e0102570480301c0411c0f09dc2600c0704ca201025704803454040940f09dc1200c1601c040942e70003a00c0704c2a09588c0980301c130104770003a00c070900409581200c450d80b0102570001201c0411c0f1c58128180301c1301025766c2600c0702c04095c0000c0704c04094806
  | 7, 5, 8 => 0x480301d0902c04095c000480301c04094ec60481700ca804c04095c1251c0301c2f0102570497f00c210102509dc12650034240b010257048033600704c04095c000480702c25088716049a500c0704d27095c1200c0704cd70102570480301c210942209dda20e80304c040942772301700c0702c04095c0000c0704c4801025604803058070bc04095c2600c130102509ca97
  | 7, 5, 9 => 0x48031a40704c04095c000480301ca4010256048030580701025001c1201c0b6080409471777c3a00c0704c04095c3a00c0704c250889d723c0301c1333804095c2600c0704c040947a70001200c0b1280409581200c130102509cf6704803314070942203dc3a00c0724c040940f72300301c0e04c04095c1200c0702c250882770480301c0b010256a1c1200c361ec13010257
  | 7, 5, 10 => 0x2600c072f00409581200e0701c130102570001700c0704c040318000483602c040947160480301c9301025641c3a00c0747c13010257048030580b0102503dc1200c36084040942770480301c680102509dc000480301c470880f60002600c07084040958126040301c13010257098036d80704c04095c1201cd004c0409471704803058c502c04095c00048071a004094716
  | 7, 5, 11 => 0x480301c9304cf2095c8c00cc501c130102570499400c0704c043f5ca70e80301c130100170480301ce560804095c2600c0704c240102570480301c1301025821c3a00c0704c250882770003a00c0704c0440d8a72300301c13010257048037000704c04095c1200c3602c040942770001200c1602c0411d8126940301ca001025704807300040940f1c5c1200dbf01c13010257
  | 7, 5, 12 => 0x480301cd004c25089c3a00c076381301025700c0704c04094a9771c1238c0301ca20104770008c00c0704c0411d83a00c0704c040040f70480304c0b010251e9c0004803010250b8276048030d80728804095c00098030102503c2762300301c130102503dc1200c6901c040942e7098031a4070102503dc1200c07608043f40f70480304c04094274bdc8f0980304c04094277
  | 7, 5, 13 => 0x125440301c0411c0f7049cb00c130102509dc12618030d80b0102570480301d15010250b9c00048030d80b0942260499400c130942209dc3a00c3604c040942770001200c2102c0409580000c130102509ca960980301c040940f2bdc1200c1601c04094777
  | 8, 0, 0 => 0x49865440301c130102580480301c1302c04094278000125440301c13094227049a56500301c130102580001201c1302c040947170480301c2104c040942780495100c0704c04094278048030d807454130102580001263c0301c130102570001200c3604c040942770001200c07344130102570480301c13128040942780001200c07638130102570480301c1360804094278048e300c0704c0b0102580001201c1360804094717
  | 8, 0, 1 => 0x480301c1302d820102580498500c0704d820102580001200c0704c040958370001205c030580704c2570001200c0704c0b0942270001200c07620130102570001205c0301c130104770002600c3601c130102570481700c0704c040940f80001200c0704c0411c0f70481700cc501c130102580495100c0704d82010258048030580724c13010258048e300c0704c04095a08048033140704c040940f80001238c0301c040940f7
  | 8, 0, 2 => 0x48030580b01025604803628c501c13010258000000480301c250880f60480301c13010f70942780480301d1524c130102580495100c0704c0b010258000126480301c130102570001200c9304c040942770001200c070102503c2770008c0980301c1301025700000048070102503c7160480301c13300040940f80001200c0704c043f42570001200c3604c0b010257000126500301c0b0102570001200c0704c68010257
  | 8, 0, 3 => 0x1200cc501cbc010257048036d8c501c13010258000125440301c040940f70002600c0724c13010257048031141601c13010258000000e80301c130100160496b00c0704c040942780001238c0301ca2010257000002300301c130102560480301d1504c040948a80494738c0301c13010258049365440301c13010258048e300c1601c130102580001200c07608040940f7049a500cc501c130102580480301c130102509c5a8
  | 8, 0, 4 => 0x48031140745413010258000000e80301c130104760003a00c0704c040940f70003a00cc501c13010257000a70e80301c13010257048e300c07454130102580499400c0704d2e0102580001205c0301c0b010257000000480301c0b010476048030580704c040942780499400c3601c13010258000120580704c040947170001200c0702c040940f70001238c0304c040942770001200c1601c680102570001200cc501c0b010257
  | 8, 0, 5 => 0x48030580704c0b0102580001200c0704cc00102570001200c1360804094277000124980301c040940f7000000480304c250882760499200c0724c130102580001200c070102503c2e70495100c1601c130102580480301d1504c040942780001201d1504c040947170002638c0301c130102570480301c9304c0409583800000048130102509c7160001200c0704c040959070480301d8824c130102580480301c1302c04094008
  | 8, 0, 6 => 0x1200c0704db30102570000000c0704c040949d60001200c1302c04094277000126940301c13010257001250980301c130102570001200c2104c040942770001200d8a01c130102570495100c07454130102580481700c3601c13010258000125440304c040942770001200c3601c130104770002600c0704c04094277048030d80704c040940f8000000980704c04094716048030d8c501c130102580001200c1312804094277
  | 8, 0, 7 => 0x498f00c0704c0b0102580002600c0704c0b01025700000048030102503c2760480301d8e04c0b0102580001200c6901c040940f70493600c0745413010258000000480301cbc010256000000480301c210102560001200db601c13010257000265440301c130102570495100c07344130102580001200c0704c040947a7000000e80301c0b0102560480301d1504c0b0102580001200c0704ca20102570001200c1601c040940f7
  | 8, 0, 8 => 0x1200c0704c040952f70008f0980301c130102570494700c1601c13010258000125ac0304c040942770001200c3601c0b0102570499400c0704c04094278048036d83601c130102580001200c130102509c5a7048030d80704c040947a80001200c13010f70942770481700c0724c130102580480301d8804d82010258001a20e80301c130102570002600c0704c04094a970001200c07454040940f70480301c9304c040940f8
  | 8, 0, 9 => 0x125440301c930102570008c0e80301c130102570001238c0301c130104770001200c0704d2e010257048e300c0704c040940f80001200c1604c040942770002600c0733c13010257048e300cc501c13010258000000480301c04094006049925440301c13010258000126500301c130942270003a00c3601c130102570000000c0704c04094a96000000480301c040942e6000000980301c040940f6048030580704c04094618
  | 8, 0, 10 => 0x3a00c0724c130102570481700c0704c040942780001200c0704c0411c2770001200d1504c04094277000000480704c0411c7160001200c07010fd0940f70480301c130102503c2780001200c0724c0b0102570001201c130102503c717048033140704c04094278000123140704c040947170499400c0704c0b010258048036d80724c13010258049856500301c130102580002600c0704cce0102570480301d1534813010258
  | 8, 0, 11 => 0x3a00c0707013010257000125440301c130104770495100c0704c040940f80495100cc501c130102580001200c072080b0102570495100c0704c04095908000000980304c04094276048e300c0704ca2010258048033140704c04095848000126500301c040940f70480301c13608040940f8049a538c0301c130102580001200c1604c0b010257000000480301c1311c2260001200c0704c250880f70001200cc501c13094227
  | 8, 0, 12 => 0x480702c040947160001200c07084040942770480301d8845413010258048036280704d820102580001200c071ec13010257048030d80724c130102580001200c07208130102570481700c0704c0b0102580498505c0301c130102580001200c0704c0b0104770480301c1302c040940f8048030580704c68010258048033140704c0b0102580001238c0301c0b0102570001200c0704c040948a7048033140704cbc010258
  | 8, 0, 13 => 0x1200c0734013010257000000480301c680102560492600c0704c040940f80001200c0702d82010257000000480301c0b0942260480301c130102503c2e80003a00c0704c040942770001205c0301c040940f7000000480301c0411c0f60001200c4501c130102570001200c0704c040959370003a00c0704c040949d70001200cc501c040940f70001200c0702c040942770493605c0301c130102580499400c1601c13010258
  | 8, 0, 14 => 0x1200c0704c04095847048030580704c040940f804803058c501c130102580001200c0704c4a0102570499400c0704c04095a880499400c0742413010258000126180301c13010257048031143601c13010258000125440301c0b0102570003a00c0704d820102570499400c0745413010258048e300c3601c130102580001200c07300040940f7000000e80301c1309422600000048030d80b010256000126500304c04094277
  | 8, 0, 15 => 0x1200c130102503c277048031a40704c040940f8048030d80704d820102580001200cc504c04094277000126140301c130102570498600c3601c130102580001200c0704cbc0102570001200c3601c130942270001200c07084130102570494705c0301c130102580003a00c0704c0b010257048030d80704c040942780001200c1601c13010477000c70e80301c13010257000266500301c13010257000120d80704c04094717
  | 8, 1, 0 => 0x1200c0704c04095a07000000000301c130100150480301c9334013010258048030d80704c0b010258048036281601c130102580003a00c0704c320102570001200c0702c04094007000124d80301c130102570495100c3601c13010258000000e80301c040940f60001200c07454130104770480301d1504c040940f80001205c0304c04094277048033140745413010258000000480304c0411c276048e300c0724c13010258
  | 8, 1, 1 => 0x1200c0704c81010257000125ac0301c130102570001200c1601c0b0102570001200c0724c130942270001200c0704c040940070001200c0704c040945a70001200c0704caa010257000124980301c130102570001200c0704c043dc257000000980301c130104760001200c0704c040942e70002600c0704c040940f7049926500301c130102580480301c9304c040942780002600cc501c130102570001201c9304c04094717
  | 8, 1, 2 => 0x498638c0301c130102580001238c0301c13094227000000e80304c040942760001200c07348130102570480301c13010fd0940f80001200c074540b010257000000480301ca20102560001200c0704c040946170480301c9304c0b0102580001251c0301c13010257048e300c0704c04094278000000480302c040942760000004803084040942760495100c0724c130102580003a00c1601c130102570001200c3601c040940f7
  | 8, 1, 3 => 0x1200c0704c04095a870001200c0742413010257000000480704c250887160008c05c0301c130102570019b0980301c130102570001200c0724c040940f70480301c8204c0b010258048030d81601c130102580001263c0301c0b010257000000980301c0b0102560001201c130102509c7170499400c0704c040940f80001200c076380b0102570001200c6901c13010257048e300c0704d820102580003a00c0745413010257
  | 8, 1, 4 => 0x1200c0704c25088277
  | 9, 0, 0 => 0x495100c0704c04095c1200c0704d820102570001200c0704c2508981200c0704c040942770001201c13010251c581238c0301c130102570480301c9304c04095c1200c3601c130102570003a00c0704c040958000480301c0b0102560481700c0704c04095c000480301c130104760480301c130102503dc1200cc501c130102570499400c0704c04095c000980301c13010256
  | 9, 0, 1 => 0x1200c07454130102570001200c130102509d81200c1601c130102570001200c070102503d81200c0704c0b010257
  | 10, 0, 0 => 0x480301c13010256
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80ffc07c07fc006ccdae8362036f8fffc7fc7ffc7a8096c054057c0fff20117ff881ba8096c054057c006ccdae836203607f003f83f803f
  | 0, 1 => 0xf00078078007f80ffc07c07fc0f80ffc07c07fc006ccdae83672b6f80ffc07c07fc00700038038003806ccdae8362036fff20117ff881b
  | 0, 2 => 0xfffb6d17ffdfdbf80ffc07c07fc006ccdae83672b6f80ffc07c07fc0ff0fff87f87ff8fffffff800202406ccdae83672b606ccdae80072a4
  | 0, 3 => 0xfff20117ff881ba8096c054057c006ccdae83672b6f80ffc07c02800ff0fff87f87ff8a8096c054057c0fff20117ff881b06ccdae83672b6
  | 0, 4 => 0x7f003f83f803ffffffffd4077e406ccdae83672b6ff0fff87f87ff806ccdae80072a457f693fabfa83fffffffffffffff00000000000000
  | 0, 5 => 0xff0ffd07f87fd800000000000000ffffffffffffff07f003f83f803ffffffff8002024a8096c054057c006fcdaf837f2b7f80ffc07c07fc0
  | 0, 6 => 0x7f003f83f803fff0fff87f87ff8a8096c054057c0f8fffc7fc7ffc7f80ffc07c07fc0ff0fff87f8283806ccdae83672b606ccdae83672b6
  | 0, 7 => 0xf0007807800757f693fabfa83ff80ffc07c07fc0ffffffffffa83ff80ffc057ff7dbffffffffffa83fff0fff87f87ff8ffffffffffffff
  | 0, 8 => 0xf9332517c98d4907f003f83f803fff0fff87f87ff8f80ffc07c07fc007f003f83fd7ffff0fff87c07fe0f9332517c98d4906ccdae83072b4
  | 0, 9 => 0xfffffffd4077e406ccdae8362036ff0fff87f87ff8ffffffffffffffffffffffffffffaff96ffd7fd7ff06ccdae83672b6a8096c054057c0
  | 0, 10 => 0x6ccdae80072a4f80ffc07c07fc0f80ffc07c07fc006ccdae8002024a8096c054057c000f00078078007f80ffc07c07fc0f80ffc07c02800
  | 0, 11 => 0xaff96ffd7fd7ff00000000000000fffffffd4077e400f0007807d7c7fff20117ff881b07000380380038ff0fff87f87ff800f00078078007
  | 0, 12 => 0xdfee80077e407f003f83f803f06ccdae83672b6ff0fff87f82838ffffffffffa83fff0fff87f8283807f003f83f803f00f00078078007
  | 0, 13 => 0x57f693fabfa83fff0fff8547f7e307000380380038f80b6c07c05fc006ccdae83072b4ff0fff87f87ff8f8fffc7fc7ffc7f80ffc07c07fc0
  | 0, 14 => 0x7f003f83f803ff80ffc07c07fc0a8096c054057c007f003f83f803f57f693fabfa83f07f003f83fd7ff000dfee80077e4ff0fff87c07fe0
  | 0, 15 => 0xfffffffd7ff7ff07f003f800002400f0001007800300c00068060006f80b6c07c05fc000f00078078007f80ffc07c02800ff0fff87f87ff8
  | 1, 0 => 0xff0edb87f87ab8a8096c054057c006ccdae83672b6ffffffffffffff07f003f83f803ff80ffc07c07fc0ff0b6d07f85fd800000000000000
  | 1, 1 => 0xffffffffc07fe4ffffffffc07fe4fffedbfd4072a4ffffffffffffff07fcdbf83fa03f00f00078078007aecdfeed762036fecffeeff62836
  | 1, 2 => 0x2bf881bfffffff8002564ffffffffffa83f07f127f83f857fffcfffeffe7ffe06ccdae83677f6fecffeeff67ff6fffffffff87ffc
  | 1, 3 => 0xfffffffd49f7edffcfffeffe283e000000000057c0a8096c054057c0ff0ffd07f87fd8ffffffffc02824fffffffffffffffffffff801a025
  | 1, 4 => 0xfffffffffffffffffffff8002024ffffffffffa83fff0fffeff87ffc060cdae83072b4ff0ffd07f87fd8ffffffffffffffff0fff87f87ff8
  | 1, 5 => 0xf00078000004f80ffc07c07fc0f80ffeefc07fe4f80ffc07c07fc006ccdae83677f6a80dfc054077c000000002bf881bf80ffc07c07fc0
  | 1, 6 => 0xa8096c054057c0ffcfffeffe7ffeffffffffffffff07fcdbf83ff2bf00000000000000fffffff809a02dfffffffa89a82dfffffffd47f7e7
  | 1, 7 => 0xf80ffc07c07fc0f9332517c98d49000cd800007280fe0ffe87f07ff0ffffffffffffff00000002be081affcfffed4077e400000000078003
  | 1, 8 => 0xfffffffffffffffecffeeff62836fecffeeff67ff606fcdaf837f2b7fffffff809a02dff3fff97f9fff9fff20117ff881ba8f96c7d47d7c7
  | 1, 9 => 0xf80ffc054077c0ff0fff854077e000000000078003a80dfc054077c0f9332517c80d48fff20117ffdfdb00f002f8078027fffffff807a027
  | 1, 10 => 0xa8f96c7d47d7c700f002f8078027ffffffffffa83ff9332517c98d49fecffeed4077e4f80ffc07c07fc0f80ffc07c07fc0f80ffc07c07fc0
  | 1, 11 => 0xfffffffd4077e400f000783f801ffffffffd4077e406ccdae83672b6fffffffffffffff80ffc07c02800ff3fff97f9fff9ff0ffd07f87fd8
  | 1, 12 => 0xa8096c054057c000c00068060006ff0fff87f87ff807f003f83f803ffffffd17ffffdbf8020007c00800fffffffa88282c07f003f83f803f
  | 1, 13 => 0xff0fff87f87ff8fffffff800256400f0007807800701f001780f800fa8096c054057c0ffcfffeffe7ffefffffff809a02d0030001001d7c1
  | 1, 14 => 0x7fcdbf83ff2bf06c002e8360036fffffd17ffffdbfffffffd41f7e5fff20117ff881ba8096c054057c000000000000000f80ffc07c07fc0
  | 1, 15 => 0xf80ffc07c07fc0f80ffe87c07fe006fcdaf837f2b700f0007807800706ccdae83672b6ff0ffd07f87fd806ccdae83ff2bf00f00078078007
  | 2, 0 => 0xfffffff808202cf80ffc07c07fc0fff20117ffdfdbfe0ffe87f07ff0f9332517c9880900f0007807d7c7ffffffffffa83fa8096c054057c0
  | 2, 1 => 0xf80ffc07c07fc0fff20117ff881ba8096c07c05fc0fecffeed4077e4fff20117ff881bff0fff87c07fe0f80ed807c07a80f80b6c07c05fc0
  | 2, 2 => 0xf00078078007f9332517c00d40ff0fff87f87ff8ffffffffc07fe400f0007807800706ccdae80072a4a8096c0547d7c3a8096c054057c0
  | 2, 3 => 0xff0fff87f82838fffffff8002024ff0fff87f87ff8a8096c07f85fd800f0007807800707fcdbf80072a4fffffff800202406fcdaf837a037
  | 2, 4 => 0xa8096c054057c0fff2017fff881ffffffffff87ffcffcfffeffe7ffeff0fff87f87ff8f80ffc07c07a80ff0fff87f87ff8000000000057c0
  | 2, 5 => 0x492e8002024ff0edb87f87ab8fecffeeff67ff606ccdae8362036fecffeeff67ff6ffcfffeffe283e07f003f83f803f06ccdae83677f6
  | 2, 6 => 0xfffffffff87ffcffffff97fffffbfffffff8002564ff0fff87fffffb00f00078078007fff20117ff881bff0fff87f87ff8f80ffc07c07fc0
  | 2, 7 => 0xa8096c054057c000000002b60812ff0fff87f87ff800000007ffdfdb07c003e83e003efffffff807a027fff20117ff881bf80ed807c07a80
  | 2, 8 => 0xfffffd17ffffdbffffffffffffff07f003f83f803fffffffffc07fe4f80ffc054077c057f693fabfa83ffffffff801a02501f001780f800f
  | 2, 9 => 0x130011009d7c906c002e8360036f93ffd17c9ffc9f80ffc07c07fc0000000003f801bfffffff801a02500f0001007800306ccdae83672b6
  | 2, 10 => 0xfecffeeff62836fffffff8002024000000000057c0fe0ffe87f07ff0ff0fff87f87ff8fffffff83fa03fffffff97fffffbf80ffc07c07fc0
  | 2, 11 => 0xfffffff800202407f001103f801bf9332517c98d49fffffff8002024ff0fffeff87ffc07f001103f801b07f003903f803bfff20117ff881b
  | 2, 12 => 0x6ccdae8362036fffffff8002024ffcfffeffe283e00f0007800000407000380380038000000000057c0ff0fff87f87ff857f693fabfa83f
  | 2, 13 => 0xff0fff87f07ff006fcdaf80072a4000000000057c0fffffffa802824fff203ffff883f06ccdae83672b600c00068060006ffffff97fffffb
  | 2, 14 => 0xff0fff87f87ff8fffffffffffffffe0ffe87f07ff006ccdae83672b6f90ffd07c87fc8f80b6c07c05fc006ccdae83672b606ccdae83672b6
  | 2, 15 => 0xfffffffffffffffffb6d7fffdfdf00f00010078003000000003f801b06ccdae837f2b7a8096c057fd7dbf80ffc07c07fc000000000000000
  | 3, 0 => 0xf8fffc7fc7ffc7ffffff97fffffbffffffffffffff0130011009800900300010018001aecdfeed7677f6fff203ffff883f00300010018001
  | 3, 1 => 0xfffffd17ffffdbfecffeeff67ff6ffffff97fffffb00012400000540fffffd17ffffdbfecffeeff67ff600049280002020ffcfffeffe7ffe
  | 3, 2 => 0xff0edb87f87ab8ffffffffffffff06fcdaf837f2b7fffedbfffffabf51320112898809ffffffffffffffaffdfffd7ff7ff00000068000004
  | 3, 3 => 0xfffffd17ffffdbfff20397ff883bfecffeeff67ff6ffcfffeffe7ffefffffffd7677f6fffffd7fffffdffff20117ff881bff020387f80838
  | 3, 4 => 0xff0fff87f87ab8fff20117ff881bffffffffffffff00012400000540af096f857857f8fffffffffffabf07fcdbf83ff2bf000002e8000024
  | 3, 5 => 0x7ccdbe83e72beaefdfefd77f7f7f80ffc07c07fc0ffffff97fffffbf80ffc07c07fc000000002b8081800f1247807854700012400000540
  | 3, 6 => 0x70cdb803872b8ffcfffeffe7ffe00000000000540ffffffffffffffae0dfe857077f0f83ffc17c1ffc1fffedbfffffabf00000280000020
  | 3, 7 => 0xf8fffc7fc7ffc7af096f857857f8fe0ffe87f07ff0000002e8000024ff0fff87f87ff8ffffff97fffffbffffffffffffff50020002800800
  | 3, 8 => 0xf80ffc07c07fc007f003f83f803fff0ffd07f87fd80004900000200007fcdbf83ff2bfff0ffd07f87fd806fcdaf837f2b7fefffefff7fff7
  | 3, 9 => 0xff0fff87f87ff8fff203ffff883f01000100080008a8096c6d4057c4fffedbfffffabffffb6fffffdfff06ccdae83672b6fff2017fff881f
  | 3, 10 => 0xa8096c054057c0fecffeeff67ff6fffffffffe7ffe00000000000000ff0fff87f87ff800000000000000ffcffd07fe7fda07f003f83f803f
  | 3, 11 => 0xfffffffffffffffffffd17ffffdba80dfc054077c000000002800800a9396d1549d7c9f80ed807c07a800000000000000000000068000004
  | 3, 12 => 0xffffff97fffffbfecffeeff67ff6ffcfffeffe7abefffffd17ffffdb51020102880808f80ffc07c07fc000000000000000ffffffffffffff
  | 3, 13 => 0xfecffe87f67ff2ffcfffeffe7ffefffffffff87ffcf80ffc07c07fc0fffffffff67ff607f003f83f803f000002e8000024a8396c1541d7c1
  | 3, 14 => 0xfffffd17ffffdbff0fff87f87ff8ffcfffeffe7ffeff0fff87f87ff807000380380038ffffffffffffff01300110098009fecffeeff67ff6
  | 3, 15 => 0xf80ffc6fc07fc40000000000000000300010018001fe0ffe87f07ff0fff2017fff881fffffffffffffff07f003f83f803fa8096eed4057e4
  | 4, 0 => 0xf80ffc07c07fc0fffffffffffffffecffeeff67ab6f80ffc07c07fc0fecffeeff67ff606ccdae83672b600000068000004fffffd17ffffdb
  | 4, 1 => 0x1300110098009
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4aff047a57f00f6ec7a67b74000c45f803e22fc07ab586e255ac3c0fffc0007ffc000bbf87e65dfc3c0c6cc5a663640003bf07ff9df83ff
  | 0, 1 => 0x30f07079878307f4aff047a54300c40f8006204000c6cc5a66364280c40f8006207c003ba07fc1dd03f8f6ec7a67b74300fffc7047ffc300
  | 0, 2 => 0xfffc6e27ffc3c0fffffe67ffffc0c6cc5a66367280f4aff047a57f3fcf0f8f86787cf8fffffff8000000f6ec7a67b773b6c6cc5a66244200
  | 0, 3 => 0xcf5c00067ac0008b580e245ac0c0c64c0a263270b6f4aff047a54000cf0f8f86787c00ab586e255ac3c7fffc7067ffc300f6fc7a67b7f3b6
  | 0, 4 => 0xb500fb85a80fffffffffd5ac3c0c6cc5a663672b6cf0f8f867840c0c6cc5a6636728054a791daa53c3fcf5f8fbe7afcff30f07061878300
  | 0, 5 => 0xcf0f8e06787cc030a07041850300cf5f8fbe7ac0c00b500fb85a83fffffffff9850300ab586e255ac300f6fc7a67b7f3b6c40f8006207cf8
  | 0, 6 => 0xb500fb85a80f8ffafffc7fd7ff8ab586e255ac0c0c40f801e207c07f4aff047a57c00cf0f8f86784000c6cc5a663670b0c6cc5a66367200
  | 0, 7 => 0x30f070798783ff4407819a203c3ffffc7e67fff3c0cf5f8fbe7ac000f4aff04500433fffffffffffc000cf0f8f86787cc0cf5f8fbe7afcf8
  | 0, 8 => 0x3933a599c98d490b500fb85a80c0ffffffe7fffff8cf0f8e067840c00b500fb85abf00cf0f8f8620400009138598488c49c6cc5a66304080
  | 0, 9 => 0xcf5f8fbc5ac0c0c6cc5a66364200cf0f8f86787cffcf0f8f9e787cffc40f819e207c3fab586fbd5ac3ffc6cc5a663672b0ab586e255affff
  | 0, 10 => 0xc6cc5a66204000f4aff047a57f00f4aff047a57fffc6cc5a66244200ab586e255ac3ff30f0707987bf3ffffffe67ffc3c0f4aff047a540ff
  | 0, 11 => 0xbbf87ffddfc3ff3bf07e61df83c0fffffffddfc3c030f0707987bcf8fffc0007fffc3f0b000f805800f8ffafffc7fd7f0030f07079878300
  | 0, 12 => 0x38fb8003cff0b500fb85abcffc6cc5a66367000ffafffc7fd4000ffffffffffc300cf0f8f867843070000019800003f30f07079878300
  | 0, 13 => 0x54a791daa53c38cf0f8f84dd40c73bf07fe1df83f8fffc7e67ffc3c0c6cc5a663272b0ffafffc7fd7cf8f4fff07fa7ff07cf0f8e06787cc0
  | 0, 14 => 0x30f071f987833ff4aff047a57f07ab586e255ac0000b500fb85a800054a791daa53c000b500fb85abfff0003fff8003fffcf0f8f86787cc0
  | 0, 15 => 0xfffffffd5ac3ff0b500fb85a80c030f0704187830030f07061878306f4ac6007a5430000500038028007fffffe67ffc000cf0f8f86787cff
  | 1, 0 => 0xffac5a47fd72b0b0a87045854300c64c4a263272b6fffffa67ffc3800b500fa05a80feef5fee277affc0cf0c0e067840c000000000003c3f
  | 1, 1 => 0xffffffffffffc0ffffffffa54300fffc5a655ac280ffffffffffc3c0cfdc5ffe7ec00010a01058850007efdc7e677ec000f6effa67b74000
  | 1, 2 => 0x2a53036fffffff8000d49ffffffffffc0490b53afb85a8dffcfcfdfe67e7efec6cc5a66367ffffffffe67ffc3c0fffffffe7840c0
  | 1, 3 => 0xfffffffd5ac3c9cfcfdfe67e400000000000003fffab586e3d5ac3c1cf0c0006787000ffffffffa54300cf5f8fa67afcfefffffff9818101
  | 1, 4 => 0xffffffffffff00fffffff9878300ffffffffffc0ffcf0f8fbe787cffc60c0a263070b6cf0f8006787c00ffffffffffffc0cf0f8a06787cb0
  | 1, 5 => 0x30f07079028300f4afd047a57e00c40f8fbe207cfff4aff047a57300c6cc5a66367efee48c704724730000000002a53c3ff4ac7047a57300
  | 1, 6 => 0x8b584e245ac2c0cf5f8fa67afcfeffffdfe7ffc2c0cfdc5e667ef2f600000000000307fffffff9c98149fffffff8810c09fffffffddfc3c7
  | 1, 7 => 0xcf5f8e267afcc03933a599c98140f4ac7047a57300c60f8a06307cb0fffffffffffff800000002243c3ecfcfdfe45a42c00000000187bf3f
  | 1, 8 => 0xfffffffffffcf8c6cfda66364000f6effa67b77fb6f6fc7a67b7f3b6fffffff8488049cf1f8f9e78fcf9fffc2007ffc100bbf87e7ddfc3c7
  | 1, 9 => 0xf4aff045004300cf0f8f845840c000000000850007f4ac7047a573003933a599488d48fffc0007ffff0030f071f987833ffffffff9878300
  | 1, 10 => 0xab586e3d5ac3c730f07ff98783ffffffffffffc1013933a599c98c48f6effa65124380e40fe007207f00f4af8007a57c00c48fd046247e00
  | 1, 11 => 0xfffffffd85430030f0707987833ffffffffd5acfc9c6cc5a66367ebffffffffffffc00c40f8006204000cf0f8f9e787cf9ffaffe47fd7fc0
  | 1, 12 => 0xbb786e25dbc3c030e07061870306cf0c0e067870f00b538fb85a8cfffffff047ffff00f4ac7047a54300fffffff8000c080b500e205a80f6
  | 1, 13 => 0xcf0f8f9e787cf9fffffff8000c4830f075f987834f39f075f9cf834fab587e655ac3c0efdfffe77ec3c0fffffff80000093030201981bfff
  | 1, 14 => 0xcfdc5ffe7ef2ff0b500e205a80f6cf5f80067afc00fffffffddbc3c1fffc1047ffc000ab584e255ac2c0000000000000ffc40f8586207c48
  | 1, 15 => 0xcf0c0e067870c0f4aff1c7a57f38f6fc7a7fb7f3b730f05061878206c6cc0a263670b6cf0f8006784000c6cc5a663672bf30f07079878000
  | 2, 0 => 0xfffffff8480048f4aff05fa57f01fffc0007fffcf8cf0f8e06787cf03933a599c9800030f0707987bfffffffffffffc307ab586fbd5ac3c9
  | 2, 1 => 0xf4aff1dfa57f09cfdc00067ec000ab586e27ffffc0c6cfda64124280ef5c00077ac000ffafffc7fd7fc0f4ac5047a57200f4ac7047a54300
  | 2, 2 => 0x30f070618783063933a599c98d40ef5fefa77afff8fffffffe20400030f3f1f9878f0fc6cc5a66327280ab586e25dfc3c7ab580e255ac0c0
  | 2, 3 => 0xef5fefa77ac000fffffff8850000ffafdfc7fd7ef8ab586e277afff830f07061878306cfdc5ffc5ac2c0fffffff9810100f6fc7a7fb7c000
  | 2, 4 => 0xab586a255ac380fffc707fffc307ffffffff7afff8cfcfdfe67e42c0cf0f8e06787cf0f4aff047a57200cf0f8f86787fff00000000003cf8
  | 2, 5 => 0x391d8003c3fcf0c0a067870b0c64f8a26327cb6c6cc5a663640b6f6effa67b74380ffefffe7ff40000b502fb85a81ffc6cc5a66367fb6
  | 2, 6 => 0xcf5f8fbe7afcf8ffffefa7fffff8fffffff8000d00cf0f8f86787cff00000018000007cf0c0006784000ffaffa47fd7fb0f4aff047a57f00
  | 2, 7 => 0xab584a255ac28000000002a53c36cf0f8f867870f0000000067afcff0b400fa05a00fefffffff9878300fffc0007ffc0fffffc5a67fff280
  | 2, 8 => 0xfffffe67ffffc0fffffffffffff80b500a205a80b6ffffffff7affc0c40f800400400054a79042a53c36fffffff881000130f071f987830f
  | 2, 9 => 0x910059848bfff32e07a619703b6cd1f859e68fc49f4aff047a57e000000000000003ffffffff800800130f06021878300d6ec5a66b772b6
  | 2, 10 => 0xfffffe67ffc000fffffff800030000000000003f00ffaffe47fd7ff0cf0f8f86787cb0fffffff85a80c0ffff8f87fffcf8c40c0006207000
  | 2, 11 => 0xfffffff80000493bf07041df83003933a599c98d00fffffff8000101cf0f8f9e787cff0b500e205a80c00b500f805a80f8fffc0007ffc307
  | 2, 12 => 0xc6cc5a66364206fffffff8000c09efdfffe77ec00030f070798783000b500fa05a80f800000000003fb6cf0f8f9e787cf954a791c2a53c3e
  | 2, 13 => 0xcf0f8f86787cf0f6fc7a7d12c38000000000003efefffffff8810c00fffc0fbfffc0ffc60c0a063070b620d07061068306cf5f8fa67afcf8
  | 2, 14 => 0xef5fefa77ac3c0ef5fefbf7affffc60c0a063070b0c6cc7a663673b6f4aff1c7a57f08c40c0006204000c6cc5a663672ffc6cc5a663673b7
  | 2, 15 => 0xffff8fbffffcfffffc7e7fffc3c730f07061878300000000005abcffc6cc5a66b772b7ab586e255ac3fff4aff5dfa57f4910a01040850000
  | 3, 0 => 0xf4aff05fa57f07ffffffc7fffff8fffc7e67fff3f60910059848804930302019818101efdc7e677ef3f6fffc7fffffc3ff10200018810001
  | 3, 1 => 0xffff8007fffc00c6cfda66367eb6ffff8a07fffcb00003a000000d00ffffe007ffff00fffffe67fffff600038180003c38efdfffe77efffe
  | 3, 2 => 0xef5c4a277af2b0ffffffffffffb6d6ec5a7eb772b7fffc5a67fff2b610238198810c09ffffdfe7fffefeefdc7fff7ef3ff00007078000307
  | 3, 3 => 0xffffee27ffffc0fffc0f87ffc0f8efdffe677efff6cfcfda667e7eb6ffffffff7ef3f6fffff07fffff07fffc059fffc049cf0c0f867840f8
  | 3, 4 => 0xcf0f8f867870b0fffc201fffc101fffffa67ffffb600038580000c48ab586fa55ac3f8fffffffffff2b6c6cc5bfe3672bf00000fb80000ff
  | 3, 5 => 0xcfcc5fe67e72fefffc7e7ffff3f7f4aff047207f00ffff8f87ffc0c0efdffe677effc000000002203c3830f3f5f9878f4f0003a598000d49
  | 3, 6 => 0xcf0c0f867870f8ffefffe7ff7ffe00000000000d49cfdfdffe7efeffcf0c0e067870f0f4bff05fa5ff01fffc7a7ffff3b700000f800000f8
  | 3, 7 => 0xfffffe7fffffc78b080f845840f8e64fea27327fb00000019800003fffafffc7787ff8fffc0e07fff0f0ffffffe7fffffe10238000810c00
  | 3, 8 => 0xf4afe007a57f000b507ff85a83ffef5fe0077aff0000039040003c00fffc7ffffff3ffef5fee277affc0c6dc5a7e36f2b7f6fffa7fb7ffb7
  | 3, 9 => 0xef5c6e277af3f0fffc019fffc03f09000580480048ab587e7d5ac3c7fffc5ffffff2fffffc6fbfffc3ffc6cc5ffe3672fffffc003fffc007
  | 3, 10 => 0xab5befbd5acfc9cfcfde667e7ef6ffffffff7efffe00038198000c09ffafef87fd7ff800000598000049cfcfd0467e7e001bf01ff8df80ff
  | 3, 11 => 0xfffffffffff3f6ffffd047fffe00c40c000620700000000002a53c00ab586fbd5ac3c9c40c00062070000000704000030000000038000007
  | 3, 12 => 0xffffffe7fffff8e6cffa67367fb6cfcfdfe67e72b6ffff8e07fffcc000038180000c08cfcfde667e7ec030202001810100fffffffffffefe
  | 3, 13 => 0xf6ef8a07b77cb0cfcc5e667e72f6fffffffffffff8ffff8e07fffcc0fffffffffffff610a011d885003f00007ff80003ffbb786e3ddbc3c1
  | 3, 14 => 0xfffc7047fff300cf0faf9e787df9ffffffe7fffffeef8fffc77c7ff800000180000038ffffffe7fffffe39302599c98149f6efda67b77eb6
  | 3, 15 => 0xf4aff07fa57f070000201800010100100018008001ef5fee277afff0fffc105fffc007ffffda67fffeb63b702fb9db81ffab586fbd5ac3ff
  | 4, 0 => 0xffffee27ffffc0fffffe67fffff6f6effa67b772b6e48ff047247f00f6ec7a67b773b6c6cc7a7e3673b700001058000007fffff047ffc300
  | 4, 1 => 0x198000009
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 521 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 521 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 521 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 521 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 10 0) :: stateWiresD n (ids >>> 10)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 10 0) :: stateWiresS n (ids >>> 10)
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
  | 5 => 170
  | 6 => 1914
  | 7 => 3331
  | 8 => 735
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x56a9503255dd46265532eb3c542f057e49b2d46d4385c1a742d5a18840954fbd3efceddb3bbc9a9a3bb3889f36fd6a5e36babf5135f44f423436b93933e9c44f33d4ff3a330d10da31156eb52fa5bdb12d2abdc32d28008e2cae95952c6a362b2bb5642d27f071942706ab5526438cd525552a4324a22a2323a49e282235a29422059dba214f1cde20d36f131f33d50a1ed5ae841cc905c11ca6fff21c1c7a841b4f511f1b4f4b331a62cc491710d14f1571d0e11571591414c30f32142a7c2213c6186b10f6992d104935430f0473180e1ddd360bf342200b86e0f00b3e288f099e30f30929a7f908efc9f107319ccd03b40aa50210a13601e73b6101d1fb4c
  | 5, 1 => 0xb94164c7b907cb83b764a934b6ffc68fb23105b6b1ac4cefb136b00cb0d3038bb001336baed3798aad19fe08a96e542aa963c14da8f27ac0a8a2759ca8790fc7a74f0422a67b126ca55f9481a190eb02a1490a4aa11fa4759d489b549b8a6e3099bd91bd9719cb519575c50993b797e58ff960e38ceb012c89d4804486c6b25a8627811d861cc12f8201a9f980c89f9680513f0c7f6d470879428661731a7a4d6ceca18769bf270669b760dd6908d17467db8ca46769d6f266e199b864b87db863ebdeba63bbbfc76338a79662b8f3b7627c9573627112ff6247ad2a61fa18c96141a9005f5eef0a5e7c267d5d2ee34f5cdd260f5be8e97c5a27427e57656255
  | 5, 2 => 0xfc451f13fc1bb93efc1a0c53f6d566d6f5366668f50d0093ef02908be67d32f8e3f70982e3345124e066a66fe0645234e034ddf4dfe30bf0df614905ddb2e724dcc4a60cdc13e6b6da695bd1d90e42f8d8b96684d7e7dc75d6a42e79d5eb17e7d5ea9f58d4f9a394d35aa326d13b6cadd0702072ced1582ecdb2fe69cd26cd49cb71a888ca250543ca17d2a6c9574b0ec4dc135ac2cd5896c2035763bff9f623bb27e335b9fd105d
  | 6, 0 => 0xa0544eb09fa4f0909cf589909a8cc9d096f2350095e84ee093a4c5b08ff565f08efc9f108c779f108a2c072086059e60838a80b080d288307e3883207bc687107a7f931079fa658079a420b0793029c07847929075016a506d2aab706b6b959069db9e50650abc3063ce63f05ffaa3a05fcea2e05f6923405e96f41059661b30575d8280574c7f8053f3f9805114dd204f403bf04bab5bf04aaca0d047e0575043b3177042160070419790f039f3aef038ed845034978da02e58f2b02d7586102d6f07002c9310e02b51939024b52590210f4fd01f0e64e01c7807901908445016acb7e014ff8f2014ea450013b44db0125344e00ae951800a36dbb0047f9ab
  | 6, 1 => 0x14d656a014cd083e14c30f32146dd678146c74571439418e141b932f13d881e5135f448f1324e9aa12a95454121079c11201691c11dfeecf11c90b8d11a58ee0119651e211737efc115e02e9110ac3c910f5bbce10e829b910e31cff10de114410c2a03c108549d60ffbfffe0fdd2a3a0fbd44970f7d3a610f621d860f5f80530f2c063d0f1d3af70efd143c0ed338640eca6c6a0e44fb380e3409bb0e17bea40e10ffbe0dc7c3ae0dc001ce0daee14f0d891f440d5f0dd30d2a11440d1acb270cefd3bc0c9338880c879c1f0c7e6f4c0c5ca1db0bbc58870b4d55ca0b48fa2c0b2d50740b12079b0af8797f0abbbd780ab1918c0aa2217f0a9d90f00a9be8fe
  | 6, 2 => 0x1de8e6291de1b5ae1db3b5011db3762d1db32e831d7550671d64cb081d062a821c7aa7ba1bf8a96d1bf4afea1be410751bd4431c1bb693141b64ed6c1b18b4d31b09fffd1ae554351ae2dd9f1acf25151a97ec0a1a6e78b81a566b5119ccae5619cc001019a83873199dfc7219982c9a195f86c5194c9c22194920cd193d7d18193111b91916829d19084dea18ffaf1c18e6f0a018dec82f18a50a8d1854a9db183b701b182be3b61817360717e9672d17cbf1be17c5e5b917ba9f931784e87f17802805177c24c6173fea69173b83aa16a296ae16a260681670d6311670218b1654c0e9162c42dd160be53616038d1715f7ca24156f852b156bef0f15464706
  | 6, 3 => 0x250f8e61250456fa24fc96af24c3444224979b832485357624542da2244eb627244d79392424d31124246400241dad422417a42e2402d8e5239e97c5238ec9892374b28423708df3232d97d4232007b62300f79022fe91eb22ced8f722cb4d0d22c3483722bdeb7e22bc3e9b22951f6f228f4c15228c747b223bc594221bee8d2201ff6721f40ce021a84b1b21a4de5e216f23a1216eb1d7213f90fb213d2fc32130c54f20e9710b20e6da0320d6292e20c9b22e20c638d120aff5bb208fec841fb2690c1fa5cace1f55ec4b1f015d8d1ef8d3851eef54901ed3d1731ebe31e01e7e85461e6dc6c21e6218d31e60cfeb1e5d01b71e40db321e06cafd1e06914d
  | 6, 4 => 0x31180eb230b17a1b30865a17307dd98c30686388305a7d0330236ef02ff6c91e2fe9abd52f8172b72f79153e2f751cd22f387eb52f2c6ffd2ea287422e83cd2b2e5295f42e3ad9292d7c0e3c2d4ed0932d4c6bd72d4268e22ce91d332cbb69af2c9ef41c2c85d6742c335cad2c2b6e492c1735d62c0b84322bedc5d12baab7822b8464a52b1fcd4d2ad168362ac7a9502abcd7aa2abc18b72ab4057929d8170d29aabd4a2975426828fa71b928f5d85528a951182877dd4e2860dc772829c60a2822013227f4fe0b27db6d7c27bad9d727b164f527a7885d276b96bd272c207e2700f15f26a26fb625f0dbcd25ed6e5025ca9e5225c53cd6257c7f6d25253c1c
  | 6, 5 => 0x3a542b293a1a00c239fb5db839d3fd5f39b2d81e39ada0eb3974e0a738d706c638b42c1a386f5a3e384380063832afa33818317e37e9c95137d38d6637ba391c37771c333769897237471223371275ec36f111dd36d9be4f36cf2b7236cd8afc36902b62365de4e5365137323606505535fd828035cb329635a9180135a7a2a6359285d6354f266834e71b0e34b9efcf34b5fcee34ab512834a67d403485179634803b8c346e53e133eaeadd33d88edc33bfb3f433a4cecf338b095a337d8dcd33794104336187c63345727e330422d432fc7e7c327eb8fa3225115632184e3531e8c74931dd193231b5d66531b566cd31b4f6423197bc593145328e312fbcb5
  | 6, 6 => 0x40cc8d5440cc5104406971d64063b88040410a5a400d88753fbf8a8c3f9c6fdb3f9543583f8f78433f7417d33f38af3a3f2e58bb3f27a1e03f2069f23f1d74593f0ce6833f0b3c833f03d4123efa70103ef881fc3ee1edc43ecb6cb03eb0c1813ea21a313e5f9c3b3e4248733e12e5b73df7af273dd0732c3dd01c3b3dc80d043d88ac0e3d6c9d903d5ed5ae3d45543c3d138b0c3d0c3b2b3ce29f053cd5bcbf3cc117773ca31aa13c50d2d53c09dfe03bd98a393bd82de63bbf824e3babd8623ba959033b8ef4373b7a7d2d3b4290853b411b2a3b35b9513b223ff33af245df3aefc9ab3ae088a93ace6c9f3aa8321d3a8c46783a85682d3a7cc81f3a5d4ffa
  | 6, 7 => 0x46e8fe4546d43ee346ce433746acceec46a467af46860568467f4e8d467a6960463d11664619cd7846175dfc4600f82345ec42b745dd9219457435844560a69545219e6245113d3444fc53c244f22e4844d0135944bc3b874488e399446b30b444630109445d0da34459c9ea44177c7843ddc2a943cfd02243872a964376f873435ca4fb4358d5ec431de1fd431adb51430ee41142eaf4a042de58b442d7bd4e42cff47442b1ec7042ad9c6542a1fc13429b66a54288869b4282cfac426bafc64263215c425b848d422b911c420a191d420344d142003ff641c8fd7241b4fca741b298c341818e10417c5d42417ae7e7416c08a54150fa5241204cd840ce8d81
  | 6, 8 => 0x4dfae43b4df013cd4dc83d8e4dbc11344db3205a4da2473f4d94be134d9485de4d6560484d1933cc4d0295c24cd3fe464cb777244c6ba8d84c17e98e4b8b47324b7caab04b6882954b5105aa4ae5bac34ae33b5a4ad719534aae841f4aa4fd714a7df5674a753afa4a73eebe4a6700154a2c9aa84a0dba554a03738c49fa38ba49cd17dc49a43f95499fb50d498b1170497e0663496a05c749547ee64924a65c4917526848e58c7a48c3b55248b5e44648a8a6ff4878ce1c4871fb0e483103de482c4a44481b43d7480243254800b49f47ebe41247dd866947d72a234786cde047827ee947820d5247782a8147741cc447687a82476009584731395946fbed36
  | 6, 9 => 0x58bbd4ea58add1f458a5ad7e58a3f75b5897b6fd5896ffd458601b6d5856e51b57daa51e57c70ba957a2a9af5794e5f15794308557833ccb5779223257717f64575324625738c8965707042956e99b4756c2b53356b21d70569f0f7f5687fac25684367e564852af55f2918a55e3f0b255cb33925594f79c5573a955556fe228553d4b0855099ce654aaa4ce54703f9a54453dff541dda01532cafce5321809252f2b9a452d4575d52599cce523ae807522d35715167e211513074ab50ea28b350e54cad50b98cc050b03ddb508cbf0e5082f8715000c9bd4ff81ccb4faa861b4f85d0be4f020d204e967e4e4e88e6064e79e3114e1bfca84e1594024e08c286
  | 6, 10 => 0x626c434d6265e27b62650db961cdb89361af4c66619b4dce6188164e616793ba60ebe46d60c081b7608b58256076cda660641d695ffbacef5fbc8a9f5fb31b805fa1b2065f8e25245f16df6a5ed1f9635ecd2b015e7edde35e7647d05e7402ca5e5c58265e43476f5e37958f5e2d417e5ded4f685ddb8a975dcf29675dbd09885d7ec6a05d768c565d2826095cfc81f05cea777a5cceaaa85ccc8cdd5c8b6d785c7f41a05c6539465c4aa8ed5bfedc645befc7155bad6f0d5b99bb0c5b89642d5b7c8f585b77d5d45b471c915b18a40e5b16e3af5b064eca5aef62005a8e4baa5a6370cb5a5773a15a3605d15a162cc359dccb4e59c60ea159915fbf58dd12ad
  | 6, 11 => 0x68aa06796897ec396897c12f687a93c3681fbe0f6808c35768084fe267c6fe1467bbca1667abbfc3678f3b136789470567594e00674fd499674aec86673e524e673c330e673b05a466fe6bea66ad06a5669066a2668cd2c66679ad1d6672b77166427f576624d0a9661467a165f5604065dd576665d58faf65c7f1e16596dd4c654ff6ea650a949764f4785b64d792ef64ba1bf664abb7b6648545016466010e645e43c36448f4446440749a644058e86420fd8964201dfd640f989e63eb977263dc0338638e5c05638341c8636075f1635312ec634f65a36338337c6317e0f163051bba62c25dac629e786e628ac7206288ed4a62868e7f628562b1627c9573
  | 6, 12 => 0x71a6b59a717476eb716194007111b4017111845171001fdf70fa58cb70f037ab70c7bd9c70b5107d703fb4ae703ade4770291e21701d6163701721d6701232276f6328186f5687096f300be06f2b38d06ee525036ee453ac6ec57b246e752dd36e4a474f6e1456fa6e04f38c6dbf64316d7a9de66d60f0766d4d0ced6d36a0276d159e2d6d1598416d11c6576d074e006d05d30a6ce5ff3f6c8d60f36c7a7d7b6c5e9d666c502d606c42c3576c2577a76bd4b9d46b2ed6a86b1e51496b1089676ae0024e6acc82b86a6fe8816a4f6bbe6a49655b6a45984a6a3baabc6a30103169e3381e69b77ddd6997a5f569904ec9698ca038698ae4626965fe82694fe006
  | 6, 13 => 0x7afe7e117a8bf7257a677c6d7a5b690e7a3cc13d7a3c1ee27a21c62f7a11778179e01f3e79bc3e8279b13327799ae1767990668478cc351478c7d28f78c64188789d3bea7887e6c8787a69ef7868fef878632e017850ef2f782c097d782ad86d782415f177fa924477869c707720ead277063ffa76cb8c1076a3d3e3764d3db57643910a761d27d17615ad6775bd86b475b7bf65758aa61e756a79a5755ca039755690b574eac06574e4d06674c18ace745efaad74297a2b740114a173e89d1d73d49c4073bf5a69738fc11473842493738271c5733d225972efb9d372e87a68729d7c9f7297bb1b728872917248e1267245345e71fa4e7b71c06c6d71bd9039
  | 6, 14 => 0x81f7694681ba68ab81b4b7bb81aacd8b819a9741817972dc8175f696811cd5278112b8cc8108dfd48104ff5280ec7e9f80d912bb80b9aff6807a58fb80387d7c8023e1c1801626e57fe581c87fe0fb6b7f9813a07f94bfff7f8c211f7f89229a7f77b7a37f6d47087f615f3a7f482f167f093f567f03e94b7eee69037eee4d9c7ee16dd67ede491d7ebf85517e7c56ac7e727e677e500fc47dfc72a17dfb80907de9e9307dda44bb7dce733d7dcd414d7db5add37d8e09817d4ea7d87ce928387ce2bdbb7cde42e77cd889d67cce28da7cb729807cb451437cae3d627c9162767c4089b87c2bbc0c7c1d88207c11c9137be36d2d7b3832d67b2847247b0684eb
  | 6, 15 => 0x886c29e488553b5f8839c56188272ad88825b57d8806be9e8802cc7c87e0e1ce87cd914787cb2c9d879c291f87902a2987808b4787609a1687401d538724df90870f9e9286ec75db86e0048c86a6cc4b868352bd86596d0d86449f5886240bf9861c37dc8603c15e85fd064785b9062f859ab80e85230fb3851fb6628509863d84fccbd184d807d184c0b82384a0f884847d16f2846c9b5184683456844b26e28446c8f88440d0fb842f7ca083ff4ebe83e22a0083b6318783890005834f42638347ed6b833b19da832dfa39831c8a5a8305193682f661c782f225d882e5a7f182df518682db176082cf70fa82c598ec824ea948824d656682435b52823970c1
  | 6, 16 => 0x930ae59b9272abe1925c9ac79240f79c9210c7c2919631ea9180cfe591605ab6914ca22c90c0e84590a68a6190978270908387eb90672e7e9049ee0f901a57b48f822d238f7f6d178f35e3838f346e288ef45cf48ee883468e8404e58e6a85208e5640bd8e0d070e8e0265968df9bec08de87da08dc13ff38dac657d8d964bb78d7584e38ccbfbc38cbbc5908c810a2e8c7f95318c724e6e8c6132ea8c0b847c8bc8886a8b5482b18b41c1c48aeda0ca8ac938128ab67b738aa6d91b8a7a9a9d8a49d2858a34f76c89eac56589dcc1a689a2c15689911d6e898fef5689795b818934036e89191e2e88e98a1388da2f2c88c5b79a88b09a718888c9e788785703
  | 6, 17 => 0x9b4b8e769b40c1599b13464d9acaf6509ab8678e9aa450d49aa4387d9a6c4b6b9a6782c79a6325299a49fa9b9a13934799fee0f799b00c5c9975ced49936887d991a4db898f24b1598db4af898d8d5e498c09a86986a0d90985e83b298599ab8983930dc9833b312982d208b97d350e297c77e2197ae4266979e68e8972d72d2970ba22d96ee3d0a9684a298967afc78963161f1960950fd96053d6d95e8f75b95e7009d95a59fdc95892ff79572de58956b8456956aa03d954d75099518e59b950493bd94eb607594eb43d994db191194c8a6d89482ca6f947bb04b94759ec3944d14d5940a423793d611bd93bb99a093a1c9dd9391693f938cba04933cb471
  | 6, 18 => 0xa467d71ea4647bb4a4609202a44be0d1a41a6ef3a3f9f809a3a74f86a370ce06a36b0fdaa303538ba302d237a2bc8843a2990586a2928d52a257e7d9a1f7c6eba1f3aa18a1d9e057a1d3916ca1ae669fa195e647a192f894a16157bda1490a4aa1318290a0f3d190a0ecd4daa0c02c2ea01dc7f1a01298b59ff33bde9ff0397b9fa5813e9f8b5fbf9f7a4d0d9f6f64749f6427a59f51878a9f3f53c49f21a5a59ea9ec1c9e8764349e677ac39e557a9b9e41ae389dddde6b9db9d6e89da487699d7dd7319d6d82c99d13f6189d0421449d040a669cf923779cd330429cc24cea9c86a0589c6fdd3d9c3ca0b49c2bd73d9c1ab98f9bf9fc849b76c2199b6b4fa5
  | 6, 19 => 0xac269518ac251fbdabef9325abdbe763abbc2861abb884e8abb2c122abaeab56ab8702d6ab848250ab7af696ab768fc9ab74a4dbab6a55d6ab575996ab42051eab343e04ab2c9b34aafdb8a3aaf9c961aac024eaaab60831aa58ac17aa4d14d6aa48bbbaaa126f6da9d782c0a9caa1c8a9b3e777a98b67c6a97e30e6a9631605a95a76f5a94f7398a945377ea93c5d58a9284db7a91be095a8fc3611a8cc5a0fa8c92b50a8babb44a8bab558a8a1e6fda8327359a7ff1c7ea7b55ee0a7b0e629a73637eaa6f8b45fa6f7a638a6a1bfcba688ad6ba615ea98a6045b89a5e581dda5dd8462a5c1ad00a57732d3a564c347a4f7f889a4e0dc78a4c88f93a46e7392
  | 6, 20 => 0xb57048bab5543912b54fa5f7b543025ab53fea7ab5095adab4a47090b4a3af31b47f40c5b472157ab46b5e9fb4691273b4458a1bb40dfa38b3c64596b3b6fc33b3b21b96b3a485c0b371f52cb34220f8b33c1df8b328656eb3096afcb3065803b3057fc4b2f7c551b267bc15b255aafdb22cb6bfb22b98efb21e551ab219bac1b20d9448b20c714eb1dd5336b1a4c183b172ddb4b171046ab12bba56b110084db102406bb0f45aa7b0e4f0c1b0b62913b0818a54b081337cb03ee8f2afecda51afde28d8afa10cb9af83e4c8af31a931aef48215ae91ab36ae5a8d91ad9405aaad81abe0ad4fa0b0ad2d0782acb01abdac72bf77ac59b720ac4118a9ac33684d
  | 6, 21 => 0xbebd2cbbbe80d8dabe6c0c53be651962be442c7abe2dd411be2c319cbe27c6c9be13be1dbdf7fa4fbddd866fbdd5bfc6bdccf739bdadc90bbdaad0dbbd1c849bbcfa55c1bceabe46bce51fddbcdc3125bcce83cebcc7f567bc7f0165bc6fa6edbc53ff9abc4fe7f5bbe71dc4bbbe261fbb9fa7c8bb7b39aebb730643bb25780fbb09c843bac0d441ba936ab3ba04a7adba005c75b98a05a8b966479fb937eaefb9093614b8cc17d3b8b5e119b81feecbb802eb9cb7918dbeb78d9490b789a0e4b757c791b7457c55b71a1d14b6d6a9e3b6c7071bb6c22164b6b00461b6a1fd82b69f1060b69c1830b65e1225b643e675b5e5b4aeb5e529a9b59af170b58d7330
  | 6, 22 => 0xc72dbaf2c7249925c71fff63c6e7ea9cc6c9ecdcc6be0c69c6acb263c672cac1c6465ac7c63e6243c6259d8ac5f15467c5db2856c5bcc60fc5b56b3dc5963de7c595c9a3c4f55556c4e1e6f9c4c6f3fdc49be728c45ce9d2c4262976c4229849c41202f5c3d6ae12c3abac47c37652fec35fb967c34137aac334f43bc33023d4c3248b03c2eddc38c2b51444c2b1b8dec21bb73ac21880eec1f7f2dcc1e22041c1a2235ec1960190c1945b7cc17cde41c115da80c1139953c0c53526c0753cb6c068d010c0670c18c060a091c05fca4bc037e7b6c021bcacbffcf3b1bff93f9fbff60233bfd931f1bfcc48a9bfa29d01bf88d33ebf78365ebf72402fbf183f0b
  | 6, 23 => 0xcecaa8d1ce9837e9ce95cf48ce8baf64ce8053b2ce00b9e2cdd6f56acdd1de6ccd9a925dcd453a97cd34ca7ccd2f9a87ccef6ceeccd97be5ccc15960cc7c8555cc68cfc6cc685800cc60db9dcc52775dcc10aa7ecbb79320cb9f8deacb8baa1ecb82c2dfcb7a44f6cb67e2c9cb351baccad7f953cab7d73dcaa9e6a4caa5e4c5ca9624e4ca5ff633ca3dedf4c9eceaa3c9cdb0efc9b6a5e3c9998624c97f0968c9574b0ec9420d75c92df293c92804bfc91ef2c4c8edae3dc8be02aac8b80452c87431d6c82d8d10c822e691c8148a1cc7e520bdc7c5d55ec7c04ba4c7adf1c2c797dee9c794af50c7861d05c772293ec767d26dc754a05ec74178aec73f9da5
  | 6, 24 => 0xd6280d2ed6251b91d622557ed604cc08d5eb17e7d5a7da28d59a680fd5905f6ad5416b48d52ea217d529514ed523ec00d4f779ead4f3c4e7d4d9454ed48d4142d46a65e8d4638181d460de90d43a869fd3fe2599d3f903d6d3e982fed3e83490d3d2bd19d3ceb86cd3b52506d36ef95dd34f909bd32815c8d2a72945d2638d31d224bdc3d21427d6d1fa0c6fd1b8d4ffd1a074e7d19c6ca2d19460c6d184c60ed1822346d16fb7c8d12f78e9d10d6c73d0f69fadd0f12bccd0f0913ed0e8fc21d0dd3a8ed0930b7cd08b817bd08b4163d0654d0ad05a4865d050c620d04272f8d028f588cffeb10dcfe19cc8cfdecde9cf448ae7cf29c589cf0fe529cf036915
  | 6, 25 => 0xdffd751edfd9a8dcdfcad598dfb949b1df3a5626def4ef5edee57e85deddbc76ded30812de648a05de5108b1de29a92cdd580b4fdd3a322adcf50e73dccce4fcdcc566d3dcb9649cdcab40e7dc870183dc86c4d5dc26fba6dc25864bdc1ad599dc11c617dbce45dcdbcd1d99dbc21295dba17cfddb8254cadb7868cbdb6867cfdb641a1cdb402491db2c04c2dad352e8dac6715bdaa73d48da9e7aa0da80df53d9cce2bad97c6a70d932fd7dd90853a7d9066a61d8fc9c9fd8f1a3f0d8872596d876c019d81a349cd7ff49e9d7ba5dd0d7b17b69d7ade411d776b4b2d7425006d71e3e92d708d53cd6898949d6896ea4d67ef1aad679b4bcd65a4e6ed6380578
  | 6, 26 => 0xea18ac12e989b504e9827d08e97e6b47e977b87be96d36eae935fb84e92f85eae9153832e90ef8a5e9097e34e8e245d7e8e0185fe8c65e3de8a02a3de884d77ce864c54de84aa5bde83b0d50e7e91782e7e05857e7d8ff95e7772d12e71446c2e70c2dc9e6aaa8f2e62b5752e5e0a52fe5cf9d83e5a8b5e7e5a8788de59cca9ae54f9bd5e510b77de50d1040e4d0cc7ae41ae109e3ff1d4ae3fad28ee3deae30e3b888bae3b79dabe383c935e3637c56e325e708e323f28de2c0147ce26e3e60e261417de226be9ae1fd7feee1bfadf1e18f97fee18d0093e172e9bce15132ffe0fa4310e0cbc1d9e090cc1ee08bcb3fe0877e5be08152e8e015230ce001ce13
  | 6, 27 => 0xf1601fd8f15d8e07f15449a3f14980fdf13efbbbf12fb2bbf12d8a93f12729ecf0d8e625f0d41a31f0a411bbf0a36680f09b526cf080eed3f02f898ef012e98bf00de39befdc7d24efb3174fefa5c0f4ef8ae2ecef7727a5ef6582eeef4da853eef4efe6eed9b476eecbdbdfeea98694ee8ceb24ee807901ee7a809aee23d08bee070445eddb106dedc9fd5cedc2f783edb623caeda273ceed8b7c69ed83bd11ed613920ed369fc4ed36436aed2150faed026febecd2c037ecc382a8eca8ec8cec353c7cec1740d2ebe790a2ebdd32e9ebd9fea8ebcfe9ffebacee1deb9cda82eb63e7cceb63a465eb3f07e5eac94287ea4a6865ea4590f8ea4304a0ea296bda
  | 6, 28 => 0xf8a4c5c6f8838b25f867a7ecf8604737f85ab4ecf8281ab5f8011625f7e5ea45f7a72054f7896736f7752f97f774c6e1f6cf8829f69881caf685e050f6743b99f66f4909f66673b7f623888cf61649e1f610df7af5fd0064f5ec7cddf5dedc51f5c90212f5bd3f04f5b8a2bff59f4fabf56a71faf56a6c6af551e780f546f6c9f4effb7ef4b4db43f4a5b927f4a3b4a2f496da0ff478fda7f473c11ef4676647f4628537f449be90f4406632f419a251f409828ef3f43942f3d5cfb1f3d07e13f3ccd4a1f3b28264f39d2292f3702408f2f99d3af2f8fae7f2e8816bf2e598cdf2bec274f236ffd9f2360ba7f1d509caf1bfa95ef1a21512f1908faff17ef4eb
  | 6, 29 => 0xffe2e623ffdb37d2ffd7db5bffaecb93ff72deaeff48704eff0d80a2fecb2f76fe9d3f55fe804993fe3eb506fe30805bfdf4a2a0fdcdda79fdaefc54fdabfd14fd91ef4afd76947ffd724b9ffd40af6ffd300115fd1243fdfcbfa542fc996c10fc8ff73ffc813e75fc7f0cecfc7a3de2fc5f3921fc543414fc516273fc4d9efefbe62eccfbcb6dcbfbada986fba8a5fcfb964055fb95b7a4fb7cd164fb50c237fb47962ffb3b3221fb0a2f11fae22da3fab8c7cefa576bcff9e70d45f9bfcd5cf9bea440f9a8b337f99fe44cf994b510f909e505f906c042f8d42d78f8c94a3df8c922b0f8c2ad73
  | 7, 0 => 0x492bd9104837cc4047e8d150471aa1f046cf47e043aed2d0436d7c9042978390421088b0402104d03f5a31803d73d7b03d235f903c60d4903b569ad039d72ca0342ee7a0331cac6032dcdad032ad7b003145e7d0310c52202fbbdeb02f971ff02edd65502e42d5302db817802d338cd02c57eb202c4fbd302bedba502ac6e6e028e4848028e0d26026b43b20244bc38023e56a50229321f021f224601f73c8901e3692201e05dfb01dfe0b301d838ff01d045a501c75abc01b992da019f51af019912220181477c015f401001271ba701189fc600e7a06d00d67cf900d64fc300af072100400e47003aa60a0035ca7800253bfe00252651001528ba0003498c
  | 7, 1 => 0x92d9a5f091fc18c0918ed40090e753c0907e08a090422d808ef16a608ed49b808e5893e08cda1a408c5873608c0717608c04d1d08bd92c008a8c66208a042870893b1490892ea8308727a15086df8bb083f4d1a083a96f1083591010828fed708262b4008028ac807e435f007e24e0907cf1bbc07c6446507a82b6207a1618d0788585f077ce1a6075c14c1075016a507493bb1074210eb072330e4070b6e2706fbd0a906d1977a06be7c2e06b6b95906a8a8770694c23506858b010682030e0674bcee065df0bb06220165060d74be05f350ed05eac085059773a205964292057fe0da0573298d0567fa510544cdf604ef3f9104ddb57304c75b6e0494925f
  | 7, 2 => 0xe64b1930e5684bd0e49c99d0e2eaff00e2944270e26dbd90dfcc1720df1acdb0de553780de050250dde19270db6ae630daeef0b0d9f3de20d95e17e0d7aabe50d37803a0d2f75e70d1a20270d16ec7b0cfdf2310cf441b60ce8d36d0cdeb64a0cd559e60cd3e9650cc33b380cbf017d0c8e99850c76b2fc0c6d08f20c26e5a30bef031c0bd7b45a0bc595ac0bbb79e90bb355150bab8a350b9e8c080b72b6120b619aaf0b236e970b10b8c70aab76dc0a9cd3050a85a7150a75aa570a49c2db0a431c930a3a77c00a3643350a2c36150a13133b0a0eeb5709eaef4409e48cf809c81ff7099ff3b1097f42550979da5909646595095537f9094ee231092fe5ac
  | 7, 3 => 0x13495b611344c346133bd6551338b666132f5a02132b9e4f1315562c12a3ba581288b04612824bf11280b1f61267856412661cc6125667471223f104122391de121d62e21218d9d31205328f1205153611ebe93811e861ff11e4d9b011da0cf911c9fc5911bd9b241194d57e118defe2117b6047116ab8e31168de381100bba210f7dc1910f31c5810eed49110ace4a610ac20cd109d794c109959ad108dfb00108b2fa210873aff107e0f4e105cb296102603a00fcf05c80fc7c1a20f92439e0f8e768b0f8d3dae0f88b3880f88aeee0f7422410f5e8c8c0f47525b0f44cae50f4449ac0f32a2810eedf3a90ee190330ed4fd100ed4b88e0e7e22f10e68f5ce
  | 7, 4 => 0x17e17fa417dd0a3d17c2485d17bd685317bc20f017b9ecc717a485a01796a8071785b1aa176707ad17330ef71732a37d1714a0de170fc84d17028266170095b516fb597b16f8c3a616d2946816cbbec016a0d74d169bf659169ad4dc1688a782167d58731656f99b1645995116272e14161b607615fbbd3415bf0bfb15befc2915b8d2ee15aa9cd31591b99f1586e4e01576ce4215554fd0154ef3781537fcd2152b3c71151d519914e9cb7314d1b9a314c30f3214afea8514ab877814aa2e4d14a6a65a147b08b7146dd678143ffe6d1425a526141f8fdd14046e8e13fda56313c54b9e13b639f4139f5f97139e8f96138eec7e138d3d94137791ab1357233a
  | 7, 5 => 0x1cb662401ca1fc5c1c95e57d1c9476741c9385c61c92106b1c6f91161c6ef0421c6686f61c1e79341c166f5f1c02e4e51bf4b44a1bdb51af1bdb1f341bd392571bb8628c1bb7adc21bac78411ba9074c1b8f4bc21b6d3fbb1b5c23861af88cb11af7262a1af080381adb9ef91ab4d5741aaecfe71aa077081a9b0e7a1a8343f71a76b50e1a28899f1a2448241a181d6d1a0fd8341a0a201f1a0397ba19f1274919e4b47719d7f86119d3606619b898b919763e0f19729319196c97d41940e06d19324a89192f566218fa762018f13c1b18b26e22186e6627185ae16018491f3e18491a921846d4a61846813e1834a237182bf8cf182077a4181ff91617ec8ed5
  | 7, 6 => 0x217de2142164fee02161cccc213b8299212bd5322125b1672118d8ca2112506520fb4f1320f9197320ef81f520ea5c4720dc7ec920ca4b5d20c9b62320b14afe2090380e2085e0ed20629135205e6b15205877492029d5db201343ae1ff8840e1ff874121ff483da1fd8901f1fd610481fd17d591fcef5c61fa9b9161f72fc451f3593001f3289d01f25bb281f0fd3db1f08e3d61ef6c5281ed60b071ed0c4191ec8714f1ebdfcf91ebc9cbe1e93cd9d1e85d81f1e2935d41e0807f01dfff1a51df5c4f81dc7c5df1daf8ff81da1c6791d64beba1d5b21981d4442b71d2535041d0c61251d0839f91cf95bda1ce99b8f1ce9664c1ce0dc011cd277731cb6e8f3
  | 7, 7 => 0x269d04852695384626451af0261b696225efe98225e0c43c25de901325d1910e25cfafe525cd4ba525c5d19325c5372925bbaabe25b1d0f725a22a7f25720095256c718c25613c15255eaa5025438452252f45e32519ac8b24de34da24d5ba0324bff09524a6134a24a4de902498dcf724946f0f24877c36245ceec9242a74e0242a242024295e912408780523e95a4623d9ec9723c7cde923be33a323b2167023aa1339239e97c52399309c2380f572237b121b23582dc023324a3e230e6ebf2305e8be22f49a1c22f46308226c0e5e225227cd222383cc22154b7822059dba21f0ebfc21da66e821d6d25821d2836121943d6c21902e7c218f6e142185dc37
  | 7, 8 => 0x2bfc8b3d2bf2514b2bc669c52bb9e17f2b9ca3082b970a282b88ed4b2b77caf02b69304b2b5e9cb32b56f6542b25cf9a2b25410d2b224cf42ae3339f2ad101ba2ac865b32abf74ef2a8e79e42a6f748b2a410c032a0d1f352a07de5229e2cd8729c9501129a5830d297cc0d4296764912959a0af2935e74628fbb79628ea4da228e8dcd028d4763b28bcab8d28ac2b7e289b7f93289b69732898a3ce2885da4d28708577285080302849b12e27fe120a27da975527d9040827d7b59027c93ad127c003a927bf8f0327b807d627a100942787b39d278755cd2773e4862726dd472716fc71271201df26ebfa1426c65b7f26bca99926bbad5026b622e026a26a56
  | 7, 9 => 0x312262403107d3ae30fab30230dd2abe30da716d30d3ff1530968983308f3f3f308ead5a30898b5030741aae306461c73044b9103041fa4f303247ff302c87ea3027f2683020be7a3018738030158f4830106e57300a04fb2ff9064d2fdd25e22fd90f922fd10e1f2fa75c792fa5ae472fa15ddb2fa0d4092f953ec82f903c322f6289282f3efb912f1086872ee11b4d2ec997d92e80ed852e65c3952e3f539f2e2cb24b2e1f778a2e08a50f2ddbe4da2dc7666c2da1094b2d9b8aa02d81375d2d7eac952d48cd4d2d189d522d0b08af2d040a902cfda1512ceb381e2ce5b7322cd48a3e2cbfb75d2caa7b6b2ca409f32c9a81342c833afc2c35d6762c002f4b
  | 7, 10 => 0x35f30a9735e7bfcb35d968a535b14c4e35ac22d835a2bf6a359ae37e3595bc223592eb57359077123583b5333577243735747c4035389f973532e67c352a174834ea9d8534db8de234b9fec5347ef3a3346473883462b55c3457b942343baa9e341b7b7933f8bf9833ef4d0133e1110033addc9633a21d93338c9ad2338b4d17338154bd3376f899337098c03357dbf833536a9733513a60333fecef32fbd1a132f6d27b32f5b1f632e493e132e29cf832c69f3432c2068732afd13c328eaed6327e464432681bf43233f9b83228ae67322631d631eb022d31c427d731be316231bdaf9d31a7d8f9319fb83d318e383a315f8aff314fc4ae313082ac312265cf
  | 7, 11 => 0x3b0ed6ec3ae4477f3acea5463acd06703aca73853a99cd023a8e31643a4e7f283a458a983a2e61823a1fbb533a046aa13a026e2939ad638a399ed27239956045398321b7396ea307396b594f394a72e63947e50c3944644b39417b73391f6c3e390a721138f9f1d038f9c63438f267cf38de45a838d7a32138c12eb938b019773892c47538879a07385be21d38591bb538495668382d8f77382685c9380acf4537f78b6937f723b837f131a537ba5ddd37b425df37b2cada37ad3d8f378d26c037808de0376a4f6937698972375e3c913751f8ab3750b2fa372231663705812c36f9e5dd36f914db36d40a5d36ce802a36874aba3666efa43620a03036002636
  | 7, 12 => 0x3faa646c3f9dca253f9820e43f637f5f3f5b35893f4dab573f447cd33ef2c9303eecfcd43ed51f1c3eb97abd3e9204e53e695c5c3e51fe3b3e41d5433e19f81b3e1439d73e098a5f3e0301fa3dfc12ef3df6acf93dded5bf3daf55993da22b0c3d883b833d7b3eea3d784cdd3d71fd593d6e98473d65748f3d43831d3d35d18c3d10fcd23d084ce73cfa499c3ce6d2723ccfca073cc96ad73cc125723cb7623b3ca3d59a3c928dfb3c904c443c8a93293c83af333c7eb0e93c7bdb083c5fea2a3c4b2c0a3c35d0523c1fe1e43bd23dc43bc75aa43bbb8b303ba453603b6671ed3b3c37ee3b2f41863b2628b93b22fa393b1ca3af3b1437703b1412993b119ce3
  | 7, 13 => 0x44ee763c44e4767544c331b644b0b53e4488eff64487715b446609b6444f361344479f6a441b6e8643ff470e43fe0bf143fb4dfe43f8662a43d387b543ce667f43beacf243b24b3943a70ae543511ed3434930644333308f4330491842f9159c42e4851042b870d042a809fe4266f78e426118cd42588bbb4228572b4222f01b4208476141e6977c41c7e59d41b76904419d3745418702864184918f417c5d42417ae7e74171117d415bf7494156fa744123ca0240eb971d40bd4a3540ad8b1d409fc33b409f91b94099c03b4090bf7440811af0407d5bb2407b21bb406a4656405380cd403aa2ec402f4fce40004a473fe1dd833fe11e263fcfecc43fc308d1
  | 7, 14 => 0x49b6faac499f41ff499f2079499b5245496451b7495faea7494f1930494bc3bd4926880b491efa5b4909972048ee84d048e2a8e8489cb01848951da1486b9cc54869a69c4860daab485d290d4852601f47e5621747e1b50647c0936847bb8b7d47b9f59247ab7327477294e647623978473a6d9247398a3047124188470552fe46f56fcd46f3f1d646da15bd46b816f946b17d4546a5aa93469d19a0469c001a4674a0394673feb84623f11046212e2d460067fd45fd5e5945e12de845db788245d63c9845d5b36a45d1eda145cd2be045bcf4fc45b6924c45b5059c459a7aba4591ff1b458c1b08456621344561370c451db82744ff919f44fcf7e344efaef6
  | 7, 15 => 0x4e1a81224e10be834dee85c84debf8d24deb64974dc2f5fc4da171e74d9b2ade4d7c1ea04d2f3c8a4d2885244d194e6b4ce69ba94cd3f7294cb3d89a4cacc4fc4ca53e9f4c9ad3b34c7914884c7868574c74d9df4c70e47e4c48c8104c3d8b974c0c8dca4c034b734bfbeced4bf1bf454bb6a0f34bafb81c4b9c124d4b9779ef4b72af304b550f714b4480574b36c4a04b2a997c4b17c2144af5ab764af0b99a4aee95694ae809a44adc05874acd659d4acd49174aaeca474aacdde34aa4fd714a9df9b84a8f6c0d4a87eec04a50c2494a4d8f334a4cd7ba4a4cbebc4a4485304a3c31bd4a30c4714a2b15594a2a803c4a07ce474a07b3f249e02e7c49c53bd3
  | 7, 16 => 0x530dd69552b2351452afc257528b5c3a52857735528536645271f78f525ccee852582bc8524d511e5246421652368d01521771ed52084b2c520551e451fb152a51e1ba9751db4f1a51a46b69515f7af4514a1d4951488c135101be9e50f4e59f50ebe3bd50d681b750af841c50a6c5dd50a37433509f8ca3509b8df95090ef33508bf315508b9ada50820d1d506db2785047ce895040d64c5037723c500d7a315008758d4ffb3acc4ffa4a8c4fca3cf54fb750c94fa98ba54f809a954f7b2b5a4f700cec4f6074ce4f5a6fd74f1874eb4efc1e1a4ee29ddf4ee0f97b4ebdc5744ebdb7684eabf50f4e99d6554e7a72fa4e72f4334e5aaf8b4e455e984e407643
  | 7, 17 => 0x587b448d5879cfdf58757d5e5864fd1d585d731c5842b2e65823117f5813abce58039e4a5798a8b85752e7795735f67a57321eb55710d06857106ce856f0d15856d55ab656b26c2856ae68fc56ac910056a3343e569e151f5695158656713ef956590b95564f79d15638135156337c845614d31e560a0563560409b255f262bd55eaa36555e2aca655dd894c55825803557e0c2c55784b9c557784d655686b30555672e15539a68b5522f61055172d92550f9dbf55073dee54b71aea548e179a548cc5b55478803b54617bf954573df85440af145431b23f540471a953d85f7f53d0c13553ca2f27539f2d05537f76e653334e99532862f053272c7c53131988
  | 7, 18 => 0x5d0dd0ff5d08b8ec5d03b9ec5cfc81f05cf41b205ceaa16c5cd5b8d95cd503df5ca0dcd95c8886c75c83831c5c8048ac5c6ed33a5c10fc105c1029815be2ef695bd02ce85bcaf5775bc615335bc4aaa55b8b47325b850fbb5b791fcb5b7701d05b724ea55b6d297d5b62bd445b60eb4b5b53dfd65b4f67bf5b4c7f215b3d49115b3cf9845b1760205b04eb6c5aefd0915ab8a9c85aacd4df5a9cf1fb5a79a54a5a76e90c5a5f46385a51fc5d5a3cffa55a31b4605a2e99a55a208e0a59d8d2e559d2e09259a435c5599470e7598ac6a05967cb1f5945333959166efa58fc5c9c58f9f4ac58e7d52758d34cee58c7437a58c2ef5958a1c9f6588abc6558871ddb
  | 7, 19 => 0x61db2acb61d9161e61d151f761cd631361c7627361a9a205617b5421616dfee361646dfb615fa30a615bc2d76151516d6116bd49610788a560e8e04360e5b79460d465a3609ba710608f0109607ce25b605c2bfe602ff627602bde88601d50b9601908c06016a8c96013f455601061905ffed7895fdec53c5faa2c4f5f66e6445f4dc09b5f48864b5f2f060c5f27f9c15f243f245f1837695f16df6a5f13a1b05f01fd355ecd5a0b5eca5fea5ebb3b5d5e814dab5e7bfcba5e7afffb5e437e385e214a9c5e1f89135e1348635e053f7f5dfe75a15df6eba05df298bb5de69a595dc5b28a5dbd09885dbabd995db7a25f5da496675d7e13575d470a605d42352f
  | 7, 20 => 0x665d0e156658320f664bccff662362ac6608c4136603f64965e93dc065dd7ad365cfb07265b0108f65859ec1657bce9e656b230a6564da55655cec2c655c4e5a6539ae466511fcaf64ec927f64e74bbb64ba2fd864b7656c64b0b66b649434126493563e6482b4d9648162bf64581fd06452eb0d644e89ce6448c29f6438425e6430b85d6423b69a6415575463d7f55963ccff8763b72ebb63af2e2c63a3512463965c28636371776356820c634d1597634c393963121632630ad4b562d0210062c7ad3b62acd56d62a13c68628c6a886285b169628562b1627d29de626faee76245d47962445c5c6232122c622d0e096222bf126210567561e35eba61e2833e
  | 7, 21 => 0x6a29d57f6a161b4269d0757469cff1c669c27d7569c1909169acb95069a77bb76998b7a969904ec96986998d69858e976982d367697e6e4569658b74695cf2fc69548d24691f0f20690b0d3968ff83c268e1164068dc1bbe68c7606168c40f0e68c1954768ab8eb668a8fe1a689a1f6f689777d8686021f6685f355268485d0e68377a74682d4ebb680b95b367fd763167fcab5667e6cdee67e36ec267e16b2f67d44f0c67cbe5f867a5dec467a06a60679a9a75677245296767de4a67568436674fd4996741c01f6722ad00670425a96701d8fc66f87fdc66ea28f066c18c7966a578df668c78806684cbfb667cc29c6678e44966704cbc666d46b46666938c
  | 7, 22 => 0x6f6d0f5f6f43ea976f4327a76f22aae46ec57b246eb17b956e98b0716e7696f56e7408676e5c328b6e502c896e393da86e2c4aa86e28c2b56e22d0096e1d09db6e1591ea6df1abd96dc7f9696dbdca856da035b16d6bc3106d53a9586d1b550a6d1965cf6d074e006cfa59176cf10f6b6cd1684b6cb4bf456cb455396c9f94e36c9bff746c96dad26c8633af6c6b07056c6767be6c5e9d666c55ce416c4a4ff06c2048726beb02eb6bc738476bbbf1be6bb6c94b6baa2e646ba8875c6ba70ca76ba0ff156b6f4ef26b58ac7e6b32744b6b3017626b024b4d6aefe1a56ad97ffd6ad88a6d6ac996826ac4e77d6abb1e246aa0a81b6a6eb5e76a498d116a38ec4f
  | 7, 23 => 0x74a4b1d8749263217481775d7480d247747aa90c745efaad745b7d897455ea347440f11774289a007412504373c5c32c73ba132f73b7125c739f40e6739c80e8735a14bc73536d5d734c9f767334bc727333c13d732cb95172bc21e472ab5f4f72ab28e57280a271727f3775727e079d727d876d724243a37216aeb77206812871fe46de71dd02dc71d3a02871c921ce71b8b9ee718d56ef717d774a7162bd4571581e0671541dde710828917101265370f5a1d870e541f070e324d970d1106770cd5ae470be61217098f8c1707202f170670cc4701c3985701370f8700464d16ff442ca6fd9346f6fc727d96fa94a6f6f99d1ea6f9250e46f90acd36f847fa1
  | 7, 24 => 0x7a07fd4879f15f8f79ef6f1079ca518579c5a26179c53e6079abf236798b99577976ef16796641d97941415e7934af89792f2fbd7926ee997910669b78f38d4078ec302a78ba69f278b94480789627c67879d861786dfc597868b7647862d6897860e639785ddb12785978f07849d02478250791781ee0f377ef8a5377cbd18277c666a777ae61357775c56f77540ede773a9c7c77323623771bf5be7705b98c770282c076fe0e0e76e3013076a6eed2768d3e1e766ee6fd7669dadc765f42f5762b5d2c7626ff69761d27d175e4f32775bf9e2675bec120758c81967579c6af75714171756aeb36755d6e0a74f44fdf74df0af474de3fe174d9cfda74b11bcc
  | 7, 25 => 0x7ea024d67e9e811e7e8d0d417e6b005c7e5b24c47e51f76b7e4a09617e49880a7e37c5be7e2fc5837e22d2157e1c26677e151cff7dec58f87de725347de5e2f37dd991d87dd1f9c17db6efa27d8ba3657d87996f7d794dc07d3b9cc07d1c25c17d0c8cbb7cfb3c127cf5b31f7ce0aeae7cb55eb97ca79f477ca027e27c9f7e7c7c98749c7c85f1297c3f8c1e7c3f68397c1554397c14f0b97bac4d1a7baaef2e7b8acdea7b84c9d07b366d597b13c0fb7b103aa87b0dddf37afe7e117afac6a87af6e68e7af3b7bb7af01b087aef27367acca4a27ac3e1087aba2e2f7ab78a6e7aa5b5547aa44c237a9eb29b7a96aef97a6bf5b27a5ac6337a5716df7a32e6c4
  | 7, 26 => 0x83461925833c7e9483360b6983234eea8316450283079e278302b3d683029bdb82f798d582d9853b82973fdf828ac9e3827719248267f891825cd691823d0f53822a039e820ecebc81b0dfc681a2966481975c23818b04a681704eb88168cc8a8130b7408130b34b8128f3f3811ceb0d811bc4638119fa0281171ea28103242c80d90a3080d3e7548094d00f806943d1805ebc89805102f28032d8127ff196777fc7374b7fb7b7577fa175cc7f90cff77f6c93bd7f62e0977f60ac6e7f595c4f7f516ba17f4b1ebb7f49d0897f491f307f456aba7f295a5c7f1dbf9e7f1a8fd67f18940b7f1000637eed37017eca579e7ec2ff147eb814087eb5102b7ea7555c
  | 7, 27 => 0x88578a108856635b8833f551882ca0948814125c8812e91f88052abc87a82a1f87a348c3878ae525878389bf877e346f875926028738119c87303edc87299de48710d37686f582c486a5a337869e7bad869bf27c866f30f68669f43a86453eb986449f58862eae4f862c97c6861a5c8186120c34860fc0b5860c2be685eb09f3857f14668578b22a8574e55285721f6a855f0d4a8548862085437c808528d8d98515b8cd850b7e618507a47c84fa24f284d2c175848eec4d8488c06e847a3e898473d26e845b963e8456fc7c841cbaf984135e9583ff4ebe83dd9dd683cbd3c083b8206d83b31a7d8394a9d4838cae8a8369a8098366508483659e1d8352a486
  | 7, 28 => 0x8d397ca68cd60e7f8cd4b6298ccc91ff8cb5433f8c876ad58c7cbb378c6c5e0d8c66b03c8c3d8abd8c3afb688c1589408c08a97a8bc0d98e8bb1328c8ba351498b9e40b78b8198398b67488a8b414eb68b34a47b8b33f1af8b226ac38b21d4988aec56818ae45b378ae1fea48ac1d3288ac154b68aa2abe88a9b22af8a962e7d8a83e95e8a7535398a53e2428a45c3a88a1656d28a02ac6a89f6175689ef8b8e89d9397389d0fe8389cec5d189cccd3289bf9e3989bd2e718997aba38981268f8974c756895dfe56894636078944bb88892c9bde89088c7388ef6b0288e7509e88d4431e88cf83ed88bf987188b6d63c88a270ed889adff9888486d18869664f
  | 7, 29 => 0x9353153f93501530934ff48a933a92229323bdfe92fb6e8992ce46f592acd3a9928cd9fc9274a52892646ea39247711192352ad99231eb739216343291e1923691d7069f91b813ea9180cfe591753aa9911fadd9910f431b910d719d90eb9e8f90ccfe8890c9ffdc908d554b904717af90349b33902befcb901b86269017451e901500ea9007a5c38ff96af68ff73fd78fdc337e8facd3798faa2cc78f8b65ae8f7bf8f38f6eb9328f533e868f3d9c358f3124278f2f8aec8f295bc48f14083e8efac92c8ed5e11c8ec451bd8eb6e2ca8eb054938e9d762d8e5c4e468e46ca478e032ec18e010ffe8dff31bb8dabfb228d9225708d89f9518d7379ae8d408866
  | 7, 30 => 0x98b61d5698a4197098a20661989f4104989a6e7d988a9931986607c5985daf7298573b77985000ef984b90c49836ef269827279d9811ba83980f33cf97eb78b797d907a6977aa07e9754dd7a9747c874973171f4971436c29709d55196fce5c696d01321969c892196990e53967edfc8967c8c2e96696424965d3a9f965c9589964c72dd96305e10962f4f26961cab3595ef59af95c7433b95c62ad995ab0d5f959ee858959cb0959599280d957344d09556de689553881e954e4130954d6df69522500394ad781794acc95294872291944dbabc9437159c941fa7229400e2b093da0a2093d89eaf93d611bd939a88829396c2b69395376a939314a693593a8c
  | 7, 31 => 0x9daa7bcd9da09c3f9d8edb049d80284c9d3f16bb9d1c0c8f9d185a189d0f1b609cfcfcb29cf729b79cebfdea9ce2885c9cd9a6239cd5fbe69ccaea789caed7489ca607d99c6d66999c44bee19c35d68f9c0b332f9beeedbd9bea9eb89bd4a9df9bb84b249b9d0d329b8328c99b6f9ad19b5bb1f19b5572649b52b2589b4a7a419b2dce579b1758679aeb76b19abdc1009aa7a1379a8bf7aa9a759f419a6a30ce9a56ee569a43ff869a399e549a31aaa69a24b0be9a23b0e59a1bdc969a09bde899e89b4f99d6d2b399c5d28899c3b57999bcd1b499bc1b5099a4bb02998bebd69965f202995d02aa993a6632991a12f1990ffb6b990fc09798c6cc9598c30bb0
  | 7, 32 => 0xa304b735a2dee76ea2d4e431a2c7477ea2c36356a27497a3a265b29da241d363a23ca965a2391f97a234f10ba22ff8d2a214873fa2066a62a1fead6ca1dbf7f7a1a4abb3a18ed7a9a17dddd8a1746973a16ff5d6a15def42a14856ffa10bf6fba0f982e0a0d26e24a0d176f5a093d74aa09212dfa0855b69a085054fa02f2af2a028cb9ca0230024a01eb416a01e7942a01338aca00eec64a0010c049fffdb5c9ff9b30e9fdd709b9fb5551a9f9de35f9f75beff9f67cab99f1dec7a9f0dd7639f06ad0e9ed42a8b9eab00239ea7db749e7b41be9e63826a9e59eb029e5912e49e56811f9e3bb3879e36b0469e2e0a619e0665df9e04d2e49dfb40999df0b3fb
  | 7, 33 => 0xa6df8e73a6bf7766a6bea662a699bdbfa68144aca67bdec3a67b0d35a6768364a675d689a672bf8ba64cfc65a6484f7fa640a41ca63833fca6375980a612076ea602acd0a5f87e3ba5ef21d7a5d83c3da5cc6a95a5b52466a596fabaa58f85a2a58567cea5773733a55e128ca5561540a5498559a54714f0a54213c6a5375be3a52efb2aa51841d6a4de7bb2a4d35194a4ba8407a49c6728a4862226a45e21e2a4394d06a43152d0a42ac53aa42a80b8a427599ba4234630a406231da3f9a819a3de66afa3c6d6c3a3b90a0fa3b74bbea3a86329a39c9fa5a39c6b8ea39ac362a3633449a3572acaa33be304a336df0da32d150fa317fe4ba30f43b0a307e057
  | 7, 34 => 0xab524d6dab4d924eab42c7e3ab377bdcab375d06ab3462c5ab1ee052ab10a136aaf7e2b6aacb1119aaa6fe6faa96c495aa7e38c9aa76a33baa6baa8baa687f22aa478fe4aa452991aa334d52aa2d23c8aa25f412a9ce7a41a99d21e0a987160ea9744f92a9622045a9601a0fa9536d8da927f774a8fbc35ba8e68456a8d55660a8d53a84a8a22233a89256c4a88c9683a888922ba8614cc7a84a90f6a84315e6a8407fe2a8255610a8210e49a82101fba80feb7fa80cd343a7ff1c7ea7eb83f7a7df1306a7dd0816a7d06981a7cfb304a78974f5a7737c15a76aba66a76199bca75add60a73ad08ca7376a35a7352dc1a71ed3b7a71daad5a7070867a6f8629d
  | 7, 35 => 0xb14211ecb1295a81b11cca9ab0ec7e09b0e89d2fb0e0351cb0cbfc3fb0bd8805b094df54b0443e12b03f37aab03e1077b03b1c5fafedb434afec201eafdef203afbef88aafa72fb9af99e6ccaf894757af78baf6af6a54ceaf56166aaf552038af5232ceaf1e262caf104883af0a244eaef48215aeeef475aee9412baee12d39aeca2e41aea402e0ae9c2f74ae8e3c58ae8ba1cbae6c4ac7ae5f1706ae583cecae49084eae44786dae31a2f6ae1b5fe0adf473f8adce3011adcd7a96adbb0c5badb3d45fadb1d04aad81abe0ad400959ad1aed5facf4fbe3aca5b365ac7060cfac4bb155ac203c81abeb8c4dabea86aeabc39777abae6199aba606b5ab6c3fdb
  | 7, 36 => 0xb58b1f69b57154edb54c23f5b52bb7ccb51f42a6b4fb92f8b4e3df9bb4abb72fb49eb14fb49aea04b4840d22b45bfcccb4576ebcb4552c9db45384a3b426fbacb4265a72b41f3c63b41d2187b4157499b413c523b3f1b570b3a35e02b392fd0bb36c0fb2b366b712b363906db35e9826b34d471eb34c3be7b341a868b33dffa7b33ce522b33c1a95b320141eb317cf0db313de72b3097d2bb2fa44f8b2e9e77ab2cba7deb274a0a9b26d30a4b26ce6c1b26a3914b25bf2acb23c3b1ab22eae67b22ac669b2295fe2b22041a6b21f8971b2069b61b20248e0b1f1e989b1ea3e9eb1d56b86b1bf97c7b19e29acb193fd03b1918fb0b18896bbb158ad0fb14a7814
  | 7, 37 => 0xba47a138ba3e134fba3a7919ba2fc850ba26d3d4ba1aaad3ba0ea356b9f702f7b9cec865b9c6ad7bb9af0ad3b9a70605b9858bbbb9776341b976ee57b95fd050b95bf854b944d23eb9357910b9238bb6b8f8b8d4b8bf2bacb8b4c543b8a563aeb88ec8b7b8835ffeb869ccddb83cd5f6b83cd25bb839de42b7fafb32b7f96484b7d97460b7bed18eb7af3534b7a7f38cb7a1fa73b77ae203b7765d9db757c791b74ee7c5b749d50ab72f4b60b72a0472b70e3c8bb7012f7eb6fad8c9b6e2d1dcb6accce5b6aa4e00b657f013b6423a46b63e8ff7b62bf158b61c00fbb5e5b4aeb5e1844eb5e0fc76b5df9bc7b5ca4c10b5b77e2ab5b461f1b59cf503b5902909
  | 7, 38 => 0xc0a94172c0a7fd53c04efcebc0325228c0324461c02871debfe9728dbfe09626bfd73578bfcca165bf9c7772bf8fc338bf6dea7dbf653cc4bf54316ebf52f044bf3dc324bf28eaf5befb92b4bef9a720bedf663abecd8a39becb0a92beab9042be9f0fa5be780ec6be493629be4929dbbe42d1bbbe390894be159bfbbdda3c2bbd569d44bd48adb8bd3b54e6bd395bcbbd3930fbbd197d31bd0f2ad7bcf80b4bbce40aafbc9eab44bc836479bc7ca571bc6cf34dbc4e049dbbf296b1bbe6e79bbbc7133abbab3150bb6bf353bb67af18bb5f66ffbb35131dbb2bea28bb067030bb0464c0baeaa9b8bae1aa12bad3f0c3ba9c640eba7508cdba5681feba4d6184
  | 7, 39 => 0xc722d832c71fc81ac7190b10c6f48042c68dda08c68acfd0c677c7a3c661e568c648fe89c6303997c6033cefc5fe17acc5f8d762c5dbc5b7c5d82793c5d3a1b6c5cde024c5ca4838c5a264cdc58eebc9c57c39f0c53ef78bc53e0e19c53b428bc52e1fb3c51c6308c4f3c18dc4e8f4d6c4e571b1c4d4be76c4b85152c49270edc46a85ffc46975e9c45b15b3c408b5d9c406c3f6c4009011c3f04a81c3e437a9c3e22da4c37fe0f5c35a0575c33155b1c3248b03c2e7ba3dc298bdd1c243b1a2c23b429cc22b236ac2084a63c1fec366c1c8d6c0c1bcd147c19d6632c1739970c1438dfbc11b76cfc10fd85bc10adb92c0e8f7f2c0e82d6ac0b58cbbc0aa5d7f
  | 7, 40 => 0xcbb2c260cbaa415bcb957383cb7d4e04cb76685acb5c187fcb50d9e6cb5012d4cb3bdd51cb349801cb1a074acafc3a61caeb844ccad7869dcac311e4cac0bd15cabe2c2bca9154bdca826d5aca7f4c12ca799175ca5ff633ca546425ca4e092aca288e20ca286de4ca011952c9fb379ac9f8ee7ac9f3d846c9db7d7cc9d72c23c9bc3cfac99664fac990969fc98e47ffc960fac8c93615f1c8fd7c87c8f133efc8e2cba9c8c9026fc8bad4eec8b74ff0c8a12376c89b3aa8c895a397c866e722c85246a6c8314ce3c82a76fac7f7b09dc7eb7b10c7e9e8bbc7e4a5b2c7dd2a26c7db80e1c7b9162ac7b58e37c78c0d48c78584e3c771ae64c740ca57c72a8082
  | 7, 41 => 0xcffc6687cff6ae01cff609b7cfbd6209cfb83305cfa9f353cf73c5f6cf65523ecf58bf81cf4b37f0cf0e9df1cf0b2d9ecf036915cef74cf6cef2fa75cee3b9f5cee27a34cedaf033ced1b316cec12179ceac863dce9c234ace822d2fce6b0b63ce5e7ad0ce4e34aece333827ce07748ecdfbffc3cdefb0f9cdca2253cdc8ba32cdc18071cdbac8c0cda89e8dcd8b4378cd8357a1cd52d7cdcd43454dcd359d45cd2fe93fcd258cd1cd20b155cd19e6bdcd197cd1cd18a10accf8af74cce560cacce31d9ccce0876eccc205f6ccbf29a0cca892bdcc6f3e37cc67d89bcc5b0663cc46ad02cc414862cc3af3b9cc2a050dcc09ac2ecbef02fbcbea281ccbbcf5ed
  | 7, 42 => 0xd41e742ed417ca0dd40a27d4d3eac63ed3e45aa5d3d9f511d3ccb0abd3cbe778d3ca8f6fd3c70819d3bf8548d3a8e0f7d3776fbbd36d52f2d365510dd362b165d347bebcd338bdb8d31e59f0d2f50777d2e2b363d2d200f6d2ce1507d2c492dcd2a7bf81d28da698d27f40a5d24ac501d248728ed242f8e3d23c8d64d21d77dcd214edcdd20e21eed20d205fd206d0f0d1f8e2cbd1dfabf6d1debf45d1d6f8bfd1d09159d1ce3782d1cce4d6d1c7e360d1bac628d1ba769bd1b2ce9cd1ac10d2d1a0f434d19abbccd17fd6a4d1799b7ed130e37ad10ff778d10c5d89d0fb95a8d0f46623d0cfa936d0af3177d08d0519d06fa9abd0649f16d00d6638d00843b7
  | 7, 43 => 0xd8d69c0bd8c624d8d889276bd8889027d872c7d2d86520c8d86150a3d8428378d841a5abd83420ded8316a54d825bc9ed819ee44d7fdd228d7d7b214d7c2f92cd7bd6d5dd7bcbfb8d7b6e0f7d7b2eb4bd793416cd78a3cebd7809995d77ba68ed779247ad76de780d7560820d740b14bd734ab98d71f4540d719f753d71460e3d70860edd6fd5750d68c1425d6827ea1d632e366d6214e6bd61d569cd61a4d78d5fe0fffd5d51448d5c59bccd5b41e40d5aa7164d5a576d8d59f3e98d57f7a4cd5664aa2d55d9e42d5431cc1d5220327d51552b6d4f23805d4f0f799d4ede90ed4eb7512d4e7b833d4dd6c1dd4b0fdb3d49fd249d466f399d456f126d43a869f
  | 7, 44 => 0xde3eec65de3e5131de109a83ddfe994cddea6151ddb43528dd82a33bdd580b4fdd2cc0f5dd27bf43dd22f5f6dd193586dcf66048dcf61870dcc9e4eedc8da6cedc851221dc7a461adc79afd4dc240b61dc20a30fdc15be7adc0b8b92dc054a56dc018a2adbff3966dbf60804dbebff0fdbe7b0bedbd29b3cdbbe3bcedbb90feadbb6cf20dbb4097bdbaaaeb5dba270bddb94eee6db5dd203db5cefe6db3dab48db27b5cbdb10c29ddae88803da868036da833d93da50bacada2eb777da25f71cda25e44ed9e0ee8ed9d712fdd9c9b650d99b48e8d98f9349d982c8fbd95ef62fd95bb36bd95b6233d94e6c86d93d87e6d939d3b2d8ed77f0d8ed43cdd8e13740
  | 7, 45 => 0xe290007be283c095e2785dd5e27552aee24b8b0ce246bba8e2457242e244b55ee1e4d452e1de2ce3e19e903ae19d28aae1962eb7e17ef874e17a0d17e1783ab4e16bb0c1e1560784e1469ddee1389b3be1208ef4e0b7f111e0a773f2e0a57a9ee0953493e092efd1e08152e8e07f22d5e04d6edde03bd2b0e0209808e010dfbadffb111edfbf6fa0dfbcc83fdfb96348df9ee2fbdf9a4d5adf99d6a4df8942cadf85cadedf73846edf6d264edf313bd3df2a05d4df0b317cdeface85def54073deeb28eddeeaee19dee0faf3ded8f5caded551a2ded34c36dec8c95cde9849e3de97d81dde91cd35de8c5845de89c0d7de7a6e86de644b05de5592d8de49630f
  | 7, 46 => 0xe7feb3ebe7eeb740e7e5d496e7d9daeee7d8ff95e78ddb80e7751ba4e7731eefe7566ab9e75621b1e7483573e730242ae71705cde6fc76ade6f18351e6eba6c8e6e489dbe6d7f775e6d3c175e6cd35a2e6cbe100e6661804e65bb776e64e9498e645bae1e645392be62c6855e626c786e61117a3e604fcffe5e979e2e5e16304e5d8f550e59d96b3e55683a1e54da510e54aa218e542f83be521b1c7e50d18f3e5069ed2e504fe09e502a835e4db98e8e4aea01ae4a9c7bfe4a63fcce4876e55e47b2b3be4726e4ee46f9d76e46f7636e423395be40122d8e3aa1307e38796e2e35b55cee3106e12e30df211e30c55cce2f73a11e2f6e3b1e2ca9982e29557f5
  | 7, 47 => 0xed18df11ed14e65eed105b43eccf9880ecc17a98ec9ca3e1ec9aa4e8ec99ef6dec595ac3ec4ae460ec41d777ec0f049debdf16d9ebdaeb21ebc722e3ebc3d50cebaed3bfeba2ffb4eb9e1ad9eb92801feb7e1f2aeb72283ceb6c59e1eb650627eb6321a8eb5bbcf8eb4c0913eb4a2b07eb406b8feb2fc48eeb222eefeb0a9937eb00fb13eaf82623eab44034ea9c0e9dea8b3a97ea302edeea09f9f7ea074306ea039425e9d791d3e9d0ea74e9c71409e9bf3e73e9bd95f2e9a376e3e9942c9ce9840b59e967877be964c3aee9430aa7e9378b9ce935373ae8f4ce52e8ed160de8e13f4fe8d6a521e8962499e85a7ff3e8538ae5e8336057e818f2fae80761df
  | 7, 48 => 0xf1e2e744f1de31ecf1d1d86bf1d1c126f1ce1097f1c9ade8f1c6b9cff1bc7ddcf198f40df17ff91af17bb13af1784439f16d981ff163ee18f1411580f1350785f11de759f11bdd5df1195156f105a84df0f73096f0d31038f0cebdb7f0be3d76f0b6b375f08df6c6f0857a5ff07b02c5f06388e0f047ce9cf0296f4df009166ef0029d09efdab4f8efd46819efb22ca0ef9dcd6bef8bcdfbef7684e6ef65afc6ef37a9a1ef2e9b0fef1265a0ef0bac81eeea3911eeded143eeca28f2eeb4623aeea09446ee813f2cee60f2f9ee36c9a5ee2f9d1dedf34286edf00c4cede237cbeddbee4dedd56df6edc1dcfeed8d83bded5ab316ed5a8c58ed36436aed25d40d
  | 7, 49 => 0xf70d5716f6ddde78f6a9cb55f667f112f66671a5f651af0df644b462f642186cf635a2a4f61649e1f5f16f3af5ed89eef5e05daef5de2985f5dbf51af5c74da0f5b86f76f5b82fb1f59283b4f5742d7cf54a0a26f541762df53ba919f5373f08f524d273f4fa1d32f4e5306af4e32894f4b349d3f4b303e2f4a423e9f469d60ff46969daf45c02e6f42435d0f4074898f3caa704f3b28264f3a8a818f39b7ee3f396896af39639ddf3733036f37209e4f36047c2f345005ef331bc3ff303696bf3031826f2e80e5df2d02965f2a0f41bf280ddebf27dee33f2691104f25fe280f25261f5f24e026ef23575bcf2348e7ff21bf636f2034dd9f1fe0360f1e406f9
  | 7, 50 => 0xfb80c9c7fb80c386fb6b568bfb50f6a5fb2d2338fb10699bfb0a2f11fafffa33faf397f8fabe92b9fab8a211faa3a2ccfa8be1e5fa56b6befa539350fa4e962dfa2bdd19f9f2d9eef9c44b15f9bea440f9b38880f9ab991ef9963cc4f995223ff98630cef96b7c3af9611aa0f955b00df9552142f9502422f92dd199f914bcf6f901122cf8dbc959f8d06b49f8ca9eb1f8c66d80f8c2cb72f8ad64c8f8a780b5f899af3df8838b25f88186e1f870fe03f8456696f82ecb0cf82e5cddf82ca004f81aa65df8037aa5f7f54a0af7d2af72f7c46fa3f7c43d1bf7bbc091f7bad5e3f79cbb55f7813a1af7712f20f75cf226f75b3d8ef7568747f72878aaf722b89a
  | 7, 51 => 0xffda8dd9ffabd484ffaa18f5ff86098aff65b8ccff58e3f3ff57afedff3d1588ff123350ff0402b5fefdf7f2fef7b384fef50488fef36103fee14d72fedb56c1febbc6acfeaa1dabfea4321afe99a13efe82a7d3fe76d2c8fe554becfe5269ebfe3327c1fe24198cfe03fa46fe035530fdf0164bfdeaed64fdda57b5fdc84390fdbe1e52fdaefc54fda6486cfda51dacfd99ff10fd742f43fd682a30fd676c26fd3ce5b2fd304fcdfd1cc63efd13df5cfcfad091fcecae0dfcbec070fcbd4b15fcae0856fcaa14ddfc8bca0cfc615586fc5b6cf1fc543414fc4e747bfc2de238fc02cecffbe92245fbe62eccfbc60337fbc1bc8dfbbcb1d0fba57992fb88fb78
  | 7, 52 => 0xfffea3a6fff99a19ffdb37d2
  | 8, 0 => 0x1703b38d169f5cd9167ebc1d1658ec56155b070714f312d414c25be714755aa7147387c81439cce4140ddc32132f5a0212b5374512a036a611f546a6116ab8e3116093e1111d5c611101c9f5106602d21044ef600f88aeee0ed133ec0eccb7400db6ae630db3a33c0d95e17e0d83c2d00d2c2e290cf6d6570cd4669f0cd29d6b0c041eab0bedd9ed0bd1405f0b8bbf6b0af1fed60aab76dc0a9f6c030a4a180909d73f8709d69a71097037230907828d08cb2a3508719fb80801277907a389060790ca2a076d9aca07540f0806d33f740626d89104be9b5d0499b2c10426a54103e5727603a5f4b3038f05d202f5fddb01c0cf2f019bcd0d01737d88002f4827
  | 8, 1 => 0x2c33b3742b5379482aa950482aa4095a29e93d1729bc3f2e292e66d928a5bcb427a4a97827928aca26c74c0625e008592595651925029ba324c4815c24ba3ed6249d63ef24923197248349f2241a19e7240356ad23d4986c23937e852358f6eb2205790021a9023c2136416c20bd10b42085ba6f204508b51f96edc61f505e561eb180c41eaec2be1df0a8231dbf2e791dad523a1da3c2791da0f8bb1d42c60e1cc1ea541c7f660e1c3bd1d81c1a73291b9b06e31b6588df1ad3e37a1ab4d5741a52295d1a51558f19edd2a919b15e6819728323196926bf1917953718ed5c0818bc18ae189246be1867ad141803566017c02815179ba5681780280517416487
  | 8, 2 => 0x411da5b740fd5c8940b9cff8408d44063f643da43f521ef63eca17bc3eb72f933eb5e2393e518b853d9f9c853d9cd9ed3d88f5423d7b1e3a3d41059b3d32d0403d084ce73c8ae61d3c79d3023c5cd0913c153f903bcc4b8e3b76d13c3b6b92a33b0612303a9cdd1a39dbea5039559c2f392a1219391c69b538b8fc7338b81301386dc675380b1a5e37a8b67b376a4f69375c328c36aa15773661bf2536209e1535db23933578c84e352b3a5934bd92e334bca48e33e83ed833ac4949335a9b0e3263f9b831c32ec331b30d7c30b17a1b307f0a6530797d6f30452eee2ffd69612f21b87a2f1583e82ee5f83b2ee1b4002dbb214e2d7c3bfb2d6782ad2c9d909e
  | 8, 3 => 0x567ab1f456713ef9564fc87855fdc57d55da7180552f3dc75516b86d5514da2a54f23f9c53fc1e2653ebb6ee53e9ff7853d94335538ed0be532b31af5318e7e352d41b9452c6dafb526f455b52652dd55264f30152377d0751f4736e51646639512e3a105111b38450c1bb7d509cfade5046c4424fed6a864f85907a4f4e6d214f1c75a54ed13bb34d2f3c8a4c50a0f34c02950f4bba97004b36c4a04b0d46544a93910d4a258bc54a0c99e049e5240848a30f48482cc7114716cec646e757da465f78f84621c469455fb1d04541e8484514c0b444aae862449d41de43cb072843a4cbbe43876b204323f83b42ed440f42de0743425dbedd41cd32dd417604ab
  | 8, 4 => 0x6c8cdfa26bd02c766bbf6b7e6b3d020a6afb3f026aeac5db6ad542766a866f276a20792e6a0e5a806999900369904ec9694152886874221a685bd80f67e36ec267af13ba679e3ab867360e8c6722ad006716b47367108e5267103ec5664b1a33664a2e4d655e0be1655be55d6540beb764bb1a68644d15206448c29f6438425e6430b85d63ff7f476371691462a89ff76285b169620d6f8d61b0ce8d619f6a4561318505611f6657608a602b6014a9d06013f4555f6ce3e65eec2d245ee65ec95ebd6c475e471a635c6ed33a5c6c86d75bcd8fcd5b919bb95b8a9b545b7badac5b53dfd65a910ab559bf3e1358bcfd2358871ddb58652e3d56d55ab656a65876
  | 8, 5 => 0x824ebd7681f06d1281a2fbbd816c4ed88130b34b8128f3f380b185228077f719804dee4d801c3ae37fbb0c1d7f82a65d7f2d59fd7f1e4fa97ed5e67c7dc3c7c37db0481d7d57e2b57cc8e7197c3a52057b9abeb87b7c8fb07b4367897ac297f57a98c0657a7938dc7a51c30479ff8fe979fc07f67985c097772f6e9576b73a4776abcfae768e63657663a7c676518918764d3db5764401fc75a337077596bf2d759045d87584e273752fd48174e1c74f749f06a7745985b3742c1b0373ba132f739f2b3973793d2472f58c2c7278be20711403f870e422b070227bd6700149d46fef2b266f36b6b86f1f7e7a6ee55b736ea16f056e3ca8b56d16df326cd46e56
  | 8, 6 => 0x960bbbd995f9626495a70165958aec45956af0e495546bd09542aab1950e425494ffe11f94dbd1b49492ddb294213f9093ffe5d593d86ffd92bd4609928a05769242763791ffdd07917f8e97913e368f911bcb6190dec3a28faa1b9f8f95124e8f0950aa8ea1b5b78e6a85208e349d828e3118c78dfd48df8d8425078cb80d3c8cac4f718c5ba5cf8c53b6888c27a7848b9a7c8c8b3625d88b33f1af8b1d15ca8a7a9a9d89bf9e398969c35588f2ca4188c8f86088c3fb8588a3b6dc8863d05b87abe572877f470c86c36049868acfaf8646d6de861b4d8585db4289859d96c6857f3777855ede988507f4ca842625b584135e9584013fe783490ab082fc9636
  | 8, 7 => 0xabd3209daba7945fab7128a0ab2b8525aa7319c3aa70fe3daa014fa2a9536d8da906a98fa8fdcabba8f48ae1a8aceb64a83403ada7de7870a7420870a6ea9da8a61c3eeda5ef21d7a5dd0329a57263d1a4c9dd97a4c92733a42a80b8a3d3d878a3bebdf8a3ac4ce7a38fee89a304b735a2729855a1ea2ffda185d949a08ce91fa04f7c21a039bc459f574e1a9ee8568d9e9fd4829e34edaf9de979739ddb52d89d717a869d3b975e9c6b500d9bea8a5f9bca85189b87d20b9b237b579a8d182a9a80d3c49a7af97c99d4553f999e3acc991cda3d98c8770b9839f57d97b3be8397a2ad88979476b897941ecf9790a9e096f519d9966e67f096608734964fc4fc
  | 8, 8 => 0xc5164b1ec3827a75c3753fb4c2d474bfc242cba7c2157f87c18ac36bc11b76cfc060a091c026c9e4c016ba9bbfd6d0e9bfa320febebd2cbbbe01f3a8bd95ab3dbd15572dbbe6ae2bbb553d6fbb359065bb32f41dbb25780fbab4727aba6f74b5ba322c81ba2b822db9fc0058b9eea521b96ac126b940c30cb93140c9b8db3bf4b8687b24b806c79fb7794bf6b750509fb6b375dab5f481dbb5e0fc76b4d5fc31b4659c05b413c523b3ef6d88b399a266b35ff266b24f2404b1838f47b158ad0fb14a7c74b141b29ab1295a81b102406bb049ceefb0316723b0049811afabcd08af99e6ccaf359018af1d0a4eae96a897ae08364cadb8d1c0ad70b361ac584a90
  | 8, 9 => 0xddb2f137dc5b1b28dbff73e2db747efcdb2c04c2dae1e332dab6ff36da1f7dc7da067d68da025fd3d99d6794d99ad6ebd80e38fad7c1c93cd749a837d676da41d544585fd48d31c6d428db12d4034cd6d3f99519d3f12e28d3ba0645d35f5289d358ca24d2c7c583d2a90af4d277431ed23eabb7d20f18d0d175aa0ed118e234d111535ad0bc3a17d0ab1f49d087d5e7cf54f589cee4c42bcedaf033ceca0d03ceb7c1d8ce904c00ce16f6e3ce0e84ffcd52d7cdcccd458fcbbcb7cecb694c08caccec61cacb121cca8c625dca5896e9c9ad816cc8f91191c8e27018c7fd48dcc7abb727c77e7691c6dc9e7ac629c73fc613a061c5af49adc5825014c52d073f
  | 8, 10 => 0xf198da04f13196a3f05ab396f029aa86ef2e9b0feecba126eeb98278ee9a4055ee18b783edacebaced820230ed6973f8ed070007ed03ec8becf3ebfdece124ddeccf062fec9f0221ec663512ebf3dd49ebe13684eb8687baeb7d2b56eb6b0ca8eb406b8feb1c83beeacf38b1eace13c6eaac3b0bea5d0618ea36d74ae9f6ba3be9e3dfc4e9b88a37e9972cb9e9877a69e8a9e5dbe892c0b4e7baf5ffe78c552be76e1fb8e7311744e6a45857e6918e0be5f93c5de50d18f3e4ee680be4386609e3cc9162e3963e6de3412cc1e23f800ce2182b15e1f09bdde0b0bd65e042b81ddffd34dddf9a4d5adf5c7d15df35f6a6df1b03fdde7c5035de2570bcddce86ee
  | 8, 11 => 0xff89d50dff257e59ff18459ffee14d72feceb7ccfebb539efe96364ffddc089cfd533e5bfd373359fc4e4806fbcfa734fbadfa39fb3c38d9fabb6945fab21684faa3a2ccf9a8b337f98cef47f8f9194ef8ec2452f8a2ddc1f8350b36f779aaaaf6b00b97f63e7977f46969daf42e45c1f31b7ab4f2c3d571f24622c7
  | 9, 0 => 0xfe971ab2f9554771f56a71faee12c54de5f2c308c708d5a6c43bc065c0a94172bc1d1430b40748eea0e187959437159c8ff96af68302b3d669904ec962a89ff75d017f514e31041e46d9577144efaef6448b5842358f846f196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x641084025d3601632100000002086490080100058c8303002000301c60000400d4028c0c00c020a07180470953200e4000000040908402000001221080400a4a808698100000420c520100290a021a6040000090018804000010801100964c83500a40000108a021a604004000a038c0c00a028a8698100000304842010012a8001c6060000108304804000000c05100801844250030300280a4a1a6040000000000004000010807100800001440a201000008018a402006010d028c0800a228086981760c9058c8400
  | 1 => 0x30886a006060062105400c0c0000182051008018053105300000000501c4020032100038c0c0086190801818000030406201003008680c604000000603880400a62808298180000000c01058c3084a81c80019464d40290000062a80829818018043484302001926420060600001003248040000004071008018831500303001908000c6060060105320c0c000010a42100800004108120100000420144020000104304806320a9a805200001000280e3000031884a006060000000000013b26402c64a000018c41500303
  | 2 => 0x301c4040000085210808006c82a05180000d80281230000000a021a4040000000008404000019003101800004340a20200000a221a4040000000000000004c02a07180000003144c203000000b108404000005502880800001a805101800002040e20300034a418a6000040006038c0c00c020a0718180148501053030000001014402dc0641632100000c421a80181801805210530000200030146060060105028c0d906c02a0520000000008062018c8326a0148000032100038c00006299080181801455010d302
  | 3 => 0x86200400000000002840400c09900318000000510c9202000000018a20200324c8008c00000020009100000954040e300000006a0144040025415038c00000029060901800951040e300000006400440600620c5008c000000000040808001a3201230000000a418a406000011420480c00000000508180000000841010000005024400000000602880800c421a07180000000480620000000001902020063501038c00000010807101000c80080630000000642004060000148304808006082c641800018132012300
  | 4 => 0x4a81c40600000c92108080000298829018000025006202000000b19040600000c8018800000000003080800815210d300000000b20a406000640a048c00000000000002800d8058c830000192a0990600000010003880c004099007180000060381230000000829024060050016434c08000a814071800000043406202000008001c40000000c532080c000000003081000410280e300001024a81c6000000806038c00000d1a80518000000038022010000006190406000000203880c008099007180000c80540e300
  | 5 => 0xb1024000000000104404000001403100000413500a30000000261904060030415038c00000501c091800000021002202000000100c40400000d5028808000021a42101000000000e10100000a61024060026416434c000000000000010000000812200000320b19060000000c502880c00000006208080000450412030002a03014600000000a03880c00c222a60980001802540e300000000301c406000000000000c006402c6498000000430c820300000a60824060006416324c00000028a86901000004000a203
  | 6 => 0x308a6a0260000620c1048c000000102421010000003812200000000b20a4000000041210808004c81c0918000000321002000000064a00406000014041480c00c422a20980000000280e2020018a640246000026441048c000000000428808008101812300000000001c2060006416434c0000001080510100000531052000000c050246000000016434808000000000003000003508120300000828144060010416320c00000100c09180000154040e30000000a40824060062115304c00000000405101000000380a203
  | 7 => 0xa421a404000000201880c006082a05180001193500a3000000064024400000014c14480000000aa09100000410540e300000004080c406000014443480c000029082901801192540e3000018264024600000010540080c00c099005180000060280e3000019001024600000010840080c000021a01101000000180220100310a6a02600006210d018c0000c41820318000000204c820300000828044060032006038c0000ca18a0518000000510c120200000001822020000084048808004a80c07180000003200e203
  | 8 => 0x829904060063115204c000062a0264180000c932012300001900101c60000000c5210804008080c05180000000080e20200310628246000025402038c0000031a805180001842540e30000192609906000063149404c00006c882091800008102812300000008a004406003154c414c00006400c09180000c1520c5300000000100c4000050548314c00000001c03100000004140e20300318a2a026000046481018c00008c12a0718000002028123000000042a0040600304c8018c00000018a071018000034484201
  | 9 => 0x6a80c40400000c540080c002082a05180000000180a20300000050044020032041048c00000021880101801191040a3000000000018202000011500880c000000042081000003500a200001920b19060000064d4028c00000021080100000001040a203000008000c4060060495038c0000c099007180000000000a10200102629906000000000200404000020806900800991040a300000b26a0146000000000204404004080c0518000188434023000000c0b190600000000d03080c0000128071018000051081202
  | 10 => 0xa421a406000000202880c000000c0110180189314c8300002020301c6000005406038c00006c88205180000000540e20300312609906000006416204c0000a4a9060980000002040a2030000000008202002040e048c000000108031010001a5210d3000002a808146000000115320808000101c09180000d82540e3000019264082600000640e048c000000292869010000041009201000000a8244000026416314c0000c4a020518000184454813000031880990600000011513080c00001a820901800190280e300
  | 11 => 0x8000c400003200e048c000060a9086980000c53200230000000a400a4060046481038c00000100c05180000c13200e3000030a4a81c60000154c8038c00004a982071800000042500203000008a8904060006948304c0000ca18205180000950280e300002322081c6000000115008808000000060080801883040e300000000a01c40600654c8038c00008c982641800000031505203000002081c4060045548304c00000502c82980000192500e300001322081c6000020406038c00008c82a07180000000540a203
  | 12 => 0x1026a01460000000060488000000098051018000050105200002026a0146000006416304c00006080c09180000003440620100000001922020003816414c00004c8aa071800000052505203001b22081c600002040a038c0000ca8140718000000324c82030000062804406000000a00880c006499003180000c5504c83000012a6401c600000014420480c00808140718000000450812020012a4081c600003600a038c0000002828290180181520c5300000006a9084040000115310808000021284101000153200e300
  | 13 => 0x4a0824060046415028c00008082a0718000000059012000002a2081c600003040a048c00006402c62980000000540620200000a2012406000014121080800000280510100000038022030010aa021a604000010d43080c00001a8031010000041441203000002a8044060000100028800000002c20901801884344130000000280144020006895038c0000002888490180081058c8300003188a8826000025494038c00006408207180000190590930000000a299040600320d4028c00008082c64180000d80540a300
  | 14 => 0x310a2a0260000204c8048c00000029884901800023500a300000820502460000000140188080000228609010000053505203002326080c60000354d4028c000000028051018000000040101003106281c60000000c9210804000a9900518000000415042020018a0b1906000000148414800006c9020318000000504c8203000040501c600000010942080c000aa120518000181324c8300001b2408246000016415028c00000029028900000c5304c83000030262990600000004c03880c006080c051800000031402201
  | 15 => 0x8a08240400624c1028c00008a9902098000019058c530000192409906000000816414c00000018a42101000590540e30000000640824060030406038c000040a9062980001150540a300000000a81440400620d5104c0000a082c64180000c5414c830000192809906000026416304c00004a99020980000153500a300001026400c600000014430480c0080a9062980000153040a30000000a0a1a4040020415028c00000102c64180000c103812300002026400c6000000108034804008082a051800001905885300
  | 16 => 0x308a4a026000062115314c00006402c82980000005300920300328648146000000144424808000029802901800001500a202001820501c60000000c5028804000012a03101000002348c203001aa64082600000010d40080c00a2a9060980000151040a300003288681460000000c501880400c0a90869800004103812300001320a81c6000062501320c00008c98205180000005200d20300000a0a0a4000026416324c0000000a86410180188514c1300000006280c40600654c8104c00000001204101800005100d203
  | 17 => 0x20a206000000000840c00002908090000000000c8103000006499040000000c503880000001820310100000000c110300000a2902400000000004840c000021203100000000280e200000000101c4000000081018800000021240900000000010d1020000000024200000014831480000000002088100000314c8200000000001c2040000000048408000022a03100000c13500a300000000b082400000011430480c006c90207180001415210d3000000026004406000001630480000641280718000119504c8300
  | 18 => 0xa62124000000006038800000018a409000000043402200000006080c40000000c800880000000000108100000000811030000000082206000010503880000002906090000000000c1102000008098a40000000c9048800000010a01101000003204120000000428044060000085038800000002a051000000000005101000000b190400000009503880000000006208100000204c82000000064982400000000001840c0000000628818000030412200000006a10240000000060288000000004051000000000109103
  | 19 => 0x869904000000016214800000010207100000004048520000000628244000000109008800000021264100000003040a200000006401c400000000042040c00001aa20900000003140a200000008081c400000000043040c000000062881000000008510300000001922040000141320800000028a641000000045481200000004200c4020000000214408000002205100800000540e2000000080814400000010d2048080000000010800000000006100000008688240400001150288000000000860800000000100103
  | 20 => 0x84814400000010d21480800000aa07101800004140220000000828144000000094038800000012a20900000001040e201000008299240600000c132080c000010a6410180000000801020000000090206000000003440c000000064881800003040a2020000064882400000014843480000000000488080000000811020000040824400000008502880000001920710000000454c120000000a6202400000000013040c0000102051000000035085200000004290240000000d52148000000192071018000035041200
  | 21 => 0x1c200000000023040c0000190051018000000101102000000001020600000c1320800000028284900000002140e201000006280440000000d50288000000292609000000035481200000006480c40000001494048000000000840810000004406201000000019020400000c1038800000020264100000000000c10300000000142000000055028800000022a20900000003200a2000000086982400000014d404800000022a64900000001540e200000008080c40000000c5018808000000080080000004540e200
  | 22 => 0x208144020000085320800000002c62900000003440a201000006480c4040000115314800000019203100800004244120000000a090a40000000c9008800000010a03100800000008d10300000648044060000105204800000010207101000001040e202000002081c4000000000130400000019205100000003540a203000000b21a4000000115214800000018a051010000021402200000008481c400000010d104800000019201100800001040620100000849824000000041048800000020a641000000021402201
  | 23 => 0x2081440400000c102880c000010a03101000002140a203000000020a20400001454048000000192409000000031402202000000000a2060000105314800000020264900000004340a200000006481440400000941048000000192051008000021412200000006090840400000850288040000000840800000030485200000006080c4060000081018808000008203101000001040a20000000a09924000000085038808000000020081000000010d10300000629824000000141314800000022a641000000043406200
  | 24 => 0x19220000000004344000000000808800000000105100000006481440600000810288040000000048818000040484201000000009020000000c901880c000002c64900000001540a2030000064804404000004121080400000000688080000414c1203000004080c402000010530480000001220310080000514c1200000008690240000000c103880c000010a05101000002140e203000000b2124000000000424408000021a07100000005050d200000004081c402000000040440c0000102051010000000104102
  | 25 => 0x21440000000006288000000000c8100000000021220000000002044000000000608800000000041100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x641805c16054100500604c0f04811030100180f0380d0300b0280902007018000140400c0200400
  | 5, 1 => 0x44270980d0080b094240882303c210880b04c140101e0042107c200281f0781d070040281306c1a
  | 5, 2 => 0x181307c3704c360d4340cc3203c0f03c130c4260c02f03c2e0b4240042c098160ac120a8290a00f
  | 5, 3 => 0x8041000b0dc06004260040704c0b0fc3e0f4260183c0882e0ec260e80b0100109c0403c0f0e438
  | 5, 4 => 0xcc060dc1f0c40f088300dc490084810406028471181d03c17114440dc431081f00c320280f0a041
  | 5, 5 => 0x8010284e1344c12c1312801
  | 6, 0 => 0x1a0671985a1946418c62178281845a1805f1785d1705b168291645815c561545414c52144500444f
  | 6, 1 => 0x1ec7a0d8791e0771d8751b0741cc1d1c871144581c04f1bc570ec561b86d1586c1686b1a82208869
  | 6, 2 => 0x15c912408f2388d2301522c8a2240a22087018862141f1cc841488301082204672007f0b47e1f47c
  | 6, 3 => 0x2789d018892705b26c5a2687e26498158970dc562585e1f89505c941b04418c921f8930180618092
  | 6, 4 => 0x2bcae2b4062b0062ac79264aa274a916ca829c6c298a5290a3288a11f45324095158652809f25856
  | 6, 5 => 0x2fcbe2308b2d00a2d4bd2acbc0dc6c2bc531b0bb2e8b92e06c2dcb62d4562d0b32b4b22c49c2c053
  | 6, 6 => 0x264cb3045b1b004328c903c5b320c73183718c99314993109730c5e2940604805308b83041f30052
  | 6, 7 => 0x168af158d80105735cd6200ca27c75354d434c28348062649f27cd1340b133cce334cc1d89b0dcad
  | 6, 8 => 0x1b0e235ce11f829380a837cbd0a09f274792e0de374b0370b136c56368d927c060d051334ad044d4
  | 6, 9 => 0x158a61ccec014563ac0427cde3a8af3a45e0a4d9264e13a0d539c6c1445b050e6394c7390792e4e3
  | 6, 10 => 0x3845209cb1164aa3547e3cce3010b737802394f2324f12e4e33c0ef1b0af3b87b27c6509c833b406
  | 6, 11 => 0x3c0043f8fd178373f0b83eca63e8972c0f9248f8044a82086f3dc9f3d8e03a4f5144c725cf409c27
  | 6, 12 => 0x1945709906414ca03ce42e50440c5227c27148b01f1023347e1f8a026d01164a83a50016cff1585c
  | 6, 13 => 0x3f112364124448a4408c3245843cd61c10e2c50d4310b18d0a329090750815d07158d6298020b8cd
  | 6, 14 => 0x3d06539c510511a464ca31d084600245cf51587e0749c1948a334994585c2647e1f87e4551430513
  | 6, 15 => 0x2c52649458014704392448cb8488124847e0892016c5e25d1f2851e474a61491c0d8621f89046ce4
  | 6, 16 => 0x32465168510ed2d4506a19d2c4540f4512b2a016420281a80626c564a85b2812938528228fb49c06
  | 6, 17 => 0x365374d85e0453548c6c2d4d616c6c47c924d0064cc44424684c8634c50501075049303b52f4b856
  | 6, 18 => 0x4b4e13713c158a83f82d0a5334ed32148924e939018562d44b4c87e3b4094e11f01927179050a4e4
  | 6, 19 => 0x50d424f8b40d0a6159414c8992d056270fb149404fcc54f91a1b0e0168064f45f17875334d54141d
  | 6, 20 => 0x52d4a32cde2c4c95247e4c853228d95210551c021b09d5005f3ed16519141589c514cd03d443d48c
  | 6, 21 => 0x54c064f0522a152544b4270b9334795414f5386e148512247c1494d2685b278524bc670b8b52654c
  | 6, 22 => 0x328b118cb156d085681d248275655855ca3229561f87e1b1552c46355095414c926c0447cff33c5a
  | 6, 23 => 0x588ad4588a4505b58438540e332404414060196007465280b7264b357c56578585755c1a0dd144c9
  | 6, 24 => 0x3fcb55ad6a229695a0364b06f59d662c4622d417595601692f195470a09514c6f2d4560296411163
  | 6, 25 => 0x1c49c5bc5a1a0061887518c7b274402295e2c0362d46c170052f56e530b12556d5b05b0751857006
  | 6, 26 => 0x9d4c1bc503605b0196c5c505154645a9041c0ff32536264cd3808c1cd36088595186c149702846c
  | 6, 27 => 0x1852265784bd7745c02518e02c96c18d76208955d5745cc0527d3418c5b3502d5c84418d4a43406
  | 6, 28 => 0x38d72328836017f51d0d5f95a16897148265f4785f0e32c4995ec765c4b8258d91797a4717928067
  | 6, 29 => 0x19d8a27d8916517234044f8b26217161c062f9865d896615843598315982044991645b1cc906049d
  | 6, 30 => 0x5340608990018061b053278a72c47f23cb8048ab2651c63d72638ad634991bc7115d8c194222098b
  | 6, 31 => 0x1f8060483b0eccd62d1f654ed14d8632499280ab16ce70885b264125a99464cb83fc066482208991
  | 6, 32 => 0x270656585f09c5b644c53fd2012ce73b87e19c5663409018bd0f58b4e4263347327c921585230471
  | 6, 33 => 0x2e07c0499e2d19d1b4b726509264f56707e1959b3eccd12c4b334ed668560ed99264562c45266197
  | 6, 34 => 0x695a468ca605c76534064998516c8a1f9a21d058159a10d8f5680c9089902299f5a8c228cd442caa
  | 6, 35 => 0x3dae3088d6b5321b05b54c341945b6b1ab6a85b179a96a0a969c9925499089a6158046003727ca0
  | 6, 36 => 0x89a618c266c4c23a4221f96432590385b04f8171f875219af248ca089a24809f0106c1444462c6c
  | 6, 37 => 0x5f91e2f8a82e028014042c4f026db3228c3299a72c40440ce02d5b231c7e2a86a6786239cb400c9f
  | 6, 38 => 0x5b9a73d07e1b09241026148ff2d560024066dc9c2d46765cad268136d9b54785f03c042c5b416c6c
  | 6, 39 => 0x24091b1bd4790916c940886c3290d2545647dbc6ec176e87c1941147db903c6c2d1b83b422165ae
  | 6, 40 => 0x3fdc12a1b9455a60119e0186826d1c481c029c291f8511486b45c6c2a00433dbf6f86c1445652503
  | 6, 41 => 0x5f89f059162c45a7199e5249b151201a9c538dc4365c37085b3047e3509439c9a51c092819025cc1
  | 6, 42 => 0x364e1275cb0440229856249ca724621943735937018d3720560ed340041271c6f2a1230186732d32
  | 6, 43 => 0x1857741cf09ce0738b414c041ac4b169cd1f08b498994c92f4517e3989f50c9f730737300605806
  | 6, 44 => 0x265d127062500e11ccf73fd05028d175147048cd480e02c5182545f74d34748d62e00647c063a9d1
  | 6, 45 => 0x230173a1d93a89d761d73285a3bd4005dcf018160489f248b401812255d6264e650c7c27dd531c0f
  | 6, 46 => 0x2711469de0019df414531b1de059dd2d5054dc2d77190324b405c161f9db2a1da14cd1359d3018c5
  | 6, 47 => 0x3f1207991f4586b450b3149e53d4aa365e4324fe1b09578d1f0a5e22e0161b1d60046c53456325e1
  | 6, 48 => 0x7c0062652f7bc291accd298b87b8dc7b49f528522712f281ec264377acb8050ff7a9e95fde879d7f
  | 6, 49 => 0x7f0cd3f00422c9b1f1fb04d142a05b7e8bd7e4533f1f87b1a23845b7ddf6299f57d1f37c9f13347e
  | 6, 50 => 0x7fc5b2c505025f27f8d9281f0011fd31d0b249ee0185b568a62716d240f51606a3252e270561d51a
  | 6, 51 => 0x2b205194dc4f1e78107e7c85e15cad4b15380e027ba01801271f87e1f8514585b460fc0885657914
  | 6, 52 => 0x255085a0b582c52075278286c1b20939208450b181d27350b53847c178532289c3fca600e06230c9
  | 6, 53 => 0x8360c09d274815e048b74f19e1616d15c99158d9414e02652601a062651416d0d3808c65c364d853
  | 6, 54 => 0x586d2b6135de12008a014ccd1a4cb8445b018b16b9751649f840d62986a048225e45283d4a5fa0e
  | 6, 55 => 0x866185680c328b12659085c122d4de334632e06c280dc15cd9018c31be1627e1534ca0256141949f
  | 6, 56 => 0x2361f45014018cb878b9874cd19c064810b1f86f8721b670dc1598d0445b8680a0093229e0f148e3
  | 6, 57 => 0x51191268b8148291648a1b08a2653242518390b547c2834e21590055b93c3b620168651589c2e0b5
  | 6, 58 => 0x22a2589131390a601a1e88c92889f262c99158a786d083d4163286c818561cc05334680140625cd6
  | 6, 59 => 0x45918a5326822889c5216d701a47e2406f264ef088d7019904206c2d47e898b7
  | 7, 0 => 0x224068d4528d2338c804334fb8ae312d2300186d8be2e2c22d2262c8aa2b8a87e29856148d42dc53
  | 7, 1 => 0x1b0b42663c8f0564d06d36e3c2545b1b05309c068ed2c324b18ea301b1351fa3965c7e8e2378da30
  | 7, 2 => 0x18581b05608a3c9162b8f24490c6d076421f8cf9045616535900be8f2308fe3e2d0060112c38e3d
  | 7, 3 => 0x7ce454b24c92c122689f0189a928b13724916e3c1b6300190b8b2481ad2c8accf91e301783691899
  | 7, 4 => 0x4d40492a461f8a694e52642511d4fb8ce50224cf08a4f9380627c891d4062986f2c1d82c64d1fa31
  | 7, 5 => 0x186b8ae3b911ce1b07e92e5b2e12c2a8dd96a3e85a59962579587b369201b0cf9563c9505a8b8b1
  | 7, 6 => 0x186d8b24d381350250b8f2349825f3265e96a489746b4d07e4d65c4823690a5827d35110aa9146d
  | 7, 7 => 0x33e558d666994048f2642266301a44325bf018cf8f0561fa628f1d44b06c9047b1ae4e25e611b597
  | 7, 8 => 0x19e6e9b66c0187b8ce5b3466b09e6a018a61b4068fe302246c9522d38c5f33e698f0061fa683b667
  | 7, 9 => 0x9d41d4d52c3507e2986c4d42d928659c62c9d2739ca71962689c24201a4a90a4a33e3f224e39066f
  | 7, 10 => 0x8f8999aa7c4d4dc2c2542c6598e05696e7b9e8994b2798b2779e23f8f8063b6778b2768b8d41b22d
  | 7, 11 => 0x18cf9813c1f87e8fcbf9f85101a348d0b12c4c72986c266591f85a01a3f1b27d1b4b199cb18f07e
  | 7, 12 => 0x2b66425e85049349691f4b09901a8433d97a0c97a08cf9c6818cd351463c9626a31e809b52c9fd35
  | 7, 13 => 0x15a6d372882c4b19790b2980626c5a2f8fb8c0b44d52c1652c05c06018562ddbc9564aa1e5a1fa86
  | 7, 14 => 0x9fe4ba323e05a4b9fa4d265352c45e9c406a2c6c196304b24b2c68a26c06306898ac6d9dc5b8f24e
  | 7, 15 => 0xa4a308ac5a96a2b01a57264a62d12ca466e640b12252690456a388c8f089a40c93306da3e8ea35bc
  | 7, 16 => 0x2c4c99b46d2c42da4c5697a3392a4a9689a8c28e168890592c15a3c65e414d5ad29a71324cf96406
  | 7, 17 => 0x33099a5d35254b8a58954d47e8b8279162c8ae781d4b0178cf2d2369dc061ee95750999a294954fb
  | 7, 18 => 0x580a6954a69fe9c1ae4b4c29b7de8ba6a461c699904828ee8216cb12c63c16a348fe984d66016627
  | 7, 19 => 0xa9118a8c06936a2a865c8ae5a95ea033cfb3729fa7a688ba591bcca2689f3446c924ca92a46a7645
  | 7, 20 => 0x3fe2e37227a98a6a964a942452c4b529ca6018892d62d8c278499349c46c29a3c8fe919dc5a3b4a6
  | 7, 21 => 0x54cad351352986c9c24daa4561b29b90a3b9cea88c8ca9dc064b2820daa7914a61b63c96a5790c06
  | 7, 22 => 0x1b2464825eab2344d4224812c0192c2d47ea39358ed0b018523249a256521482701aab33e78aa8a6
  | 7, 23 => 0xac2438baaf1f92caba509547b3fa6f96a469c056018fb9346c92822ab4a68f8fe8dd5e8ea792de4b
  | 7, 24 => 0x5c6b1687b9dd358b8cf3d6b18ee734d456a9659144221a90b2fc6a910448f934956461f83b4d64a
  | 7, 25 => 0xad0521b551270b48f0dba45084d5358fcb0159abace3490416ac806420561fa58aaa7427cb41fa59
  | 7, 26 => 0xad66c8f2a99564a2c47e1faae3346c38e7d2c6302fa4a1f86c9649a17a3c912709e64ba91269be8e
  | 7, 27 => 0x3823f018992c62f1b07c2245793a2b8bab7a963c8fc6c964061b26a27e52888384d06aad8cc9644b
  | 7, 28 => 0x160896786c4b05a4d2ba33e2aae53595e4a0a6552265a988068ec568f935ab036ae234018dc230b1
  | 7, 29 => 0x950064d52c8ae6f92806af53529abc019352559eaa9184f056a923caee771587e2c65b8cea42c551
  | 7, 30 => 0x88a6678b101a3c27d9eaa47e8fe30a228eaf8a69ac9c33e529d4b19548988a3c270fbacc8a22499
  | 7, 31 => 0x8fe34b0ac199cca024a62b52c924a64b0a6382aeaec444d238b022a2263c8aabf8fc7ba44e38acb1
  | 7, 32 => 0x18892d255226c30180659e569fe3c2a8064d4a6928538ce4a14c89980738fa2b2d222018be05c99
  | 7, 33 => 0x96638b246c8fa4ab205638ca6aa46b1eec7298a68ae85956b392c5a8f28bb189cb164ab128c2d406
  | 7, 34 => 0x57a553a0b192c6d8ae342ba9ca30528f8b79408991aca3523e01634ab9354d0224d4a6158a61591f
  | 7, 35 => 0x4d46c8f059af6ae3246d8c8069592c324b4579352686c2da58ae86d4b0062666e1583b4812c8f0c1
  | 7, 36 => 0x940d1b362ca2ecc306cb05e3e010563eea09646a38c06264590187c1ec560187315d219064b8fca6
  | 7, 37 => 0x3346fb086c1b07592ca64d6458c1349901209c6fb29352663c29a3e088a60199e914aab38119649a
  | 7, 38 => 0x8e8cf382ad91822224098f0286422e8f92c29895b3c5a01a68918a699e6f230fb158b1642860184b
  | 7, 39 => 0xa222db2e3f8c806ad2598c22b4d64b9529a168b12c4890a63b4626a01ad14d4562c006a023398ad0
  | 7, 40 => 0x298c94d534b4a582f8c72662c1589994135980c9018ff4d24aab0cf33c062c23f052469ba8b91a85
  | 7, 41 => 0x33c899192c9a2afb52d325c5b8c13529a719a06b919830764a498cf0183da826405cb49e1352999e
  | 7, 42 => 0x95c52088890886c0186b34465088062564b0ee8001a4642e5998acd15a3e9dc7eaec99299cea8e2c
  | 7, 43 => 0x992d61465a1b6c82c422a3856298c7274a6b564b42e32a686d336301b0cf9663092e5929a94a689c
  | 7, 44 => 0x1eea04d642b5d2c8ccb14b2a04d52c8fa46950061f8dc2c535964e08b6424d4cc3722c9c46c158a7
  | 7, 45 => 0x29a4201a609de628f04b8f23fb34991b23c158b48b2a4738b1b646c47ca614e4a1b6d8298228f8c9
  | 7, 46 => 0x17ede97822a38061b6dd4d4b0aaadc1b0b11b2dbb692c2fa303ec7e018c915a2b9ce3c8f2683d46d
  | 7, 47 => 0xb0406266428f24a019358d0a637006aee7d14aa61b250a12a92f8a68d4898fabbb7e5e29926018b1
  | 7, 48 => 0x20806268cfad901960b101856304068606c4b2e08b2949dc06018b12d00601230336852c51a29806
  | 7, 49 => 0x3362733e3c01ab61b1352252ca46de0191fa380620add1580633cb08c10b1a86b4d452b6a918b652
  | 7, 50 => 0x924dc92a598e06d2c26eb964b8c236266e401a541622e8f06db8c06b893508a848cee18f00667809
  | 7, 51 => 0x1b23e01a469ec9722a3fab2e71b0064623c96e7026535b824a1786d226e1b987c96a898ecb19653c
  | 7, 52 => 0x4d46d42e4101a30966b4195081605b908651b24d2d2429dc22018b11b6918ae6033e308fa8501aad
  | 7, 53 => 0x2546d1b2a1018b001a6e1b260920b16789f8fe8e1b1973ee8c266a129a579c4b11aeb6326b78b2e8
  | 7, 54 => 0x4223fb087e2259033c7ebae5a964069348934499b84b74d6ea906603706c1b06b979bca1ee91d6be
  | 7, 55 => 0x266e04b1358fe3c4d46b1b12c2c66ea64dc018aa39e6f0123f0753515a4192aae8f23301a858cce7
  | 7, 56 => 0x168b14d66842e4a019354b24a6787cbb4dc2e23b4d535bb07eb78fbb8668a24062692c0486d97c6d
  | 7, 57 => 0x1a2cbc2c297a6f1b535bbe2eb205e8c2771799833db6026ee918069523c979bc29a42a1cb74d5ce
  | 7, 58 => 0x1f89529a5a97e9f2c68bbc63401a363b45aa307e49a6e8d2428f8999365e2246c8ee3c8acca0586c
  | 7, 59 => 0xb964abd06c1f99ea8ef33268c8d6f22664d8f05f964fb1b40497a6d65cd1018c9226e18c2899c09a
  | 7, 60 => 0x904b438ccfad0b4950c94b06c1449f8ee4131c06964892c52c9540638e22350899280601a2e4fccf
  | 7, 61 => 0xbd645a662b4b08a1b0043823c92a9c15a342d23c3ec972c46b3822f01a2b9f49927cb1089351fa5e
  | 7, 62 => 0x38cfbbe062bd06c8f09bbde7a370b18f25809e77a1812298fb4b2358f49901a38bda441acfb2686d
  | 7, 63 => 0x9b0069b4651683633c1da38061f935ab45a33e3cbe6418b8ca4d4b12d0a616a2b524bf1b62f4b23c
  | 7, 64 => 0x96efc9089a9a0958b09aa66fb1f935be86b168060107e9341629e4d01a8c9089915a3c8ec6d088cf
  | 7, 65 => 0x372cf8f4bf1b2e58b9972c64daea312defe8acc88c26c8fe5501a9497afd33c9a2c67dbda348b126
  | 7, 66 => 0x1b0cf4d06d228564c23c01aad110cf8eecb33c12a80269299e1595e8b8561b49fb686c0188929a6c
  | 7, 67 => 0x4d46b298564d11f29a42928064d42229e5f3063b937018cf00498953ecc99de778ed1f2e2f4bfe30
  | 7, 68 => 0xa3806922719a92c3f8a61b06d8b2339153501a7d65e348f135ade551ce591592c8bec216e709063c
  | 7, 69 => 0x92e608da34158b1afc062d22f346584d0cf964b18f0cf1f895ac85e8fee0ba0562319e33c8c9b230
  | 7, 70 => 0x8b4892d43b928a6965358ac7e2323c2c6420b6c21b12c33e8c01b0326a45a38993ec2232828b7b02
  | 7, 71 => 0x4d62f2e24529997ba00638cd11692a372591ad2c99c8c226558b0f78da9f1b23f8c06c4d5359625a
  | 7, 72 => 0x8fd351b452aaa302686c298fe019358ac569923c8fc6c2c40616a46af93c91691aa806226c73705b
  | 7, 73 => 0x2c4be91b0595c06059352562e92a598f23cae92c8acb12c52099630a3a55914b14d4568d30433c73
  | 7, 74 => 0x1a8fb7dc75b04288c0068c19e8cd082665a90806a7c9f9fa778ae3f16c069ec899a2c2aa12c12e2b
  | 7, 75 => 0xb0a078e0998c257acc6c208999e5342264a1587b8b406a38dc38e3ca8e2c918068ac5ba463b15a91
  | 7, 76 => 0x8aca6a3a3f9ee78aa0b49b889c16414d4b08ba3e1b2ba2a87e4b22bc185632655266579be557e69a
  | 7, 77 => 0x2c46b9c25797b07ae8cf33c892263e63ebb9d8993465529ac12d09a993079164b4d633a3a341f805
  | 7, 78 => 0xac69bbc0c916a5830452c28521f8aa267098f0b8a323e8f3088a934af85a370994d4068fe998f8b4
  | 7, 79 => 0xc152c2322c92cfbbd1672724dc1c8979c6c2d0069286c33495018cf3355e2c6d64b0111586c29a3c
  | 7, 80 => 0x9c2a831e3434646c2d948cccf158561b4dc1f0289787c8aa302c4e3224ed3505a91a779685615934
  | 7, 81 => 0xbc30c01a46aaa3f9aacf162e814e58934584d4a60da6416a8e018b1988b50a4b133e6a9659e146e1
  | 7, 82 => 0x38ce7158068d2424b22b2664a9e30db2e703447b4d534c00224d23ca9154298a6030b48ad351b097
  | 7, 83 => 0x960069c4cfa4e5e2c15e4d6440170e16c991b6774f06db745626e6a4d1c0019411b2461f8064d4a6
  | 7, 84 => 0x96668c47102c0592d28e4d632110dc90ae822a6229a7315a4bb1ed62c64bc3ca61ac8a964061613c
  | 7, 85 => 0x2c6a12549590e3e01a3e2c535a906705d2c8b1351b05a2263e33eacaa9a3b3c0938eaf22673a6856
  | 7, 86 => 0x18069810b9f4b5044a62564a8fcb4b86672c46d9806f32675a2e3042c6d2c4a6914b18fcdb8546b
  | 7, 87 => 0x978999aac761535928a6642a329a3f159342986c1b06a15aab9dce30189f91aad01851a21909662b
  | 7, 88 => 0x16a93bc07e8fa480a59e1b46cc4e8e8ac9c1b7124d67433ee80a0891fa559890b402f23805a8ac06
  | 7, 89 => 0x370064d6301fa779bd2c92b148d22b2980615856a6a3b9d632019181fa3826652928b1aa135aa0fb
  | 7, 90 => 0xc540695e469df17ad1b82568e1ce3c1be4a8f2ae8d2774d48ac58cf4d50b29b15a20b84b0999c85f
  | 7, 91 => 0x4b0dc304b08fd3596889ada8e224528f2558c12ca908901a7401b0ca3a75bc873928b4904068f0cf
  | 7, 92 => 0x1688919e5e01634018cf8f8998c456918991b63b018a632ab63b5cc8c0c93362dace6802535a219e
  | 7, 93 => 0x8fe3c2252c9285aab499beaca2d49b20a3cad2871ac04a668614ee08b47c8ba568f86d914b1c54b1
  | 7, 94 => 0x5606d9ed359a006088b193499ba00614c6c29a3842e6a2c4a629a3e1609b2fa5509e8ac14061b63b
  | 7, 95 => 0x1b255b3c6c4824a8d03b0466f8f8063246aad852266468ad341b677422489a20e3928c2c2b5a6d35
  | 7, 96 => 0x2993529a8a8b056966e52c65e9287e264fb4d489018b1254501fa4215a2fabebac629a4d1358f11f
  | 7, 97 => 0x9a3079b8d11eccf9de2e0a5358fe461b4fb2088901406a824ac647e33ca72a8061aa3b92c6d26489
  | 7, 98 => 0x1f89a4b26d2c53412e5e97acf9063e01a3c420a69ec29c68228f99e01a3c1ad2a8a89d8ae5536ca7
  | 7, 99 => 0x168b12986ca8c0617e6a95cdc2c49a17c99a323465c062c63033cb439e5999d2ca68b414a446786d
  | 7, 100 => 0x4d6338f87e26a2eab099b864b01aa04b23c1ac11964dc3723b1b5bc1b24615a7349a2e33c899b9d2
  | 7, 101 => 0x195354b2a98ee8b4d23c9bcb495c6d018562786d498069ea4a2645b158068ce2e908db96597bc285
  | 7, 102 => 0xa8c992866e9dc9b9d65c8f40601b1c2c4891f87e4d46d17c5623e60299359642201b1b96e3ab3e41
  | 7, 103 => 0x9b535a286b39e6a2264297a5e4d4062723f264c716889a4535226482980a8f2f01b09a96646982be
  | 7, 104 => 0x2cd1b24b
  | 8, 0 => 0x33f228f2abc723cc8f2201a648e2abc752c2c7219a86c8aca62c72099126aff1f018069931ec7664
  | 8, 1 => 0xa328c8bc5649a57992ab29a57c8806c8cbe918a62c645c90062987eafcb14b22f1b324c88d1c831f
  | 8, 2 => 0xaac89298a601935c8e549c4cfc732399722298b12c6ab2c6592c665c93212c4a622489c831d29a71
  | 8, 3 => 0x88899963f267242c71e3471faae91c7456afe91c9b22c86bfc90bec70b1c96ab8f07ec7b219c22d
  | 8, 4 => 0x2c4b11b65929b202c489afca6c962fa326f990a6c7265aaca6c9aabc8b1ec73211b406aff25afe2f
  | 8, 5 => 0x4b0569bebf01b22c822d8c2309600665ca6c96bfaaf23962658be648f0b1c931e95d35c793529935
  | 8, 6 => 0x18064b264c8f262c724298062c4b1aff25c98b1aff209162fc77239ab1fc9a3099324257242c406
  | 8, 7 => 0x264064d62fc732301b1f2c597c971e9c2bf9ab249526a15aabc90a62c406c90a633eab2c67101b20
  | 8, 8 => 0x298891b66401a38298061fabfc82ab2d0cf15a3f298cf8c31f15b24c8b1d2c63e15aab298e34d726
  | 8, 9 => 0xafe452c71fc762d29a2d01b2038c56aacb195c06264b195c5ac9664c800601a4629b248f80629a46
  | 8, 10 => 0x2c7251b32401b1c994bec9895c78068f2abc88068ae3cc86bfc926ac787bc8f25158b1c74a629b22
  | 8, 11 => 0x1b6bfc771e2c46d01b1c29b21c966f01a6f298a6c9abf01a2fc8ca6950a6afcb12c406298a61b31d
  | 8, 12 => 0x2c4064b3238ae2b01abf158a6c70b19971e8b46c962ab298b1c83214b0a6018b1c9a3c266ab99322
  | 8, 13 => 0x2c6bf2c4a69671f2c72415a2f990892c4b1a33242c4a6c70d129a652c6ab01abf15b26c84068bd2c
  | 8, 14 => 0x33eaba47201b29129b1dc8e6fc7264996719c526aaf25018a6c86452c46d9171e15b20298b1c7a38
  | 8, 15 => 0x992ab2c7240192c29a2b2f806c9b1dc90b19c22f9c07eafc22aff2333f2429a2fc7ccf345354d71d
  | 8, 16 => 0x8f321c9895c965822535c8806953232c63faaebfaff208fc06c90a6c747e22489c7c06c872038c56
  | 8, 17 => 0x9c0a6c7265c7ebfaac992c7212c7204d406299972c724c7324aac0699630018b1c90a6aae71c76ab
  | 8, 18 => 0x4b05ac8535c966a1b5972c4b19672422489c868cc707e29b1f2d12caaf25aaf21c88b12c4b1c8f26
  | 8, 19 => 0x918b11fb1e2c4b4aff2401b222c47b018cf1ef26c7cb12c406c731d01abf997258f29129aab4b0a6
  | 8, 20 => 0x2c638c92bfafe38aae2f498568b4a6018cf018b12c40615b24c885a95c061b0b1afcb1018a6c9726
  | 8, 21 => 0xc806c15b1d4b0e3c731e994994d4a629b228f099aaf268f8a629a8c01b218f86d1eca629a599606d
  | 8, 22 => 0x254950a6264a601b1fc90b18bf1fafcb19bca68bc6d158a68fc0601822c8f1e0187ec7e30c90b1
  | 9, 0 => 0x158b11585615856298b1158561580629806158b115856158b12c45601856298a6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 3 => checkCutEntry dom_47 roots_47 8 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 5 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 6 => checkCutEntry dom_29 roots_29 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
private theorem z5_224 : ∀ i, 224 ≤ i → i < 230 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 224 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 230 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224))))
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
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1321 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 1312 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1321 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 z6_256) (range_split z6_272 (range_split z6_288 z6_304))))) (range_split (range_split (range_split (range_split z6_320 z6_336) (range_split z6_352 (range_split z6_368 z6_384))) (range_split (range_split z6_400 z6_416) (range_split z6_432 (range_split z6_448 z6_464)))) (range_split (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544))) (range_split (range_split z6_560 (range_split z6_576 z6_592)) (range_split z6_608 (range_split z6_624 z6_640)))))) (range_split (range_split (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720))) (range_split (range_split z6_736 z6_752) (range_split z6_768 (range_split z6_784 z6_800)))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 (range_split z6_864 z6_880))) (range_split (range_split z6_896 (range_split z6_912 z6_928)) (range_split z6_944 (range_split z6_960 z6_976))))) (range_split (range_split (range_split (range_split z6_992 z6_1008) (range_split z6_1024 (range_split z6_1040 z6_1056))) (range_split (range_split z6_1072 z6_1088) (range_split z6_1104 (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 z6_1168) (range_split z6_1184 (range_split z6_1200 z6_1216))) (range_split (range_split z6_1232 (range_split z6_1248 z6_1264)) (range_split z6_1280 (range_split z6_1296 z6_1312)))))))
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
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1499 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1488 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1499 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 (range_split z7_384 z7_400)) (range_split z7_416 (range_split z7_432 z7_448))) (range_split (range_split z7_464 (range_split z7_480 z7_496)) (range_split z7_512 (range_split z7_528 z7_544)))) (range_split (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))) (range_split (range_split z7_656 (range_split z7_672 z7_688)) (range_split z7_704 (range_split z7_720 z7_736)))))) (range_split (range_split (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 (range_split z7_848 z7_864)) (range_split z7_880 (range_split z7_896 z7_912)))) (range_split (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 (range_split z7_1040 z7_1056)) (range_split z7_1072 (range_split z7_1088 z7_1104))))) (range_split (range_split (range_split (range_split z7_1120 (range_split z7_1136 z7_1152)) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296)))) (range_split (range_split (range_split z7_1312 (range_split z7_1328 z7_1344)) (range_split z7_1360 (range_split z7_1376 z7_1392))) (range_split (range_split z7_1408 (range_split z7_1424 z7_1440)) (range_split z7_1456 (range_split z7_1472 z7_1488)))))))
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
private theorem z8_320 : ∀ i, 320 ≤ i → i < 321 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 320 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 321 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 21 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 5 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 21 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (12667534888883994623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [4, 1]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129355__k11_aux

theorem PEqualNP.Outside.V_meta_129355__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12667534888883994623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12667534888883994623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129355__k11_aux.upper, PEqualNP.Outside.V_meta_129355__k11_aux.lower⟩
