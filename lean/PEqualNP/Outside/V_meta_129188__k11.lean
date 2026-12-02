import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129188__k11_aux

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

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0x66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee66ee
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x6ee06ee06ee06ee06ee06ee06ee06ee06ee06ee06ee06ee06ee06ee06ee06ee
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaafaaa0aaa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfccc0cccfccc0cccfccc0cccfccc0cccfccc0cccfccc0cccfccc0cccfccc0ccc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x76ee06ee76ee06ee76ee06ee76ee06ee76ee06ee76ee06ee76ee06ee76ee06ee
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffff06ee76ee06eeffff06ee76ee06eeffff06ee76ee06eeffff06ee76ee06ee
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_11
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (11, 3), (8, 9), (8, 10), (11, 9), (11, 10)]
def r1sG : List Nat := [0, 0, 11, 8, 8, 11, 11]
def r2sG : List Nat := [1, 2, 3, 9, 10, 9, 10]
def mpG : Nat := 0x7f
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb4d3d6e8767389af183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0000fc0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x749b30d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3203c9f321b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2807ade16a9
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 9, 13)] (by decide +kernel) (by decide +kernel) low_11

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 1), (4, 5), (13, 5), (8, 9), (13, 9), (12, 28), (13, 29), (16, 17), (20, 21), (20, 28), (24, 25), (24, 28)]
def r1sG : List Nat := [0, 4, 13, 8, 13, 12, 13, 16, 20, 20, 24, 24]
def r2sG : List Nat := [1, 5, 5, 9, 9, 28, 29, 17, 21, 28, 25, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [14349703905537]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd91bd93f
  | 4, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300c0c0c0c33330000c000c0022222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7c376f80074054
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe78b66fe0a605df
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 5 := S_29.noCircuit

def isoMv_30 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (11, 3), (4, 5), (4, 6), (13, 5), (14, 6), (15, 7), (8, 9), (8, 10), (11, 9), (13, 9), (11, 10), (14, 10), (12, 28), (13, 29), (14, 30), (16, 17), (16, 18), (27, 19), (20, 21), (20, 22), (20, 28), (31, 23), (24, 25), (24, 26), (24, 28), (27, 25), (27, 26), (31, 29), (31, 30)]
def r1sG : List Nat := [0, 0, 11, 4, 4, 13, 14, 15, 8, 8, 11, 13, 11, 14, 12, 13, 14, 16, 16, 27, 20, 20, 20, 31, 24, 24, 24, 27, 27, 31, 31]
def r2sG : List Nat := [1, 2, 3, 5, 6, 5, 6, 7, 9, 10, 9, 9, 10, 10, 28, 29, 30, 17, 18, 19, 21, 22, 28, 23, 25, 26, 28, 25, 26, 29, 30]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 3
  | 4 => 186
  | 5 => 1469
  | 6 => 1895
  | 7 => 407
  | 8 => 26
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7d79e438692bcfb15f9a7dfe
  | 4, 0 => 0x41157cf140c584b74089d0b63e113da03b45d6043b1c624c398ab2df38ea520338a3a68836a210c8365518143650c35b364de3723600cb213599e3ad30b997d02f666ba22ddb40b22db047c32ccf57112b706f9029b30d91299b4b1628738b3027a1cba02773ad7b2230c5d51ed4058a1dd49e101d03f2571ab75ebc1aaaa6b918dac03f18891bec17f385e317698049162941b7148922421435ddf613c283aa13764e6011eb6ebc1163b5a71137c6c710ca23a910aec7790ff2a5260f9858a00eee818f0e25fd400df065df0d2e37950c3e937b0b95b73f0a1364660923c9430882acee0798e694059ed1a1044ffb0d03c33de1036143aa01086cd700b3ed21
  | 4, 1 => 0x8e1104978da899cd8a3c83d68a2fa9528769a4da81cf0427800eba2d7f837aac7f47f75e7f34c32f7d57d8cb7c2fe4a07ba7ea467aa615ba79e8d9f97864016778288fff756575cb7427db9e739f1bbb72e4f2a26ee9a0886c7d3ce16be9eef46bd29feb6af2a8b86a985c326a610d87696a631968334f7067e1d01963ec75bd608bae255e61473c5d75d1815c1e5d345b92313059765833593f8fe657c2fb0857b5aaca5701ab05567b1d0e56078f80533c176352d668ea51907a56517d2b4a513114ad507fdb1b4f5e61c24d1b32324c4de59d4b9c36c64b596fc54b15758949fb3f9a4918924d44a0aa3a448096c84403a63c42e67990425cd40241472e5c
  | 4, 2 => 0xf96cfff5f8f21d53f7cc95e5f30b9239f256d6b6f1898a21f0575037ebef20f5ea8a673be9a0c256e5c5753ae269af42e1d4409fdf5dbf79deefd3f1dddf4b0cdccf0e8fdb38b569d777954bd6d4c612d4c04b94d3d10e4fd1b9c8f7d07375e8cda94e1ec744696cc6931cfac13183d7bdf67b8bbc23e5a1ba0828a8b4c235feb403eb62b2cd1d04b09a0485ad4d24c6aa9ece0fa9fc6bdfa5c9d6b5a455a5a5a244c4b4a20cce24a0bbc34aa0b62ef59ec21f9c9ebb04f29e7bc2e49e7227629b457aa893fb065692bb41c191ad45629150c6ed9100ceb390e3dcb5906d1cb490255da38e6065a3
  | 5, 0 => 0x80e01c5080a0a0807f11d8406ca054706ab8ab606a67d73066de701064a7bf8063fd312063613850634283205fd2e0f05d8c70b05c506b505ac7e0f05a68a88059fdfa005961ca5057d085005750e7b05413bbb052da049052d101605289ecd04bfb48a047bc7f3044269cd0437cb12043649af04298f1e03dbbd7203d62bfc039dddba038bc5380354166a032e4c6702f6c7fb02e0a18002d39cd502c869ba028c28ed026b1b4b02468649022a06d2021b0c7a020f93d6020c0d1501f1297d01b33a720195b02c017ea9cd0153356a014288fb013a846901067c0c00e1d1e100cd3cef00bdace700ae977500acacc1006c2aca005412270027d79700133a15
  | 5, 1 => 0xee85a5f0ee1bfd80ecafb3f0eb1cf260e7dfd580e6c83b40e425f3a0e3d9c3d0e2510a80e145d250e1076140e0ae49e0dc07dda0da295790d7774cd0d51c2c30d37a1130d1f6b200cfc36010ce849070ce3ebb20c7d3b6a0c71fe630c5967a90c47ec5e0c3ac9150c39d32b0c365eb10c17d6880bff9ec20be2ff9d0baf0e790bab56430b7399970b23c34d0af493e30af0a3410abeabb40ab9c7030a55b5ba0a4bb7a70a1031000a0fd65a0a094c250a0471f709f5ae2e09f2374309d1f87209b7a9f9097bda5a09091d1108e6724208dde0f008d8015408c964ce08bfc5aa08beeedb087b1dd70873633a086ae9ce08618ca508525ef40818bbb608136004
  | 5, 2 => 0x17d2b7f717bf042d17ac2d6f179a0ab61785fdf41764285e174b287f1717da86170044ca16bb999a16a1927c168398bf1652ade2164c8f2a161d85be161cc444160d3bd615f86f3e15f6a04215d708f515a6a808156b80ab1522d70d1502474814c5123114a4bf51149f6341144dd237142e13001420f34314189a6b1407744313ff38a713e4569013de1ac613b69d8c13906be1138b40d0138708211379a5ec13459e7e133cec3212ebde5e12e7812412cde30a12cb95e7122c4ec811ba65121164e2e9114dd45511354ac51134ef2110eda8e310a5190910614805101af4510fe773950fcc33910fbb47250fac38920faaf3ac0f1073af0f0d8ccd0ee9ff42
  | 5, 3 => 0x1f23a5b61f17ceb51eeec1101eb9493e1eb2f7b31eab9c1c1e996f3c1e8ed9761e671a551e4bea3a1e4bc68e1e3a14cb1e32b9581e07c6481dd1b43a1dbd33231dbbc0c31db73dbe1d9e8ce81d8dadc91d85073f1d367a851d0409161d029bac1cf2a9811ce5aa081ce1e5741cc7a9991c6211371c355fb61c33feee1c1d27f01bcbe60d1bc5ac2d1bb8894f1b999b8b1b311f2f1b28fcef1ae126f51ab53b591ab055091a8d8fdd1a65431f1a5bac591a5807861a56b5d41a2f86931a21fb251a1fd7d419e0f13419df1d0b1992a77e196d18a91951f4991950c3f719118f4f18c0ded418bad70718a16a32187717dc184bbcd318323cea17ed24a517d82a71
  | 5, 4 => 0x2657cc0826512470264e5381263b3e1e2639187d262eee052615eb3b25e942c725e63e2625c6f21025a9d87125a1eaf1259f926a2586c3c1257e58312571e0fd2532cbae251066d8250f7deb24fe987124e8c5da249349ab247a5e532434bac6242a66192406296a23cc967823a28e43237fc5b923775b2e23702a382352163d232fcd7f2317495d23021e0322e40f5e22c7512322b698dc229add2f228801be227a5c4e22380984222db5382204ebf021ddbcfe21bab696219e38eb2198a64d217910d22154a44c214aa00c21316cc02124729520b4fce120b254bf20a38ebd204d0c90201de585200d9b281fe098be1f92579d1f87dcae1f74e6011f62ed0c
  | 5, 5 => 0x2e10e5d82e095fa52db9676b2daeef8e2da2906d2d7f9de02d2c4de12d0a17ab2ca7ac082c91411a2c42e0902c23b9192c123da02c048beb2bcc01092ba486e32b77087b2b7586f02b643d692b584f6c2b23f9292b1f978a2b1ba08c2b0cce202afadbfa2ae9b5832ad951052ac41ad42abc45ac2a9e03512a7929102a78cee32a5e93082a529e272a4e949f2a3ccd2129ad8ea629980572297346f029590b1529585e5828eab03128bf11b628be0e7428ac9fee287079ac280bc1a528034ded27da0fa927c8468427b9bfe1278d35fe27368ac827337772272f99e927114ec826ffc62626e76a8526de380e26d5316626cf77b826cdd29926c62747265ec2ec
  | 5, 6 => 0x37717d1b37550275374d877a3712330836d89f243658c74c362966ee3627e7b03614d63e3610e05d360c86a93607cc9d35a8f86a358909ec3554502c352deccf350b187c34f234e534eb0cb93479926f3477745d345851633445162233abbfee3337c3bb32e2a10d327d53ad3263e089325f533e3257108a32334c6d31d4a13d31c8fb2331b4143d31b04dc5317a275631347ec830f2f01f30930bc1306ff6c0306dd11f30595549302720d7301127352fd976202fd8f48d2fd85bf32fce59c92fc68a752fc60f8f2fa8aad92f7e618f2f79f0462f6879122f5c028b2f58b29f2f47fa582eb98a1b2e84b78e2e6eede62e6bdf342e2e49152e29117d2e129470
  | 5, 7 => 0x3ffd2ec43fe8c90b3fbdc28e3fb3b1923fa299a73f9b53ee3f6ecf663f3fd11e3f009e363ef0b4ba3eac2cff3eabd5db3e8d0a053e5bdda13e453eaf3e07ef053e01e4753dde796e3dbf7d6c3db5b9183da161773d88b0413d84519b3d5169863d4e1b5f3d3a7a5a3cfa9bc13c98f6893c6b5a0b3c5b39773c4dd8923c1b61d13bb13f123b3690a73b0929283ae89e573ada12323ad086133a4be5593a03126b39d0079939c745d639b31a3139aea8e8399e36ba3990bb2d398316f5393695b939331ebb38f3503138dc9ae438c038d038a4c60338a3a688387948d0386a329e3863d213385c361738474d1237e9b0e837bbec9637b4568237a3143c3781ddda
  | 5, 8 => 0x4859243f483cf8be48393784483343e747ce92b547c09d6a47a3ecbc47a3b5e24797d532476d8b3f4736fb8146f01be246b42c2046a4c486469915ee468550674673343346336c08462cb66046134468460d1e30460775eb45e5f7b445c2d00c458088004566479544a9e4c34482e91a4480d80c446fcb824459ec8943ba04cf43a9872d439498ba4393fe12438eceb64363066d4350c7b64344a0804325047c4300cf7c42a4ecff4290eeb942710249422e780f41cb24ac41c391c441aea7f541a357ff419c79f84194ff274169f5cd4151846f40def6414096f0724089d0b6406bc6844042caec402d77404013ae334011840e400ad22040034a283ffd8c01
  | 5, 9 => 0x51b43aa751ac7870518c6952515cdd4a50e3d77150cc731650b7e87f50b0146550acb2d450a275e9505cba9a5059d65f4ffcaedd4fedb36d4fe715154fd838f54fc7e1b54f3b8ea34f237c164f146b9a4ede11a14ed383dc4ec806734e6d6a054e6509ec4e3fd5504e3c4f314e34b97b4dfa1e074d97bf0f4d81a6104d1b32324d1555084d0603ef4cf5c9754cc076bd4cbed8bc4c74cf334c2e076a4c1ccbc74bd1329a4b9a77df4b962ffe4b8d56584b7695974ad8c72c4ac220864a9345f14a8b120d4a87b3414a52372e4a4866d54a25def649f68f6049f4b2c249cbdbd649422d934938d71c48fb4ca948f2355948e08e7d48dc0e6e48b1400248909643
  | 5, 10 => 0x5a1ad27959eba97d59ca138c599670f359805d3159342b2e58ab278758a222a75888fe24585ab11e5828985e580ab8e457fe10df57954a12578ecc01576b5bad572a821757122d3156f8fd8156f2f2f156c7cdee56ae30a156aa052456a2d99556a19861567b1d0e5674c9ae563abf355615c92d55ff116155f80b6455f50c0255a8132a557de93d552015eb5502516454cd34bc54b6ff8454b69b1354a3efa05466a2d954354e38542a125154171fcb53f9558e53e04f4a53ab846e53978ca5537d71b8533f53595321f8735312f689530495af5303072252e3179452a84ab45281d74e5257be55523a3b585231df14523039ba5211e97c51f217cb51eb3bd9
  | 5, 11 => 0x63ec75bd63e26fd063de0ffd63dbb46963d4686e639277966384703463520781633f921d63058f6962ffd8f462df2bf562868bef620f4ab96207c0b161f99b7e61e0879e61da3403617b758b609b9ce060884cd55ff5046c5fc012ae5f5f3cc45f39ac305f01ed5e5edffa5e5ed8a8425e777b2a5e5d9f935e47cf1d5e407e805e2e0e305e2782f05e0bbb295df7d6e35dd4514c5db20b0f5dad751d5d7538ed5d38ecde5cf50ba25cf12d0f5ccea5265cb5351e5ca862035c9060755c8958085c8785235c7f5d1e5c79cf715c47fc185c40683b5c378ce95c2bd1e95c1a4c9c5bdf7fbc5bc2d2115b8762595b85d0415ad45d9c5a6e5c495a4edc965a23ed0e
  | 5, 12 => 0x6c37d5ca6c1935136c0a28a76bf4b0126bef7a996beb10696bda165d6bba306d6bb02e2d6b6c81886b56b9b96b55bb936b437afe6b0137bc6af382c46a943b576a8c4e5e6a33bb986a2c34c469f4a5236973ed89697116d469552d97693cb9626933e934690b30ed68ff9c8a68f74c4e68ad106b6896902868783a4c6870e1386828421268249c14679965ac6769a2276766317c671772186714db3467035dc866ed376366e75a0766ac8af066a54ba7668425db661705286614385e65f072cc65c6e9d265bf5f6265a62902656f6728654167bb65389472653254e86505fd0664f241ab64ef2ee664d2776d64a2ebb56423d6296423992e63f3ec2f63ee832d
  | 5, 13 => 0x750a4f0274d939a374b8a30474aed26a74ad3d1774a1cc06748452c774345a8d7431494873c5b7d573bc8d7e739f1bbb739a316c7331dff6731e8d69731cf6f172e1e7bc72ccfeb772c57f8172a599da72551c23724b4d5471efddc47178e63b714d3da671269e6e70f1642670ea084870b4faaa70a16bec704fc55f7037492d7029fa0b700214f06fda01d16fc857ed6fb7990e6faf9f0a6f8ff47a6f8f33436f5c4d3c6ed028396ecd84356ec195f66ebb94b86ea2f9f56e8aa6df6e88e4176e88144c6e6990696e60b4916e3cd7326e28a4d16dff4aab6dc950c46db088ab6d815a236d3d2b536d19ae516d198b7e6d08dc236cc253c26c80d4f86c3a66b6
  | 5, 14 => 0x7dfdf7c67dbee1377db6a3447d85ee187d8156c47d6698987d50e6be7d385bc17d348e407d16a05e7c9ded287c848eb17c5ccf197c59b9697c50d6517c3424507c1cd9537c18fe157c0348ef7be23f117be095a37bcb8e1f7b5ee5b17b5232887b0f69fe7af93e4e7ae5d3f57ab2c07b7a6c01cf7a04eb6179e8d9f979e457ac7973af9c794dc51d791cfaaf78f4f4bc78ae500d788da0aa787fa464786b77d9786400ca782f91487829c82678288fff77740c3a775c6d007723c6897706db9276dfae3976cc2ca576bb7c5576acb56d7699839d76717d1376499bdf7634b2107627ffe1760eceff75ebc95875d415aa75611ce67539084d75252f53751cfa8d
  | 5, 15 => 0x887f3970881d284b87f9822887f9173a87e2c9e0878a9fca872e54cf86b612f68656418f863629b68597ca658547d22b852e270b8515425e84b029ac848241db8443efe083b89fcf83a816b0836ef26683570b8e833681e182feda1b82eb140782c5df6b82bbd55482a255b982a0307b825e80c8823ed5a78207b02b81f8074b81d4e1dc81ca81da81bcad2681bb9fae81b86c0e818c0e0a8121350f80da54c480bba19380b27ada80b26a2a80aee47f80a2d5e2809b275d8097fb01806ba9597f837aac7f302d437f1c9ccd7f153c757eb81b8c7eb804577eaa5c0a7e9d90967e8c38287e7fd0217e7eeceb7e7cd6097e7abcdd7e48f6ef7e33e1af7e1753c5
  | 5, 16 => 0x94cb525194b1b69894742b5c93de30ae93bfb64b9377cc86934ddfa49327d44c92facfca92f1dabb92ce54269240badf91b6ef7091a35b7d916f6861916069929159a101913ee4ec9138b0e5911e6ee491166a9090f3a39e90c67256909fc3b39081c901906589d790255da38fe7a63f8fbd16668f8ff6ec8f694f228f45e7fa8f231d1c8f1956e88eceff6d8ec93c6b8e7f07338e71b3988e5be3568e155a348dd719758d1575518d14db958cd607478cd20fdc8cc867e98cb458b88c73ab6d8c14d61c8c108d008bb985008b58921f8b0efae58a44aaf68a2dd0fb89c105ad899f6306899876338980f73e896e463d891d641f88e5a9ba88933442887f5fa9
  | 5, 17 => 0xa10ccdcea106df13a0d9033ca0c2ce8ca0831305a07e20e7a07aba2d9fbcb6859f74e08b9f73ead99f71c3b29f670ed19f44bf6e9ef2c0389ed9e27a9e17094e9da57b379d80c56d9d7968139d4fc8a59cf6eb539ce947019bc2353e9b77efe79b14bd5f9b0ffb189ada4d799a8a592c9a5fc62f9a3504ff99e50cc599e09b7c99c5a12999b85f03997114ce98f44b6e98d5991c98bb071598a2bb83988bdb359862e086985093e497d9446b97d598c697b959cd9765405e972fae68971318df9711b4ab970c960a96d60c7296c320a5969b57c2968dcacc9657ddc69618619195e4c05495bdd301958642c0952d7f2d951717729511b8409500ef2094dfd446
  | 5, 18 => 0xb294342ab2084342b12a56fcb0b49506b09f4321b0669fbeb0664d1bafd61644afd5f0b7af5004edaec5d283ae92e597ae511d1fae34927cae2b6e2fae0d740dadc9b1a3adc47694ad881b03ad518aa2ad147481acd248bfacb1d505aca94a63ac03252eabfa1655abda1800abc6c313ab957915ab8ce5adab8421b4ab73a24cab59875faaae09fcaa94d91aaa8b7b4caa35850daa0162dca911d49ca9029886a8ed0941a8b26c47a843525ba8429799a8381612a7a4155ca70cab4ea6d5b928a6d1576fa68cb6eda65af893a5c0e79aa5532d75a53322baa4afcbb7a41a559aa3a677f2a37453d2a2e93f42a2e216cba2c2e14da2aeaeeca19a0cb3a13b60fc
  | 5, 19 => 0xbd8b7666bd823ea9bd6f13d0bd2e9931bc9b8d81bc51d0edbc179f83bbffebd0bbd68a6fbbcb9ddabb86586abb787fc1bb74ba01bb42aad1bb3c1d11bb288787bb16bf9bbad9e609ba1dd480ba0e9a90b9cddc46b9bb4911b9b43126b911111db8be2910b8bdc1cdb8948b16b88d72feb877ccd4b84492dcb75c04b3b7263a96b7114530b6f2da11b6e4beb9b6c6e689b67e1166b6729c71b6430ea5b6007880b5b08046b5a73f2ab57e6abdb541abaeb5387445b51d72abb4f1b374b4ccf5a7b4ba018bb47eea9db46a0951b45ede9fb403eb62b3f53e57b3c53155b3a2a6e8b35ba2ccb3239ab1b3121259b2fc514eb2e8228cb2d806eeb2b9ebcab2b747c2
  | 5, 20 => 0xce1c5171cda94e1ecc5f4e86cc288d5acc0db219cbaf6331cba92002cb9feb7ecb3b33b6cb2161ddcaeb3b7ccac86255caa75e71caa19528ca59f7c2c9d11d02c99f4c2bc99d218dc97e6e93c96d8d10c8f803e9c8ed4b0bc8840feec8731909c7d96873c796179ac7912bc1c780d9e5c745629bc63a727fc6296598c5ec7b77c5491d62c5187af9c4a530c6c458fe6bc4160107c3a5add0c3550988c34ce748c305114ec2e68addc2dd4d63c2ab95a0c28d3df7c25f87aac23e4030c225acc6c20fd13fc20ade26c203feaec1fc036fc1b40674c11c768fbfb7e79abfb61603bf2595a6bf0e8a02bef387bfbebc32c5be495a22be470fc8be126d87bdf45058
  | 5, 21 => 0xe0ed599fe04ccd2edfdf917adfc7c81cdf816a28def8d255deefff79decffd31ddfcd2dfdddf4b0cdd2352b7dcb2933edc3535e9dc0239e1dbe01f22dba4eacfdb50640cdb006bd2daf199bbda8ff4b0da164a40d9d93790d9ba7acdd9b92cd5d87c584fd84d5417d7cc9532d7c1e243d791cc6dd77c9cf8d777954bd75cf582d7364d39d728fef8d722e779d6e9d303d6c4db18d6b1a691d6ad0bd9d54e30c9d5327dc7d5042b02d47c9e04d47a02cfd45bf823d4283eefd3f9f4f4d390c259d31bef01d2a2299ad2a00568d23141c4d1e23fe9d1ae1e17d19247afd1133626d0fcf8c0d0e2b68ad01353dbcf23b07fcec2d567ce95602ace5a9765ce4567f0
  | 5, 22 => 0xfe24b7f6fe0478aefdf3972bfd19cc2bfc9bd33cfbf672c5fbe7c704fb5fbc08fb3e9ad8faa86f7bf9d82500f823005df777d842f774aba0f6625ee2f576b93ef486bbd6f483970ff40267a6f3dff807f3bc81eaf37991daf2f94630f2d36393f1a8e3eaf17c41b5f147f8eef0bbccaff0a0eff8f00c6285efdba39bef651149ef00a320eeec1b23eea3a62ced86d8f8ec99aefbebcd7186eaf8a68cea0f94dfe952ffc2e8fefd24e8aa1bdae87c9191e871809ee856c2bee84a2839e8273481e69633dde61bce54e5d979d1e55ae719e4a5ad91e4a35dd7e4745584e4251acae2eacd54e29d66a5e279bf3be172f44ce1050ba7
  | 6, 0 => 0x55409fa05237d17051c01440517f4bd0508c39b04e68f9104c5b04a04ac2ffe049871030496729d048f4957048c1d04043c24ca042f0bce042dd5da040cdda20407a18803ed241e03d827db03d62bfc03c62172038a760703370b75033350e5032e4c6703254368031d9c1702f920e902f6769802de3ed202d39cd502b281bb029aafff0292e66d0283bb610280f063025ffa9d022a06d2021ab5e7020c0d1501fab9ea019d2ee6019c5a750195b02c0192aad6017b2eea0163770500f7b9a500ec9e3600e3120700dfd25500c6839e00b2a1590080bcb50061e38c005eefe6005ec42300377be60032d15c002ac1740027d797002140e500123c0f0000846c
  | 6, 1 => 0x9dee10309dd5f8809d43ae409c96b1c09c4ccf509c39a7809c259b109b5186e09880e96098359140974d4bb0938c3f1091764ea0904989009000cea08e4a38308cd2c8408c5fc8308beeedb08bbd92b08a0ed4a0890cd08088c8229087b1dd7087b0db0086945a30854358808525ef4084bb882083235a3082f08e2082655440810eba207f5eb1507cc9f4307c0faa807942d490752e6ef074b16f90736c062071a56d206efd96a06bee04006b02638067cf54106755d7306602dfe06525fae0642b826063becaa06345db5063034fb0626599c0619abba060de8970608a86305f836bd05e3baf605df0b8505d5cf5e05b2c95705a3788d05855a80057dc99d
  | 6, 2 => 0xf0d163e0f0a69570ef5c6fd0ef46d2c0edcab7f0eb9470e0eb1934b0ea5cec30e97e0e60e6c83b40e5bc2b20e4cd1600e44cfee0e3a9bb30e1076140e0ae49e0df4d7b40ddb4a700dc07dda0db3e8d50db03f730d94723f0d80fba70d7846bd0d6be9a80d59fc0a0d3a34280d1e92700d02b7ca0cc8dd620c94b33f0c6790470c5fb18f0c57b3560c4c92100c3b303a0c3ac9150c26e3200c1535fc0c14f5d50bc198860ba2cece0b4b2d6b0b0b6d960b05db300b04c0d00afd82840af5befd0aea6c850ae759fb0addd8b70ad9dba80ac11fb80a921cc00a71277e0a6110d40a60b3610a5a15d80a48b9b00a2eeead0a1251eb0a09a33009f7608009e2bbbd
  | 6, 3 => 0x14b338b414a74cdf14a24d1e1480f49f147fb58f1463a74f144dd2371440916314392a991434b78c1433403014258ec51424f73514218113141be86d1406f3c513f0992913a99bce13711278136dc1661359a394135041bc133a6b631337f341130e56bd1301e52612fd38ce12f3b78a12d4cf7512cd842912b8615112a81bdc1286439112809793127846ee12564ce21216bbfc1201859111c8e5eb11c4836511b0f68811ac64ea11aaf72311929912115afee91131f015111e1dd510f82fb010d02a8710bb4004109d0e9c108c470f1050a71010325b81102916810fe263470f8373670f6258eb0f5d0e780f347ce20f265e1d0f246be70f151cdd0f14f673
  | 6, 4 => 0x19b345501986042f197e4e85197366b71951a3321916787a18ed9e0918dce77e18a69778189da5cf18906699187f0d681867c24b1856cf7a1853528f184a452f18035a5517f89e0017e28e2a17e1c8d317d8bf0b17ac2d6f17a8e170179ccf12179ca4fd1792c8a71791d0991782da56178118521770d76f175e7a86175449901742444c173153cf171bb45e170ac58716f24c1216e0048016dcd82d167f9671166c11a6164c8f2a163457641614ba9015fd83de15de9e5b15d708f515b8324715b6393315b4877f159373ec1578c5de157282eb15575dff1540263815397972152a45d11523aed814fd117914fbbb4614f3645614ef78f114e17f6b14c18a7d
  | 6, 5 => 0x1ea518591e8bef141e869cd11e69702e1e5a47671e3c589f1e3bac671e33f1491e1c22f51e190f321dfffae11dedd7871dec60651de130e21dcee7cf1dbbc0c31d85073f1d7d509c1d6dbd741d6c0d851d39514a1d1c39c61d19de2e1d029bac1d010e751cfc40d91cdb4bfb1cc7a9991cb304fc1ca642361c9ff0f71c6b95021c5b69bd1bf7b3ff1bb5ea671b999b8b1b8e33141b8933b41b6f9ca41b6957791b578f6c1b55d9db1b4de6391b311f2f1b2a0e221b2261851b13165d1b0231801aff86531ae9aed11ae80f541ae4c97a1ae1f09c1ae126f51ad06eae1a8428731a6c6a671a57a7821a0e1e011a017b3719f7eb2f19e0f13419cb95a419c0731a
  | 6, 6 => 0x245240ba243c5d79243665a4241cb7b22404385c23df3a6623d2dba623c7602023a5782023a1d14b2372253e23706506236f8275233db99a2316471122f7a82222f1a5af22ebff2922de71be22c5a1b522b77649227029e222262aa0221be99c221a68b121f952f621ed4c0f21ed36e921d8dc5021d187b421bab69621b1db4421a6895d2180da6d21773b2e2176fcee21660fa5215f04ed2150dd97214dd7df212fd943212704b42115b8de20f08970209624932075e4d520528c4820517ce6204e41f820462c59202d27e0200ba569200ae3ce1fe940211f9db1c61f86e7691f7a65621f5ee5a51f578faf1f52ab141f33bf081eed030f1edbe74e1ebffd38
  | 6, 7 => 0x290cc5f128febe8f28d3472a28c7924328c0a7b628bbb60628ae69ed289e87ba289c95072866e182283a92522829bb3f2815e9842806214e27f05d3727e4231227da0fa927d05d1227cf6a4f27ba270627b9bfe1279535542786fdf7277970d0274801af2729d2b42724a1d3271589ef270347cb26d4a99926b5479226aa21042696c9d92683fb59267f62a3267f5f1a267c5f24264f9a5c262f66e0262e66162621d695261dd0b2261ab9cd25e76a2f25e304ae25e1205725c401ca25b71e3c259fc8c3259d6aed2565d7d125566b302554d964254f218d251e67732517e5922515df9724ea0f9224e830f624cb56f324a3f6c224a0348424818a1824806042
  | 6, 8 => 0x2eb642ba2eb4e6b62ea1a60e2e9aa8242e9a8ca62e96f7ee2e81b44c2e6b1e462e6406cf2e440af22e3ae20c2e322e792e2fcfe22e0b8d202e099d422da2906d2d6eed902d5d72692d5ca2672d4c01ff2d4a72622d3f83a12d2c60c42d24ee4e2d0491a12cfc09c52cef8b672ce584b82c9a21ca2c8825602c4ec3cc2c41d92b2c1ec3872bf1e0f12bee805f2bbc57212ba71cdc2ba3d6cf2b911d912b42ebdb2b277ef32b0e19942b0390432b00d0ed2affe55d2ae9b5832ab52ec12aab4cad2aa85f2e2a7929102a72925e2a529e272a44ecd82a060f3429d597f229d57b0529c3318f29afc61329a354c3297ffbfb29590b15294742622921530729109ff0
  | 6, 9 => 0x34a74b0034a0cbf634650026344cfe7a34333bdf341abc953414ebf1340a509433eec38a3361118e33284f943326fb973315315032f3ca5832e6fb1b32e0fbd832d7035d32d3405c32b3381132a50cd2328501553235091b322c2703321bd09f3214d03d31faa9a731f6b43331bba533319386a43187586831847ca13182cd6d317b710e316b436a31347ec831077d353100485330e4b5d730d4b2b630a9151d30a4ab1b3097d8483084056f3082bf35306ff6c0306dd11f3057c001301336a33005b71f2fe62ccb2fd44b0c2fcf1b162fc33e692facb0e42f9634912f90b5d52f7e16752f74ce902f61f1a42f541d1e2f2dcf392f2115aa2eeaa05e2ed06dfa
  | 6, 10 => 0x39dd637b39bd2dd139b3aa6439b31a3139aea8e839ae5ff139a987323995f31d398e074e398d6b41396c74f2395e67b7395462873938a8d5391cb616391c7cb8391a552638e9325f38d448ec38c0c70e38bd2d7b38b94b3a38acc75538a3a6883899dbd3388d54ec388860883874da31385c361738584ab238474d123824e1f73810802237bd159037b45682376c07f4375e32e03759a6f03758a0b83754094336b3bc0f369b4312366dd7753663c3d5364af2613641278f3628c2c036233901361bba473618b4f13609956235c768fb35ba468e35b5e6c535a803f9359c7ee435733b123571e9f43554502c3546ebef352f2a30352342d835128af234ade1b2
  | 6, 11 => 0x3fc1772f3fbdc28e3f785c973f7076a03f40ca6a3f3fd11e3f04b6753f04b5ad3eb4bd733e8d0a053e8876823e4d06af3e0d4ad33e09632f3dfaed473dbece0c3daaf50d3da0d34f3d9a5dd23d8944ba3d867f143d67fb903d63f0773d3d24ed3d30655c3d26f7653d1eaeed3d0117cb3cf96d553cbda1333cb171303c96f5bd3c940be03c72d8c53c4f4f863c372f6f3c22e08b3c15c8033bfb161f3bf07ac23bb57c343bb221af3b89773b3b6583fa3b49ff043b3db3a93b20789e3b1c99b43b0cbf523b0397a63b006b533ad9d10c3acca17a3acc90ea3ac830313ab48a483ab073193aa6b79b3a85e1593a83acfa3a4b07763a3a6fc13a33b4c03a03126b
  | 6, 12 => 0x47dfadaf47ad376f47a95bcd4779c1a5470d064d46ec485246912e3846359f65462fcec145e5f7b445e029f045db850f45bd03da45913821457eb7a6456d0ba045413fe7453db2ea4525b754452318b74501ea4f44ce56ea44b8659c4478d07444686d6244648fab445f6f7a445df9d14436478f441e8c294413a47143f9deaf43c48c8843aa7602435ad26e433e5672432ca48e432808d3430e50b54304844942e90c8b42da884a429af6de42973adb4290eeb9428d035441f0a53841cd0b3641a49c8b41a3ec6e4188c1e541790f1f414e29f740fdbf6140a33cfc409c6424409afff0407e9c10405958674047e86d4029b3d93ff9a3b23fe00d1e3fd9bb9f
  | 6, 13 => 0x4dd78f054dc7e76c4dc0d3ee4da435f84d97bf0f4d8796cb4d73a8244d67988a4d3e39b44d2fc3374d23afea4d0a25b34ceab9e34c9e8fca4c7b51494c71d22d4c4e97904c4122e34c3917544c2ed2744bf12aa94bed142d4bd22be64bd1329a4bb056664badc7c14b78b0174b6e0de54b464f2b4af7a11e4af656f14ad7f59e4ac220864aa78e7f4a9ac4ab4a8ba5e14a732d824a6571454a50a71f4a4875344a4868b34a3802ca49f33c6049851081496eec13492891044928573949256d5c48fdad4348fa91e048e08e7d48ce0ab348909643488c779b4881dc3e4875d3e04852e153484ddcdf483ca7a7482fa5e9482544d747f930a847f71c9347f58014
  | 6, 14 => 0x55c6356e55ac9802556f7f58554f6acd550d7fce54f4385d54ea5b395493a5435460db79545bae0e54296b6453fe4ce053f9558e53b9c923538d037852f8ecac52c700e152c1303d52be1fcc528be3cb528799f5526f622f523093155221ae8b51ebccc751b5d46851b2966951aefe8d51a0a84d51824af4516bb423511a87ca50d0b09350ba09095096caee50870c935080b85950743564505e32f45051f0285041d6d25029ad595015d017500a7aab4fef61944fc5d7dd4fb7294a4fb1bf8a4fb0e8634fb0183d4faf070a4f95e5c54f6731104f5e53984f55fac04f39512e4ee958f44ec806734eb590ae4eb146584e54ed4b4e308bdf4e18b1994dd79d91
  | 6, 15 => 0x5c9f45c45c6c68ce5c6152335c5739595c56672d5c4f4d8a5c3d6f005c3401e65c2dad305befb5145be8f3495be3b72f5bd389845bcabeb55b9ff3515b8951e65b85d0415b056cbe5b0569355ae14f485ad882045ab570fb5a6dc4235a30a7915a288e6659f696eb59c0120a59bdc1af599defad5982f688597019ad5966f184595f6189593f1a0d59300b65592ff1465920724f5911564658fdc3c458f5288158ef21d358dff90c58c905b058c15e0c58a222a7588eb70058618538582b823b581fdb7857a841e257a41dad579d537857791dc5574d5b3e573d8064572d3d6a572a82175719400b57048efe5640c0b1562d394b56004d8f55e50f0855dd4111
  | 6, 16 => 0x655e10cb6554e91f653ad061650a0f8a64ab24e464a41e316492d763645b2caa643c915b642eb4f463f4caac63f4c9f463f3ec2f63debcba63cd866a63b4076c639803ab63534e5162eb936362c36fa2629b9b29628f69c0626c702a623f718661c3901461c0daf561b06b0961af845961952c5d616ac5b360f37a9160debdc660c0382e60a495d3609daab8609d83a9600bac9f5ff411525fd200bc5fb4c41f5faf4cd75fa419185f5f5b205f4f81485f4aa6075f4795795f4332a65f3ff98c5f25078f5f23aa925f12d6095ed8a8425ec37a3c5e434cd05e2e75555e2e0e305e10735c5dcb39365d91efa65d6197275d3e4bb25d2650f05cf6f3ef5ca73193
  | 6, 17 => 0x6dd999856dccef076d50ea206d3c52a36d1fe5ee6d1f6a6b6d065b786d01d0e26d017e506cdb4d8a6cc4e70f6cbf40b06cab018b6c84ff456c778f316c37d5ca6c2bf6446c1540406c10cd336bdc07836bb50c0e6b9f7b706b8784d76ad94e756ac923626aa999d06a6259386a5c9ab26a4e82cf6a4b84626a3262896a14ae5169b5a437698d0c2f698a9095694132df693f61486925c4b468db6d0268d445576874cda5683154cd68281ba967e22dbf679d2b4c677445a1674d492867035dc866ff259f66f5d4c366e75a0766d4102c66bd75ec66960ad56686a542664208c66614385e6607ba0066017b2965d67acc65c55ca465ba88e365b1934865868292
  | 6, 18 => 0x7635c57e760eceff760250a175f403fa75d4341275a40bc0757e6a6475611ce675407d35751eb6f1751566f17504a62b74f8dff8748954437449aafa74498c66742c4fc973eb4b3a734be3597331ef8273131420730ba4ea72d9b26772cb48ca72bf78a372a599da72769650724fc8537234ab51713d109070f8e2e070cdf2d770a8eaa6708b90a470317b6970256d756fef906a6fd0091f6fc3bdc46f94649d6f92c96d6f86756e6f7cf4df6f7717e56f71e89e6f422c1a6f367d346f2ed5236f2cfca56f0dd68d6ef093736eea95d06edffa736ed2028c6eca9dac6ec079dc6e9a9d966e9002396e708f1a6e52ac4a6e28a4d16e106d0b6dfd2ce96de7fdbd
  | 6, 19 => 0x7f2d989a7f0f2a6c7ef5786d7ef39ffb7eb2c1617e33855d7e2bb0037e12d7a97de543687dbee1377dba5e407db5bc987da1c2f37d6698987d62ad337d3134ca7d1a010c7d16a05e7d12b4f97d0bd08f7cfbddfb7cad49567cab4ef27c7b8a2f7c77ae277c6365397c5e6bc47c43110c7c17f2a37c0e738a7bebd14b7be04e037ba6faa57b551c657b47ce557b3b81147b3a8f197b2acea17af0c72d7ac6224a7aa5e9a77a6c01cf7a17423c79e457ac79d9cce879ca64a479c74a0279829f04796b444779251f16790fcc1b78d526dc78171e5777ec505977d957d07778f39b776c9f9c771ca762770f4e3f76c323a676a6a40a7695953a7687c65c764585d5
  | 6, 20 => 0x885f6abb885948768852e2f6884c0c6788100bdb87a6389387930d7b874429e7872e54cf8713c2c88703813086e0acd486b13141869fc5648681984f8671d6e285b41e1c85ad9f7d859b2726855da74385505a078535a5c5851dafd98508766b84e2082984c5da1d848f2d80840a551783fe011883c3385383ae08de83aab2ee8385623783777dd983409da783380586832d0336832851d282c2594c82bab03882abb2fc82a0307b82941f7e828aa175827ee24d825e80c8822f41f281f6ad4781d69f5c81d1deb1819bda9f8161e53681549f8a80fab9d680af5cd180a2d5e280731e488070f81a7ffc9fb27fd7942e7f95d5887f50da1f7f482aa17f2e133d
  | 6, 21 => 0x90c3385090bab8e790ba0c01909cdcb5906ac0ad906589d78fd3afd88fd2eb7e8fa338c98f95943d8f8b3ae18edf0e588ebad20d8e8f73028e878f0f8e71b3988e5405218e3f7ac88d7d06828d7b329c8d62fad68d56f94e8d14c11b8d05ac678d0267a78cf513d48cf300d58ceea0998cb4ff0c8cabab228ca5e5938ca00cef8c9106238c8d19dd8c6754258bf165c88bd362c38b91934b8b86d9e98b67ce0b8b3df0ee8b27804a8b225d3c8b191c6c8b16202d8afddda28ae2c06f8acfdfff8abd117f8a89be958a76a4e48a4bbfbc8a43345a8a162a8289c874a889a9734e8998e6f2891a9e158915e1088912677388c9cc3288c0f0ca887fc6ce887f5fa9
  | 6, 22 => 0x99c03c8199b3e28599a5b10599800215997d9f7d9934b364992a284c98b79c06989ce8d798993a0a983789b197eb6dde97a18fab978b99849785e30f97855c6d972c110c970c960a9709895796e9d2bd96dc18d296b4274f96af805e96a2d67c9683b4a596648c2995bfd2c3957a8dac9532bcb39530690a94faeb4994f5a95e94eaa9f294cdb9819458a067943c432893d58b6393ca239a93c603a793bfb64b93a52444939c72a99398e0249387205f930daa7892ed4ba092a4d7e892568ff7924fe664923bd7069235988792132a4391ee814d91c3320991b2ef0f91ad2c7691a35b7d919d904b918f9d7c918884ad917369a59115123790f272e990da3b23
  | 6, 23 => 0xa44ef804a4302ab2a3c83635a3affe6fa373bda2a365cc1fa34fdd95a3368cc4a31deeefa2f36650a2df275aa2d8b665a2b4cda4a2aeaeeca28a1009a288ad07a27861ada25fa3a0a24f5adfa23f864ca2390c89a2384aeea1b4d1a4a1944176a18c4cc5a15f1afda12336cca106df13a0f7cb34a09032c2a083fa08a0831305a07aba2da0691387a0448d3da0403a88a029f2869fed01919fdbc5ae9fac758f9f5f58909f12f8d89f0004839ee91bf49ee863539eca748b9ea170819e99dd669e7a7c519e39b9119dd731c59db788b79d7373099cf6eb539c4c4a2b9bfaa1d09be82abf9bd872909b9004309b7f0a529b383dea9acea3769ab69df19a0a0043
  | 6, 24 => 0xb32780e6b2e1873cb2d15bf1b2b9ebcab2a1f9c7b21b48f4b2098cfab1a00b27b12d12abb11b2fb4b0d4c319b0cb377ab0a9ddf1b084cadfb068492cb059e5b7b03e20e4af9e23cbaf6a956eaf462f20af065395aebc3a59ae1f35c8ae08a91fadf59f28adc5e35fad99ae17ad6508b7ad476770ad147481ac37a8b8ab4eba27ab15da7faaae09fcaa94d91aaa68734caa392350aa36928faa226dcaaa187b12a9f9b51ba99623bba985995fa9462b81a92b74f9a8961eb0a8832d17a82ffce6a8106bcea7e004aca7b89cd3a7b7f99da79e9a32a75eb3a0a74582bea6f93009a6d1576fa6ba2748a671209aa5aef854a55f001aa51dde64a4e4dd69a4ce50bc
  | 6, 25 => 0xbf335b43be2b1ae5bdeb9dcbbd9b16aabd2f62d5bce62531bc9688f7bc7db09dbc4daddcbc3ae2e6bc2f8547bb48c827baf8cfedbad71f9aba6b7f67ba33a998ba240f09ba1dd480ba1b872dba034279b9ff81bdb9e3b15eb9cddc46b9b88c03b9b4ebf6b9b34a3fb99cf09cb91f48aab8752a0bb835eec8b830bd09b82e20cbb7f1043eb7ebe12fb7d187dab7c8edd9b7ae5bedb790d9c6b7818fa0b740ba53b7285fd4b7263a96b70b8c48b6efed57b6ce7e24b6ca84ccb6c68947b67e85eab617019cb5eed34db5bcd675b539d295b53566ecb504667db4f70235b4830305b3ebbbb7b3d90978b3d6e43ab3d37313b3848d44b36b98bbb34153fdb334e455
  | 6, 26 => 0xccbd3011cc75cdf5cc6047d2cc5f4e86cc4ae8cdcc3fe421cc086570cbeb4a79cbc0e5bacb90755ccb5fecc8cb09bec0cac63017caa75e71ca60e90cca10c0f8c9b38948c9267799c91a9387c9192637c90ff82ac8fe3146c8bc31c7c8a119fac83c62cac81824bbc803a936c7ea6afac7e8ac7bc79a72c0c64c1802c6296598c6178718c602508fc5c818f4c5876883c522e6d0c4cc4f5fc4abb28fc3550988c32912cac30efed3c305114ec2da0f3cc28034c9c274cb66c2449abac219d3c6c1d68886c1c9db8cc15dd4f2c0b782a9c06f7163c0633995c056389cc005b32cbfde204abfd276f7bfcbeb1bbfc20f00bfb5baf2bf9be436bf8eec64bf8e2810
  | 6, 27 => 0xde35b014dda96389dd42dbd0dd354d7fdce56ee9dce55545dc9626cfdc6d8ec7dc52fbdedc1af4aadbcafc70db55503ddab83a49da35026fd9e50a35d9be0d32d99a727ad96e14f8d92ddebad92a3558d908a030d8d3f1efd8d1459dd7f9c7bdd6ef6152d6eddfd7d6e9d303d6d54d44d6614fe0d5a44d55d55cb1a2d554bd43d554551bd4affca1d4876499d3f9f4f4d3e33b88d39a7ca7d37dd545d36f260fd2c864f9d2148e15d1d1ef69d15db0dbd0c53986d0aa9e98d095f729d058c2fdcfc4bc01cfa901b3cf6c4c43cf3ca80ccf262a2bceef2316ceed20aace6e8a03ce46469cce1e91c9ce0b1b63cdc2b693cd78d5cfcd411603cd3da621cd0910fe
  | 6, 28 => 0xf37991daf321d00df2b1347af2765820f269d9c2f19f7d34f16fe0c6f16c2f4cf137e23bf0985d58f02a3b7ef00b10cbefbb1891ee858bd8ee1b11b1eda2a1ffed712c89ed4b7d99ecda12fbeba9b53beb4b34d6eb4abe47eb06b406eaeab69eea902df2ea34c482ea0f94dfea0d902ce9edf865e9249f33e8fef043e8de52fee8bf70b9e8aa1bdae88e5ac4e889e97be7e6b1b9e78d418be77c913be73291f9e72f3be0e6c03e83e6a8545de68f9715e5f4a550e5a71b7be59dc49ce5917978e541813ee486ccbbe366aec0e32781ffe3169ae2e2d8706be22fdb2ee1e7b354e12f547ee0f918c3e0ba1c1de00fbf5bdfdf917adfd4cc59df640edbdf4911b2
  | 6, 29 => 0xfff890afffdef60bffa89875ff844679ff2f63d2ff2d688cff07b99cfef4b794fedf6b98fec5c7adfe96cb13fd88be30fd23b6f2fcd8813bfc4ea89bfb5aefd0fb0519b7faac732dfa3008b4f9ddfcb4f961843af952597af83cec5ef8021b45f7ca9823f7bbcf10f7af62a3f76bd6d6f6f65b19f6e9dcbbf6bee1d4f6a174d8f5d60d4bf53d8cc4f4c13847f4931923f3c14e0ff38fdf69f3801733
  | 7, 0 => 0x1949af151843313c17aab85b1773a9691701e541162c9838162a946a1600da7615fb06b415402638151f252714e17f6b1495c9761463a74f13d00c0b13622b7013195c251301e52612d00b3f129dfe451288ee2a11c8e5eb117fcf9b116b790410f398e21070a54c1058cbbe0fec26080fe781f90fb522fd0f837eb50e8cab400e7383530e0ae49e0d59fc0a0c74e5bb0c6da9dc0c5ebf740b13579c0afc43060ae759fb0a26f5fd0a03e2b509e2bbbd09c4ccf50974d4bb090d6eb408f6698f07d6cfc00755e2560752e6ef070d327e070809690675769906257e5f055409fa042f0bce03732ac503254368019d2ee600dfd255008e6f8b0046efd5002ac174
  | 7, 1 => 0x340a509433d80d65338dc3b73333773132d3405c32ab71923216e1eb320ec84b31c1c2363161aefe315e8b562f96325f2f8b23d22f36eac22eb518e42e71161b2d4ee8da2d2c60c42c5545952c50a23e2c4f21532c3561912b7ff88c2b00d0ed29d57b052982f0a929590b1528b679ec289999ce281e720c2815e98427b9bfe126fc623b264668cd25bdec562565d7d1251e67732515df97249ff5e02311a02022fed1a022f48f8c2216817521d187b421c99be521c6893b202fbf561fe940211f7d4f3f1f16380d1ea802361e754a051e69702e1e5a47671e50a10f1e3bac671e2551cb1d84fa5e1cc7a9991b578f6c1b2ce8521b0173181a79258e19d64832
  | 7, 2 => 0x513ae4334fb7294a4f6731104f3843994ea7eb694e94281c4dc3a3e64da683cf4c67d2ee4c17dab44ad7f59e4975830c49285739482fa5e947dfadaf472e25f7472264c646fe51094543d86944e04f8d44b8659c4490575344686d624428d30543e8630643e767d243e318934393205942b0cbf64290eeb9428d035441fd8d204188c1e541690f40415bb2804119170640b192b840aced3b3fd137863fae35903f1826db3e4f75373e49a4933c96f5bd3b26db903b1e5a1b39a9873238732e393845e13f37a3a6323759a6f0372727c736892dda36233901361f6a7a361a51683523d7dd34b0cb8f34ade1b234a74b003467e4ca341b8bbf3414ebf1341309da
  | 7, 3 => 0x75ff193a75d4341273ba35cf7308fdf96f92c96d6f86756e6f367d346ec079dc6e636d966e28a4d16e13755c6da1c3b66d5a53076c371f126be726d86be43cfb6ad94e756a2a836969676b8f69553660670b0b7066bb133665ba88e3656abff26432baff6410a77f63f4caac62c36fa2625700df61d20c1a618213e0612065035f9423af5f84236f5f247df25e2e0e305dd68d6a5cc09c6d5c56672d5c2e03685bd2e1d65b6e43635b4f406c5b0569355ab570fb5aa47af95aa3dacd59ebe1ec599be9b258c26794584d6a3b57f58c9057b612d95767f31d57661a9f57647bd9573d80645606e48855e50f08551e732d548f038753b9c92352b9fb64528799f5
  | 7, 4 => 0xa25fa3a0a252f922a1cb2f68a15198b3a1454acba1451a55a09b4a5ba05fc2c49f5f58909ee863539eb86ca49ea754479e13164a9d0080ee9acea376992a284c990f53ed989ce8d7981c81d195d2cc11959813a0957984ac954642499515d9ac94c2c69794580ad793d58b6393b7475f9398e02492967d77925b8bc49241ef53906efd648fe463b18f5b40ab8d14c11b8ce78f538c58e9438b6ec7948b27804a887f5fa987d829ee874429e7863508a885d40fba85b08dd785a091e58508766b84c7e0ed80c5dacf80731e487f95d5887f5dffb97f482aa17f2d989a7ebe0ce57e17e89f7cfbddfb7cb1f2f17cab4ef27a66340b7891b3b8770f4e3f764585d5
  | 7, 5 => 0xdd1c28cbdc66beb4d8d3f1efd6f12a17d6d54d44d55cb1a2d4affca1d4876499d36f260fd160a645d0acc847d008aa5fcf3ca80cceef2316ce52c4face060c30cd3587fac522e6d0c4821a33c459b9f3c41b66cbc33ee7e2c174aab4c0a4267ec0049087bf55ea1abf431b9abd32e713bce62531bcd21682baa807cfba33a998b9e3b15eb9bba6c6b98e8086b8e659bdb7e418d8b6e4533cb6945b02b6769e81b53566ecb41bdfa3b3682c48b366aacdb2b1ba1eb1734439b066581eaf223068ae08a91fade2fa2fabe51739aaecc24aaacb8ff0aabbcf99a99b710ca8a88f5da84f12f2a7d24483a7b7f99da468a341a45b0436a385b72da2aeaeeca2967726
  | 7, 6 => 0xff2d688cff07b99cfe96cb13fa8b0680f9818a2df97e1a4bf75132b1f657140df53d8cc4f2765820f269d9c2f16c2f4ceef18982eea19148ec16e3e1eba9b53bea902df2e88e01bae5a139cfe5514195e3828b93e366aec0dde07f51
  | 8, 0 => 0xea902df2e269044ad5d7a2ceceef2316b98e8086b41bdfa3aacb8ff0a78f08147f5dffb962f7203659ebe1ec599be9b2569c8b90564c935634b0cb8f338dc3b72c35619126fc623b21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa99999999f800f800eeeeeeee8888ffffffff0000f000f00099119911
  | 0, 1 => 0xff000000f0f0f0f033cc33cc5555555533bb33bbffff0f0ffe00fe00cccccccc
  | 0, 2 => 0x55dd55ddf0f00000aa22aa22f0c0f0c0cc33cc33ccc4ccc4ff00880033333333
  | 0, 3 => 0xffffccccfa00f800cccc0000cc44cc440000ffffffaa0000f0f08080ff00ff00
  | 0, 4 => 0xf8880000fc00fc00c3c3c3c3fcfc0000fc00f800ffcc00008800880066666666
  | 0, 5 => 0xf0000000f8888888f8f800008888888805ff07fffafa0000f8f08800f8f00000
  | 0, 6 => 0xfcccfcccfaaafaaaff0000fff0f0f0fff800000007ff07fffa00fa00a0aaa0aa
  | 0, 7 => 0xaaeeaaeef080f08005ff05fff888f888ffff0303f80088000000f0f08888f8f8
  | 0, 8 => 0xf00cf00cffff0a000f0f0f0f55aa55aaffff0055aa55aa5500ff00ffcc00cc00
  | 0, 9 => 0xff888888f0f5f0f5f0ff00ffffff8888f0aaf0aaaa00aa00fa000000fff08880
  | 0, 10 => 0xf0fffffdd55dd5544444444ff00f800ffff07ff00ffffffff05ff05a5a5a5a5
  | 0, 11 => 0xc0ccc0cc03ff03fff8f8f8f8ffff00fff00ff00f0fff0ffffff80000fccc0000
  | 0, 12 => 0xff77ffffff0a0aaaaa5555fc000c00f0fa00aaf0aa00aafefe0e0ea800a800
  | 0, 13 => 0xfeeefeeecccc3333f0f0f080111111110000f8f8fcfc0c0c0707ffff0000ff00
  | 0, 14 => 0xffff0f00ff000f00ff880000f8f888880000f800f8f8f800fff000000000fcfc
  | 0, 15 => 0x505050500007777ffff070788808880ffff000ffffff800f0f0f00007ffffff
  | 1, 0 => 0xf0f0f0a0ffff0505fffff0fff0f000f0f0f3f0f3ffffffccff00cc000f000f00
  | 1, 1 => 0xffccffccf030f030cceeccee000077ff0f3f0f3ffeaafeaafafaf8f8ff00aa00
  | 1, 2 => 0xfcf0fcf0f0fff0ff88ff88ffaa008800f0a0f0a033ff33ff0707070700aa00aa
  | 1, 3 => 0xee00ee00ff33ff3333003300ff00fc00f0faf0faf0f0f0f388cc88cc8f8f8f8f
  | 1, 4 => 0xfafafafaf0fcf0fcf0fc00ccffaaffaa0f00ffffff00ff03ff00ff55fffff0f0
  | 1, 5 => 0xfafa00ff00ccfefefefee0e0e0e0aaffaaff00ee00ee00550055ff00ee00
  | 1, 6 => 0xf0f1f0f1ffff555555550000fcfcfcfcc8c8c8c8ff44ff44ffff0005ffff0f0a
  | 1, 7 => 0xaaaafcfff0ff00ff0000c0c0c0c0a8a8a8a8ffff00faf0fef0fedddddddd
  | 1, 8 => 0xff88ff880a000a00ff330033dd00dd0000ff00aa00fa00fafffa0000aaaaffaa
  | 1, 9 => 0xff330000ffff003300330033f000f0ff00f800f8f0a000000000aa00f0f50055
  | 1, 10 => 0xf0ff0f0f0f00fffcfffcccc0ccc0f0fff0f0333f333f7777777722222222
  | 1, 11 => 0xfefef0f0ffff0500ffff00aa0000fffc0f0f0e0ef1f1f1f1ffff0c0c0033ffff
  | 1, 12 => 0xf0ff0000030303030000fff0000000ffcccc88880000ffaacfcccfcc0c0c0c0c
  | 1, 13 => 0xffff00cceeeeee00f050f050f5f5f5f550505050ffff05ffa0a0a0a000ff11ff
  | 1, 14 => 0xffeeffee0000f5f5000a000affffaaaaaaaa8888fef0fef00f0a0f0af8f0f8f0
  | 1, 15 => 0xf0c00000fcf00000fafaf0f0fff0fff0f5f00000fe00ee00afaaafaabbbbbbbb
  | 2, 0 => 0xfffc0000fcfc8888faf8f8f8ff11ff11eeaaeeaafafa0a0a00fff0ffffaa00aa
  | 2, 1 => 0xf05000000f080f08ffffee00ffffff88eeee0000fffafffaaaaa0000ffcc8888
  | 2, 2 => 0xff03ff030000ffcc00003333f0e0f0e0f3f30303f8f8f0f0ff000a00f4f40000
  | 2, 3 => 0xff00fa00ffff00f0fcff000055ff55ff0f030f03ff55ff55ffffff00f0f0e0e0
  | 2, 4 => 0xfcff00ffff550000ffeeffcccccccc00faf00000ffff0333ffff0f0c0f0c0f0c
  | 2, 5 => 0xfff88888f0f000ff07770777fffffcfc05550555aa88aa8800fc00fc00ff00fc
  | 2, 6 => 0xfaf0faf0fcfcccccc8c8888870707070eecceeccfefe0000ff000c00ccffccff
  | 2, 7 => 0xfff5fff5fcfcf0f00000ff330f0e0f0ef3f30000ffaa0f0a00f000f0ff00ff11
  | 2, 8 => 0xf020f020ff22ff220f0cffccffaaeeaa77770000ffff8800f0f0f1f1faff0000
  | 2, 9 => 0xcc00ccffff00eefaf0f0f0ff0f000ffcfcf8f8070f070f000f000ffffff8f8
  | 2, 10 => 0x3030303055005500ff00ffccf8f8f888ffffaa000000fefef0f30000ffaaaaaa
  | 2, 11 => 0x5050707ececececf5f5000007077777ff220000f8c8f8c800ff03ffdcccdccc
  | 2, 12 => 0xffff0c00f3fff3ffffee000033113311fc000000a8a0a8a0007777770f5f0f5f
  | 2, 13 => 0xe0e0e0effcccccccc888888f3f3f3f3ff0aff0a00ff33ffbb33bb33f0fcf0f0
  | 2, 14 => 0xffff0077f0ff000ff5fff5ffffffffaa00ccffff0000fa00f0fff0faffffeeee
  | 2, 15 => 0xffff005ffafff0f00000fcf0f000e000ff0303030000fc0055115511f0fc0000
  | 3, 0 => 0xf00ff00ffff88fff0f000a0030f030ff0f3f0ff8888ff8800880088ffff0808
  | 3, 1 => 0xaaaa00aafcfcf0fcffff88aaf8fff8ffff00030000aafffff0f0f0c000ff00ee
  | 3, 2 => 0xfcc0fcc01ff01ff0fcf0fcfffff0011ff01ff01aaa0aaa0ffff0555f0fa0000
  | 3, 3 => 0xf8fcf8fcf0f8f0f8ff07ff070f0f0f0a11ff11ffffff0101f0f0f8f8fafffaff
  | 3, 4 => 0xccfcccfc0faf0fafffff00a0fcfc00fcfafaaaaa8f888f880333033300007700
  | 3, 5 => 0xffff0088ffff030f22aa22aaffff0e0efaaaf888ff00fe00c888c888ffff00fc
  | 3, 6 => 0xf050f05ffffccffcccc00ccff0500000000ffeecceeccccfff00f0007000700
  | 3, 7 => 0xccffccfecc0000aaeaaaea0000ff88f055f05500fe00fef0f7f0f7ffcc00cc
  | 3, 8 => 0xcc88cc88fcf8fcf8c000c000fe000000ffff808077007700fff8fff8eee0eee0
  | 3, 9 => 0xa888a88800005555eaeaeaea003300ffeeeecccccccc444411331133eeeeeeaa
  | 3, 10 => 0xc000c00feccfeccfffefffeffff3333ffeeffaaaeaeaeaeffccff00ccccdddd
  | 3, 11 => 0x50555550a0a0a0af0f0f3f30055ffffc0ffc0fffefafefaccccccfffffffefe
  | 3, 12 => 0xeeaacc008888000033223322a0f0a0f0ffffcc00f333f333aaaaaa00a2a2a2a2
  | 3, 13 => 0xffff3300fffffff0aaafaaafccccffcc0011001100a000a033332222ffffaaff
  | 3, 14 => 0xffaaff000000ccccffa0ffa0eac0eac0fac8fac8000055fffcfffcffaaff00ff
  | 3, 15 => 0xaaaaeeeef2f2f2f200008888ff00ffaaeeeceeecaaff0000ddccddccf500f500
  | 4, 0 => 0xff00330000000303aa000000ffc0ffc0bb00bb00ccff00ffffccaa8832323232
  | 4, 1 => 0x3033333bbbbaaaafafac8c8f5f555550500050000aa000033303330fffffafa
  | 4, 2 => 0xfaf0aa00ff3333332200220033333300ffffccc0ffffc8c8dcdcdcdcfffffa00
  | 4, 3 => 0xfafafa0000000055fcfcfcf0ee00cc000000000fff00ff33fffffffaff30ff30
  | 4, 4 => 0x80808080eeeeaaaa55554444bbbb000000005500ff005500ffff222211001100
  | 4, 5 => 0x55555500f4f4f4f4aabbaabb000f00ffaaa0aa00fff0ff00ffffeeccf3f0f3f0
  | 4, 6 => 0xeeee0000111133000000f5f0f5f0fff0ccc0ffff4444ec00ec00a8a88888
  | 4, 7 => 0xfffaffaa3333000000555555f0f0fff0aa888888ffc8ffc8ffffcc88ffccff88
  | 4, 8 => 0x13131313fffffcf0fefeeeeeff555555fff0fcf0ff55ff005544554400050005
  | 4, 9 => 0xeeffeeffababababd0d0d0d0aaffaaaaffffffee003f003f0077007730003000
  | 4, 10 => 0xffecffec1111555501010101ffff111108080808ffeeeeeefc00cc00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20140630140400cc02004003
  | 4, 0, 0 => 0x4040841b40600f03820407c1e0740740041c0301b406805020074014190200740140801c0340081803800400801020174058010541040081404c074008010480740440101c10403c0e01c0d4008010300b402809020074
  | 4, 0, 1 => 0xcc0801c324008310203040042f054104028260200c40b805020074004080541b40b4050102c40080801c2b40a8050200740a4010200740a00502007409c0502007400826094074090230200740381601c0d40880e01c0d4
  | 4, 0, 2 => 0x80e018414014040b01b4008011003f40443e020074020070f43940443c0200740c4070403940ec180940740b40501c1040e80102007409807040394028310200c40600e010384008370d82140600e0582040d434020074
  | 4, 0, 3 => 0x8180042040081808045403c05020074008040b03240784902007412001020074008470200740ec31020074008050200741183102007403c050200c40080101c0d40080e108104008070344540080e11010410c0e020424
  | 4, 0, 4 => 0x140801c57400801158554150190200740141602007414c050200740140801c524008510205040082301c10413c050200740140801c3940084e0204241340101c10413018038064014160200c40084b0204a4014070401b4
  | 4, 0, 5 => 0x82501c41403c0e04c0740142f020074170050200740d40e0200c40081e01c1040b40801c3240085b01c104038081081b4038081101b40080e04c074008150405a404405020074164050200741600502007400807040324
  | 4, 0, 6 => 0x8010700c418c010200741880102007401433020074020070c81b40081814010408c0801c1b4060610200740600f0380640381604c0740880e04c07400836020604014330200c40085f01c5e40605d01003400818038064
  | 4, 0, 7 => 0x124050200740240801c3941a8260200740140801c69403c0102015403c0101021403c010700c4008010201540140801c6840040801c67419831020074008181740640600e19410409864020074008010102140600e058064
  | 4, 0, 8 => 0x3c050102c40386e01c414008180040640042f0102140280801c3d4008180184540600e0801b4058010201540446d020074008010846c40080104c0740081301c454150160200740140801c6b40440102007405801010214
  | 4, 0, 9 => 0x1d4050200740086f0142c41300801c324028050200741d0050200740140801c7340b40502007403c72020074008050b06c4014160102c40081401c0d41c4050200740c40801c7040042f0201540086f00421400805030104
  | 4, 0, 10 => 0x3c0801c324008080545a4008010107c403c230200741ec5b0200740080801c324008040845a41e83302007400823020074044790200740140801c784014330102c40080e0804141dc260200740140801c1b41d826020074
  | 4, 0, 11 => 0x140801c7e40600e0181b41502d0200740440801c5a40580801c32414c0801c324044010102c408c160200740143a0200741f405020074
  | 5, 0, 0 => 0x88e01c101054020388d01c4150600e020072314020200722c4150088a0380812941f060890740750088821c0801d4860c40e020075008181e4040b14430600e01c105214182100801d4181d00e0102c50088301c101054822040e0740750080801c80105418020071fc395
  | 5, 0, 1 => 0x130180200726140223c400304550281825c0801d496020071041b5008970c40801d402060960102c50085d0200710540a0600e0102c50080e010951054020c40e0102c50080102007251402060930200c5008370040724940206007040915008010200724140223c0e01c0d5
  | 5, 0, 2 => 0x8260c40801d40e0bc9f0200751300102007105402278072744551709601c1010540e0bc080304151300801c451054110380801c4150089c0380803149b020071041b5008182680801d4020980e0301050080e010991054510380801c1b50088f0044003145c03808030415
  | 5, 0, 3 => 0x3c0801c801054000600e0206540603c0580801d40212c0102007503c0101c4a0414432900e0204a500818038070194960200728c415000020600e0810022880e020075280181340801d40a06026020075008a10040801d4022780101c9d5280020240801d4020d801020215
  | 5, 0, 4 => 0x83c0140801d40f0388d01c4152c0180380801d40e02007104af51700e020072b9402060ad2b02c50605d0200700d402038082acaa50080e0204a2a54022a00e02007507c0e0740c105402060a7020505088010204001d4020dc0e100075060a60200706d4a50380801c415
  | 5, 0, 5 => 0x8182dc0801d4a7020071043952d818038b504141a0605d020075060b40a8b301d45c03c0e0200c503c5d02007105416004041000750605d0640801d41803c930200c5008b2038400314b10600e020075008181e40c0414712900e0204a503c01020072414180b40801c915
  | 5, 0, 6 => 0x1d418038040b145c0380801cc253040e0200710541803808300bf5008be020071054660600801c80523c240384001d45c2580801cbd5060962100801d4022900e128105008182b4bc2ed4ba0600e020075008182580c04140a0600e030105008182e40801d418038b81541b5
  | 5, 0, 7 => 0x60c80380801d4010bc081000c5008c70140801d4020c40801cc65314180380801d4020980e01c105008013100803140222093020075008010200730d4180b40e01c1050088f0044001d45c0380801c4150088f100071154020044001c6c50080e0200c0f540205007040415
  | 5, 0, 8 => 0x80127c080314020044a040d05068930200712940226c082ac90533c180380c04140f03808128a952a00f0380801d4ce0384001ccd500896020ab241402060cc0200750085d0200732d47b0600e0200c50600e328080314430604e0200750600e020c03254090380801c1b5
  | 5, 0, 9 => 0x8b42f00c10540a060b40200c506007040451a14760380801c4150600e01c1036141802007200d75008b40c40803140206007040d65008d5004d401d416004071281050605d0b4040b140234c0803041500818014080314020040801cd250602a1740801d41803c0e010d15
  | 5, 0, 10 => 0x3816234071054010204a0301b523c0f0044001d4020c40e01c10523c0f1000711544c0140e0200750600e0200c1c141824c070401b513018020072014020604e01c1050580801c80105418038040b01b50600101c101a14a403c0e128105060740380704147106096020075
  | 5, 0, 11 => 0x378180380801d45c004081000750080e020070f54020609b01c1053740e0200c10548f0504001c1b517416020071054180380801cdc5008180200736d418368160200750601624c080314160040801c90503c26038070414020609601c1050080801c921694d90600e0200c5
  | 5, 0, 12 => 0xd40e0200739147b0600e02007523c0e100071a14240380803041507c18038e3031402060082600c5170960040801d4020048d01c9050083729c4001d400130050200740600f29c082ed402004c40200750603c0bc0801d41824c0801ce250081838407381402060df0200c5
  | 5, 0, 13 => 0x8ec020eb1054ea0c40e0200750083101ce90414020049f020075008010200c105402020e91fc41500808030451054180040801c7e50042f0104001d4022904e0204a50600801c451f94020380801ce8539c0e01c1010540a06007040e650380801c41395402290790204a5
  | 5, 0, 14 => 0x8b40c40801d40f038ee0200750080e020422a5402020073a43d50600e0301006d40e05808128a95008180102c169402060050200752a00e0580801d4770380801c4150600f3b40803141803c0e0200c52800209808031402290960204a5028070404510540a2900e0204a5
  | 5, 0, 15 => 0x600e0200c3d944c04401020075060630380801d48539c0801c41500801020073d54182d0070403953d00e020f31054023c801020075008262580801d40206007040f150600e058043454021bc011000750600f25807041402098f00200753bc0e0200c10540f0c40e01c105
  | 5, 1, 0 => 0x8013500704140e020ab2401b5060fb038080314023e80e02007500818020f931941803808030e252900e0584a0414750600e01c10500826020b301d49639c080304150080e3e0d010547b0200711441503c0e020070f54a0060160102c5008f700408129402270a7020075
  | 5, 1, 1 => 0x3c9f0200711540f00408030415068180200c1154260381601c10503c080304510540f0040801c215008fc0140801d48f05801100075008050cc0801d48f0584001c45523c220044001d4020040801c15523c22100071154dd0380801c4150000a0980801d0020600e3446c5
  | 5, 1, 2 => 0x60a7058082ed45c0388d01c415060143fc0803148f3f80e1000750600f0140801d4020d8050202c5008010200730940229008128f150080801c45309402060fd030105280020c40803145c0200720041503c0127c0801d418020072441b5008a40140801d41a060010200c5
  | 5, 1, 3 => 0x605d0b4070414d9020071144151705d020071054020600c0405a513c180380803140a060960200750ec1803807041402060b42cc0c50080140c0812941829d02020075008180381704140f2d0310200750980e0200c06d45c0040801c9050600801c454055000600e020075
  | 5, 1, 4 => 0x600e0200c1495080600e0200750600e01c1006d50723c0e100075198180200c11548f038072481b5061060380801d41803d0502007503808030411a1402014040200750042f0200724140200407248105009040040801d4020044001c5552d026020070e54162b00801c415
  | 5, 1, 5 => 0x600e43c0803149639c0801c4150c40e058070414020600801d0e54340f0380801d41803c0e0700c5060163b408031418038160200c50600e020073d950c0440e020075280180580c0414180380801c6752a00e42c0801d4020d8930204a50090a0c4083a54f425808424415
  | 5, 1, 6 => 0x31c110380801d402098360200750080e0200c17941803c0e01021529088038084254020140e0200c50088f4504001d41844c0e02007500912020071054180380801ce251300e0102c1054182581601c10506111020071154184400e0200c5008180200c2014183b50f0200c5
  | 5, 1, 7 => 0x23c0e1000745940101c101041b501c101144106d44c174050200752900e0204a06d418258080301b50088a03808181431038080301b50381d01c41455418174040b01b5280181d00801d40e0580801c3d50600e0b06c06d4020608e0301050281801c10201402060080308b5
  | 5, 1, 8 => 0x338180500801d41829c0801c705058010200c10544c0600803045506011038080314020200746c4150091a0200c1694160200c1144150580102007085414020071041b54640f038040b1400008050200c400818050040b140a0600801cf1500818460040b140245c0e0200c5
  | 5, 1, 9 => 0x680e01c101055210600801d2050600e0541006d418014160200750380801c411a141803c0e02015507ca80381d01d402060070405a513c180380801d40247c0e0200c547818038080314160049f0200751701824c0801d51d0380801c4152901a0380847144c060010200c5
  | 5, 1, 10 => 0x600f174080314020608301c10549c0e02007105434020071041b54980e0200c1054022980803041523c0e3fc4001d4024940e1000750600e0200c2bd48f0042f1000751dc0801c8010548f03c0e4900750600f0200c2015230380801c4152d0310580801d52206001020075
  | 5, 1, 11 => 0x602e0040801d4183c00801c1b530418038080314020600e0109554b0020c40801d402290081285a50600e0581c03140a29c31020075008010204a4ad4023dc0e1012a50604e0200706d40f038041004a53e80e0580801d40203808031295008050380801d4020380801d285
  | 5, 1, 12 => 0x880801c451054020dc011000c5280a4058081294dd0388d01c4150091427c0801d400008050200740600801c4535d4180392e02007524cca0200712945c0600e0200c5009170380801d418038160102154640f0380c0414182580801c1b5008180500c0414020600801d2d5
  | 5, 1, 13 => 0x1340e0200c1054020600e0846c50080e4c03f1054010204001c685008180381301d4182580801ca354bc180380801d44c06001020075008040204a16945c0609601c10513018020071154180440e02007500881004070414024680801c5a508801020071054dd0040801c905
  | 5, 1, 14 => 0x600f0388d01d4184d80e4d40750082602007381402020074d04150600e38c0745548203c0e4900750600e0580805541801c102001b5028180102c11540f0140e02007503c0e4cc4001d44c0606d02007500801234071055320380801c415061310380801d40223407114415
  | 5, 1, 15 => 0x605d01c1006d4024dc0101c1050080e020074a5418020073c41b50042f0200708544c3f0010200751f4180200724541803c5d020075008110040801d418058080308054980e0200710545c00408030415008a60200710545c0200c1144151300e01c101054181d80e0200c5
  | 5, 2, 0 => 0x3c05020070b1418174160200c50081846007041402060be0200750088f0500724940225807041395170d30200710540003c050200740042f27c0801d42629c0801c1b545c0f0380801d402468010301050600e0102c1f94024e00e0200750042f0200c1054490380801c415
  | 5, 2, 1 => 0x380801c414f540200408128a950384001ccd06d4b00600801c4550085d014080314022a00102007500808128452a54020380804c075008a8020071154020600801d3c5170180380801d4024500801c4154ec0e0200710553a0600e020075068960200710545c2d0bc01c415
  | 5, 2, 2 => 0x3ca6020071054020614102007550096020071054024fc010200750093e0200c10540229c0801c5e51340e0200710540229c0502007503c930200712940e020071051650081800404345402098042f00750600e0200c39545c2200e02007500818010d111540223ca7100e95
  | 5, 2, 3 => 0x81851c07041401020072481b5009460040801d4180380801d4550605d020070e5402290140204a503c0e020074a54240980e01c105008180d007041402060d30200c51dc18038080314025100e0204a50380801d431055420380801c415008970040704140a0600c040455
  | 5, 2, 4 => 0x520180640801d402004041281050605d020071494024680101c105060350380801d4510a80e020075038840200c1054050381602007500826004070414860380801c4150a8960200710540209807040455170010200710540f0380427c2c513c181740801d45c02007114415
  | 5, 2, 5 => 0x94d0200710549602007104d75008081000c1694020608901c10545c0e0580801d54c0600e0200750614b0200706d4ce0380801c4150605d0580801d40e3fc0801c415008180200752940f0380801caa50089301c10105402004080314950080e0102c10541803816234075
  | 5, 2, 6 => 0x600e0200754941820d51020075060010102c06d5500600e020f35060e7038070414180102c1141b50080102007471402039300314f510c0e0200c10544c2580801c4151d80801c451054050580801c2c50081801c10481402174050200755380e0200710540001416020074
  | 5, 2, 7 => 0x1c40e0200c1054020c407041575164181740801d4020c4140200754680f0380855940220c4001ccd50600e010030b1418058ac0200c500831004070414d9060080304550083101c101155550380801c685008185500801d5532040e0200750605d0200715d47b0040801d495
  | 5, 2, 8 => 0x600e01c101f9485060e7020075008185680801d4020380801d59529816020071054020600e5600c506818038040b140f038040b041500801020070f54ef0600e0200c50600e064040b1402020071143d5008180380401941624c0801c4a5060111740801d51903c96020075
  | 5, 2, 9 => 0x33c1801c1011540f17405020075008180200757d4020c55e0200750615d0380c0414090a80e0200751ec180040801d418258e70200c51ec180200711540e0580801d2950600e0200757148f0384001cd850080e0301010555b0600e01c105008180f0040b141a0609301c105
  | 5, 2, 10 => 0x80810007169402098bc01ce650600e0740c4554b409031020075008180f8040b140f0040801d1c5099630380803140a2900812845500801020075894000080e04c0740089e0393001d4180380801d615008ad0c4083a54020600803160533c18004070414220601401c105
  | 5, 2, 11 => 0x602a038040b14020200724441559c180200720145c0600e2340752901a24c0812944c1500e0200750607629c0801d4020393001d4f500966020071794180040c0401b51701802007201418030101141b5060050cc0801d5650600e0102c50080e01d6410547702007114415
  | 5, 2, 12 => 0x8180041c0314020040801d6a50600f038f834140f0389f01c1053740801c451054020601c0304550605d0bc0801d41a0600e03010503c0e0301010540212c0801c905008010216901d41803808030685170181740801d4025a00801c4151ecfc0040801d40229c083a4c25
  | 5, 2, 13 => 0x80e01c1010541f060e301c45523c0e1000c06d4020600408445506076020072014020504001ccd5008011000c04151a03816021565008180dc360b14025ac0801c8050088f0381301d477060080308050088f098bc01d41848c0e0200c537401020071054f406096021095
  | 5, 2, 14 => 0x8790200c105477060a7020075468010200c06d43b0600704045503c0e4c00753d49e038072741b506016020075bd56e0600e5b4075038160102c1054185740e01c105008010200c53d418258e702007507c18004e301d402050081000c500818004040854020616c031575
  | 5, 2, 15 => 0x20600e019002060010201550600801c453d940a03808030415088180040803140206008054455088180200c1154180a80e0301050580102007471402174040b04152d80e020b51054020b4050200750080e0b06c10545d01416020075170a6020071055700600e38d095
  | 5, 3, 0 => 0x350380801d0180040801ce250600e0640704141802007114e250089b0200c1054310380801d72500971020071054020600e0182c50080801c5a2414021440e0200c5008010201c031402298080fc4150600e01c030414a403c0e0211c5008960200c1054020600801d1b5
  | 5, 3, 1 => 0x290081284506d402038150404152200e020071a15770600e020075061760380801d4020603c01c10500818038b83e14770600801c805008315d40801d4022780102007506132038080314183f80e0200c55d01a038081294180380704173503c0e01c1010542d0380801c415
  | 5, 3, 2 => 0x5e00e020071054020603e01c105008140104001d4020600e0186c5008960040704141849c0e020075060b4090b301d4022d0bc01c5e541c1803808031418038163e0d05060340200706d402004041004a5008a8038040b144c0600e030105290010204a06d40e0580c040415
  | 5, 3, 3 => 0x2901a038081294020600e5e41050040801c411a14740380801c415004040204a06d40245cb42f007503c960200c10540801c45104685468010200706d40e02007104d8500826020071fd4020200735841513c180040801d5650600e01c10513c180200711540f03807040e45
  | 5, 3, 4 => 0x600e020075f541a0980e020075008a85f00801d45c038040b0415008960200710540229c080c0415008f00200710557b0600e0200750080e01c923354022580801cc25038164c00753d4490380801c3d50600e020075e9402061140200c50084e0200710540252c23020075
  | 5, 3, 5 => 0x8050040801d5800600801c455008050200711540f0044001c1050600e0200c4594020240e0200c55fc180380801d4020600e4c03f50097e020071054240380801c5e52780f0040801d40223cfd1000750ec182f00739940e01c101043950089b0200730944c0600801c915
  | 5, 3, 6 => 0x170180200c11540245c0801c4550081821c0704140e058070404150605d0cc0801d422038070404153d00208c0801d41f220010200750996329c0801d40e01c10148415008180048d01d5652900e0204a52900e058084714020608d01c455014330380801d4181340e0200c5
  | 5, 3, 7 => 0x80102007605402038010700c501433020070b14020388d128415008313b00801d41a0604e020075060110040801d4180440801c455008370140801d40201c102004151713e02007105400014330200740042f0200747145c060010200c502818020071fd40245c01020075
  | 5, 3, 8 => 0x600e020071ad49601c101041b503807040571054023dc0e1004a50080e0040408540217407040415068182580801d45c060b42f00750080801cf110540f2580801c4150600e3fc0803141a0c40e020075038080304106d4180380801d825008010204a24145c060d3020075
  | 5, 3, 9 => 0x4780e01c1010540e6140801c415008540380801d4240380801d295008a421c081294181d8080304551d40e020071054960580803041500801020076114180380801d3d50088f05040031400008010700c41700e0301010540206183020075130180382c1b14850580801c415
  | 5, 3, 10 => 0x1700e4c00753d4022a00e01c1053bca6020071054023f4080304156180e020071054020040427c2c5278160040801d41802007200685060f00a00801d41803ca6020075130260380801d418500960200750604d0380801d4020dc360204a500002004040850020240e020075
  | 5, 3, 11 => 0x605d020071a14860600e0200750080801c211694020380805c4150602a2580801d45c0600102007500818624070414020380801d88500818014040b145c0600801c4550600e01c1061d4020140801c1b50080e128102a54160044001c1054e8180200711540203801020155
  | 5, 3, 12 => 0x20040805500e020071058a50084b02007105401020400301b559c1802007115402039300fd4f50380801cc206d496020071043951700e0200c2f540227c0801c5a5028a7020071054020040801caa50600e2100803141a0600801cf151742d020071054020200c168415
  | 5, 3, 13 => 0x3d00e0218f10540f0240e0200751dc180200c115402060080940750098e020071054182580801cd752580801c5210558d0380801c415134010200710544c060790200750098c020071054a424cca0204a5338180380801d4a0058080304150618b0380801d44d02007114415
  | 5, 3, 14 => 0x80e0fc10105402060042602c50280801c801055910600e020075060ad020070e551903c34020075170fc0040801d4430600e0200c5130182580801d4020040801c7c50094b020071054960580801c4150088f0504001d402060df0102c5538180380801d49b6400801c415
  | 5, 3, 15 => 0x603c0200706d4020380801d965008010100864940223c0e0309250600f24c07041418298160200750600f038040b14960200715c415008a70c4e904140206007041955008010102c1054020102c11441500896234071055940600e020075009930380801d40229001021925
  | 5, 4, 0 => 0x8180380759154806016020075278010bc0801d59a0600e02007500801020070c148f03c14100075061990200706d402660080c0415008180200765d4184dc0801c395008f70389f0b151e2580801c4150091a24c0801d4181740801c695174050cc0801d4020600e030105
  | 5, 4, 1 => 0x605d020071ad402060f834045500801030101054026740e0200750080c040451054020600801c9150240e0580801d4022380801c415520020140801d4f423c0e1010950081802007671411038010200751dc18020f901d40f0380801d9b50042f10007041402098a7020bb5
  | 5, 4, 2 => 0x8b40c4070414110040801c2c53a80e020070f540267c0801c415374180040801d40206036020bb5374180200711544f0600e0102c50099e0200710541803c0e030105000110040801d0020509f0200750600e0102c0e545c1e40801c41500818004f834140206072020075
  | 5, 4, 3 => 0x818020076894020384001da150601624c0704140229c31020bb50600e058040b14020053001d4f50600e020076814024c0071154f52582f020071054180980801c395008183b407041418038040b0525028182d00704145c2580801c4150080801c4a5814021505d020075
  | 5, 4, 4 => 0x40801c9006d4020600e0b06c523c160504001d402290084704550388d01c4106d45c060a60200750600f020072454ef0393001d4f5008180940739941803808030d8500805038040b140801c801041b56900e0200710540000818094074061a3038083cd402060040b0805
  | 5, 4, 5 => 0x7c180386e01d4020617102007500918020071054180380c04039500002014040b1002098050200753a8180380801d45c03c960200750602d0140801d402020076984151740801c4106d418038040b05756940e0200710542403807040415060930200c06d402290010211c5
  | 5, 4, 6 => 0x8a6020074e54a80380801c1b51ec182580801d4cf0600e0200c50600e0580c04144c0600801c5a5008180dda901d4180380c0405256a00e020071054260380801c7051e8020140801d402004040211c50080e69c0753d44c060010102c5130180102c1154180440e0102c5
  | 5, 4, 7 => 0x600e0301015d4020604e020075060b40200c0e54020605d0301052900f038081294772580801c415060740380801d402144083a47f5008510200c1154020d00801c4150600f174040b14020980801ceb5088010200712941803c0e0b06c50600e010d106d4020600c040805
  | 5, 4, 8 => 0x8818038070414026a80e020075008180380811141829c082ec1b5374960200710545c6380801c41500805020072454180382f0102c500801020d40314a00080801c3d50601602007245418050ff01c10517018038040b14020609602007503c1402007105402024ac020075
  | 5, 4, 9 => 0x380801c411f94020600801cf150600f2580801d4180380801c6550600f3c00801d4183b4080301b52900e0204a0e5402004080309250600f1380801d4710605d0200750ec180380803145c0613e020075008a724c081294020606f0382c50099d1740801d48f0680e100075
  | 5, 4, 10 => 0x85d014040b15ac0600e020075008092d0bc01d4180382f0301052900e05808129402061ab0200750380801c3d06d55d038080304150605d058040b145c0600e03010503c340200739145c020071684152900e0204a149485060160200750600e0582c1b141a24c0801c415
  | 5, 4, 11 => 0x600f020073c54180140801c1b52900e0204a15d42d0140e0200750049f0200706d5860600e0200750082602007201401020070841b500801020076b54020605d0b06c5008360384a0414000980801c394130180500801d40229008128805058140200710548f0a80e100075
  | 5, 4, 12 => 0x8090040801d40224c0801c905008090200711541a0389f0200750002d0140801d0182242a0200750600e1b8074554020604b0200750080e01c104a54182580801c395008261740801d5af0380801c4156b8180380801d4022c8010200c50605d0b40801d4023dc14100075
  | 5, 4, 13 => 0x801020071815b10600801c80500818020076c14183c0160200750609b6400801d40e0200740441500801158080315420600102007550818020071154182580801c5250604e0580801d41813401020075008186300801d42d0140801c2c50604d0200711549602007104685
  | 5, 4, 14 => 0x6016010ac0b140a0605d02007500818004040b14180380801db35008180102c115402039b201c415008182588d01d5650389f0200750605d1d00801d402060b301ce65218180040801d4023c0050200750600e0102106d4860600801c455008a84600801d41825816020075
  | 5, 4, 15 => 0x90a24c0812940e0640801c4152900e0bc0812945c0500801c4150091a039560414e702007200415170a40380812940e0200700c4150081808c0801d402204010200c56d80e6d4071054ce06001020075060290380801d4516d00e020075060960200715d4ce0600801c455
  | 5, 5, 0 => 0x83e0200710540206008031b750600f004040b14000080e0204440600f0102c1154a000805020075008010200766d4023f0010102c506016020073c541803d4b0200750083c020071054180380801c385170260380801d402061980203050600e0201506d51e06096020075
  | 5, 5, 1 => 0x1d4181740801d5b80380801c415304310380801d51900805020075170181e40801d40216c0801d495008180040c041402060e90407f5008180301011543b060a70200755940e020071054220384001ccd5204880380801d4660380801c41500818020070c9402098ac020075
  | 5, 5, 2 => 0x600e020076f14186900e0200752584d0200710540e02007104d751742d0140801d4023f0010301050081816c0801d402061bb0200750080e020076e944c00805020075008186e40801d4182582f020075008370380724940229801020075170182580801d418038040b0685
  | 5, 5, 3 => 0x8fc16c0801d4000140801c1b40605d0200706d4852100801c4150603c09c0801d5320240e0200750ed170380801d41852c160200750600f0040c0414180388d01c1b50600f03010115402100070405a51300e0200710540221c0801c4150140e0200706d4240980e0200c5
  | 5, 5, 4 => 0x3d0020140801d4933280801c41524c0801c4a06d4770600801cd65008180042c1b14a01340801c415008180b06c1154184c80e0102c50603a0380801d400134010200741f4180380801d4180380c0406850140801c2c06d418058010102c5008960102c105418058040b0455
  | 5, 5, 5 => 0x600e020076fd402061140102c56f8310380801d402004040204a52e80e02007309402038086f4415130180f80801d402038043444150080e04c4001d47706096020075099630380704140e0200761c4154680f0040803140208c0e020075008180d00801d44c0603c020075
  | 5, 5, 6 => 0x60740040801d4181d00801c45506163038080314020380801c32500809038040b14dd06096020075008a40204a58145c0618e02007500805020070c9402005c0020075060160040c0414962100801c41500896030101054180580c0404550000208c0801d0022e40801c415
  | 5, 5, 7 => 0x468160040803145c0600801c5a50600e020071f940e0102c1041b51c49602007105402020070b0325060010bc040b140f004040204a502818020f901d4000080801c32423c2203840031402004070414f5008a7020bb105402704050200750600f0d00801d40206134030105
  | 5, 5, 8 => 0x1f4181740801d5ac0600801c455060010bc0c04151903c5d0200750ec182d0bc01d5700600e42c2c51ec0e020071054480600e0200750600e50c0c041424098a70200750000216c0801d04c1740801c415174050200706d4020606f0042c50980e020071a15190440e020075
  | 5, 5, 9 => 0x6d818039b501d4020600e011c250080f0140801d402020072604150080e01021105402060040b0915008df020071055320980e0200750600e01c104f54180380801d01500801020400314182580801c6850380c0404106d40f0389f02007500805020071054180d016020075
  | 5, 5, 10 => 0x170180d00801d40a060ad020075008f00040801d4020380805441500818038040815c30380801c4154100f0380801d40e27c0801c525008180f00801d5480602d0200750085d020070c940a2580801c415464350380801d51a0042f0200c517096020074e54710600e0102c5
  | 5, 5, 11 => 0x26740801c915060961340801d4180380801cd75130180140801d4180b80e020075008050580801d44f0380801c4150600f0f00801d4097100e0200750602d038040b14710600e0301050605d020071f94020380801ccb5
  | 6, 0, 0 => 0x8a4039330204a6008181e40801c106008180380801ccd60600e0580801c7f6008182d00e03010600818039c80200760081824c0871c07623c180a80e020076008187180e0200760600f0380801d1c63d0180380801c6860080e02007128416000020200720041503816020070b04160080e020070c04160080e021c501c416
  | 6, 0, 1 => 0x5c00206118020076008182d0bc01c4160600f0380838c076008310380801c1062d818038080301b600002060930200c5008182d031020076000020040801c9053d0020600e020f360080e4c00801c4162800206137020076000020388d01c4151700e020071054f60081834c0801c416008a7004081000760600e010080b01b6
  | 6, 0, 2 => 0x818038072d41060085d020070b04161ecfc0600e0200760005c038080304150600e020075581b61700e020071046860080e0113001c41600002060a73a410500096020071041b500818038040200c60000e0200715c4150080e2f007040416008182580801c106028180380801c106000021740801c415060ec03816020076
  | 6, 0, 3 => 0x8182200e02007623c220380801c416374020600e020076008182b40e2cc076008f706014020076008180380801dc9629c311240e02007629018038ca020076060ad0380801c1b60080801c45105496060810380801c1b606001020071281b60600801c4a1141b65d0020600e0200760080e0203f1054f6000710600e01c105
  | 6, 0, 4 => 0x600e01c1006d1560089e0600e0200c600818039cb01c106354180380801c1b6434020600e020076374180380801c4165d0022200e020076008180380801d6a600818038087280c617018038160200766d8020600e0200760011e0380801c415061a3038160200c61308f0600e0200760600f0380801d15623c0e0580801c416
  | 6, 0, 5 => 0x3c0e02007128416008184d80e01c106008180040801dcf6280020600e0102c62901803c0e0200c6008180380801dce600818039cd0200c6008180384003010607c5c0600e020076008180380801dcc63f01803c0e0200c6060160040801c0c60600f0380801d4960089602007030416060160200703045654c020600e01c106
  | 6, 0, 6 => 0x8b40980e0200c60600f0380801ccd60000203808128a9500016004081000753d0022580801c41600818021d201c4560600e0580801d2a6000022a00e0200750080e4c0071054f600818038080314f6009d10600e0200c6000020dc0e100075068180380801c4a6088180380801d2a600818039d0020076060240380801c416
  | 6, 0, 7 => 0x8010204001c4a6008010109f020076000020600e010d15750020380801c416008180040801c4160080e0200715441607cf40600801c45631c18038160200760600e0580849007603c0e4c00801c41600818020071144161340e0580801c416008180dc0101c106009d30600e020076000180380801d875008180380871c0c6
  | 6, 0, 8 => 0x80e0200c104bd6008182d00e01c106008b4020bc01c416061370380801c1b60088f038011000760096e0380801c4160088f0384001c45600818038080306860081802007115d76008187580e02007600818258082ac0760600e0200c0401b607cf406001020076008f723c0e100076009d50600e020076008a40600e020076
  | 6, 0, 9 => 0x818039d9020076760020600e0200761301829c0e02007654c022900e0204a6000022900e12810529c0e0580801c4165d01803c0e0200760380801c412401b6008a42200e02007629018058930200764640e020071041b60600f038040200c6008180d80e0202c646818038080301b6464020600e0102c62800206026020076
  | 6, 0, 10 => 0x81802007114e460089e0380801ccd60000223c4001c45500818258e7020076008180380876c0765c0f40600e021096008c70605d0200760081824c0801c2c60081829c0e020bb600818038040200760608803c0e0200761700e0201d01c4160090a0380801c4160600e0580801d1c62d8180380801c1b6008187680e020076
  | 6, 0, 11 => 0x8fc020071144160600e020072a41b6008180040801cd06000022700e0200750088f0600e4900762901a0380801c4a60609639c0801c41600818020073404560080e2b00801c416000020980e01c10500818038080700c60081829c08100e96008180040801ce46130020600e0102c60000223c011000750005c0380801c415
  | 6, 0, 12 => 0x8a42d00e0204a600002060a7020bb51700e020073a4416008187740e0200760081837c04020076008a40040801c4160088f06189020076008a4020071144160602a0380801c4a60000e0bc0801c415008fc0040801c416290180380801ddc61c418038081000761700e020070b04160600e0580838c076008185b00e0200c6
  | 6, 0, 13 => 0x29018038070401b600818038041004a65b80f0380801c4160081801c10115de60600e0580801d15629018038081281b62901803c0e0200760081829c082cce963f018038070401b600818038ed0200c60600f0040801c41600818020071152060600f02007114416008370980102007607c1868c0e020076280020600e030106
  | 6, 0, 14 => 0x7c0206008030456008010100801c416009980380801c416008182580801d09600804020071144163f018038160200c60600e0580801ddf60080e01c103404160600e0580801d496008b40980e020076008182580e01c10600896020bc01c4160088f060930200760600f2d00e01c1060000229c31020e950001f0381d01c415
  | 6, 0, 15 => 0x8180380471c0764640f0380801de1603816020071284161708f0380801c41600818038077801060600e020070401b600018038040b01b507c02060010200c6000020607901c105464020600e030106060260380801c1b629018038160200c600818038d1030106130181740e0200760600e0200c06cbf6008180380c0409d6
  | 6, 1, 0 => 0x290180380801ce260081803808030e660600e020071046860600e010081281b678cf40600e0200760600e0580801ccd60600f03804020076468180380801c1b60081a0600e01c1064281a0600e020076088180380801ccd600002060ed0200c50005c03c0e0200750080f03807040416000020600e0200c50081878801020076
  | 6, 1, 1 => 0x818004b80200c60080e020077984160088f0384001c1b6060010bc0801c0c6008182e008030456464022040e020076464020040801c4a60081803807041e5600818038072ec106000020609601c1050000a0600e01c105038164c00801c4160600e010070401b61dc020600801c806000020c40e01c1050080e02007790416
  | 6, 1, 2 => 0x2901a0600801c456008180380801de960380801c0c1041b60080e00408030416009260600e0200c6000020380801c3d507cf40600e020f360600e058040200c67a05c0600e020076008f70389f0200760080e0200c11441600818039e70200760080e0040801c2160004c0605d0200752140206096020076008a4038081004a6
  | 6, 1, 3 => 0x8180140e020076008260380810007600818039ec02007600818039331000760600f0384001c106000010bc0810007500801020071054f628002060b40200c65d018038160200760080801c451054f6008180380801deb6008360040801c4a60080e02007105ea62781803c0e0200762901a060010200760080e0049f020076
  | 6, 1, 4 => 0x600f0380871c07600818038080306c603cb40980e020076008183f40801c106008182d096020076000020200c114415000020040801c2150600f0380801d4f6008b40c40e020076290180380801c3963d00e020071041b6208020600e490076008180380801c5e60007b0600e02007506088038160200763d0020600e0102c6
  | 6, 1, 5 => 0x428180a80e0200767bc020600e0200760600e020ab01c1b6000020049f0200753bc0e020071054f67b8020600e0200c600818038087b40760088f0393001c4160088f0600e0200c6008182d0a701c10620802061890200760000200408030415170a70380801c416000cf0600e01c105008a40680e0204a607c182200e020076
  | 6, 1, 6 => 0x180380c0401b5008180380801df26008187c496020076008185b00801ce660600e01c1006c6860000234c0801c41500818020070405a6000020600502007507c180380801dce61700e02007105396290180380801c5260001803c0e0200c500818038087c0076009170600e020076008180200c1147f60600e4cc0801c1b6
  | 6, 1, 7 => 0x8fc0600801c806008183b008030456008260380801cbb6464020600e01c1062901803816020076060160040801c41600818038070409d6000022d0bc01c415008180140801c2c60000a060b4020075088a40600e020076008187cc0e02007606016020071144160600f038080b00c60600e0100801c396000022d031020075
  | 6, 1, 8 => 0x8d506014020076008180200764845600001020071281b5008180d80e01c106009f50600e01c106008180380801ce66280180580801c106008180d80e0204a6008a40600801c806060b40381601c106000180380801c705008181e4081000765c0020380801c4160081847c0e020076008183b0010200c600818039f4020076
  | 6, 1, 9 => 0x130020600e01c1060080e05807040416088180380402007600818004b80200760081825808100076008f70380801c416008fc0605d02007602818038081000760600f5b00e020076008182e00801c456280022900e0204a60083103808100076008180040801d9260600e0200706cc960600e0100801c526000d90600e020075
  | 6, 1, 10 => 0x8180100801c806008182980801c4160080e020d401c416008180388d02007607c0203807040416290180380801c576008a40605d02007646402060790200c6060b4038080301b60081824c0801c4a6008180380801d8460616c038070401b6008180040801da160600e05804020076000dd0380801c415000020600e0700c5
  | 6, 1, 11 => 0x464022900e0204a60080e0200c1041b6008187e00e0200c6008180380801d2964b0020600e01c106009f70380801c4160081803808031396000240380801c4151700e020071284160001f0600e38c075000020600e010215008b4098a70200760080e02007105f6623c1803c0e0200c60080e0200755c4163d0020600e030106
  | 6, 1, 12 => 0x3d0020040801c4a60081817404020076000020040801c4150001803808030395008180380427c2c6008d523c0e100076008180380801c6c61700e4c00801c41600002020071144150080f2580801c4162781803816020076008a70380801c3d600818039cb10007600818020072602c600818039f90200c600818038083e00c6
  | 6, 1, 13 => 0xa000826020075464020980e0200761700e2100801c41600801020070b0416208020600e0200c64641803c0e01c1060080801c2c114416008fc0040801d9260600f038070409d6008370380801c4167f0180380801c1b60600e0100801c5760600e0584001c10600818039fb0200760080e021fa01c41607c180381d01d156
  | 6, 1, 14 => 0x18038080305250080e40c0801c4160600f0380801ce6654c180380801c1b600018038070401b50600e0200706dfd6008180dc011000762d0260381602007600818098082f00760081803808030806008180040801c7f60600e0580801d4f6258e70380801c41600818020071147f60001803808425ce55b9500600e020076
  | 6, 1, 15 => 0x20600e020155000220600e0200c50600e01c2c0401b6008180380801d166008183b00801c4561c4180380801c0c6008180380801e0060600e020400301b6009500600e0204a6008a424c0801c4a60080e0200724841600818038087fc0760600f0380801c2c6008180380801caa6008182d036020076008187f80e01c106
  | 6, 2, 0 => 0x80e8080801c41600002060080308050600e058080b00c60009639c0801c4150604d0380801c416508020600e020076008181740e0200c678c020600e02007600a010600e0200760600f0380401c2c607c18038080740c63dc1a0600e02007600018038160200c5008181340e020076009500600e01c106008183b001020076
  | 6, 2, 1 => 0x4b0020980e020076170020600801c45600818039300200c60096b0600e020076008180380801e0660080e02007814416464020600801cd66008180393001ccd6280020609602007600a040380801c416008180380880c0760081803807030106008180f001020076000180380801ce253d16e0600e0200760ec182d00e020076
  | 6, 2, 2 => 0x1803808030575170a40600e0200760091a0600e0215660000f0040801c41500818038bc030106170180040801c4163d0020600e01c106000020605d0200c50600f0380801c6c60000f0200711441517018020071144160088f0600e71c076218020600e020076170fc0600e020076304a40600e0200761700206001020076
  | 6, 2, 3 => 0x818039f9020076290180382f020076008180380801e09600818020074a84564640f0380801c106060010bc0801c416008180500801c106008187e00e0200764640206096020076820020600e01c10600002060fd01c1053dd650600e02007623c18038070401b6008a40600e0219260081881c0e020076000a4038081281b5
  | 6, 2, 4 => 0x80e0200c5584160081800408490076000260380801c1b523c18038160200c6008c70600801c4560080e02007778416008180212401c456008360c40e020076338020600e02007623c220600e0200c6008180380801e0b60080e020071060a6008182580801c90600818038040b0416008180040801d2a60080e020ab01c906
  | 6, 2, 5 => 0x8960580801c416000660600801c4550000e020071046855401803c0e01c106008188340e0200760080e0200778441617018038040200760088f25c0e1000760600e020070b03960620c038160200c617002038070404165401803c0e0204a600002060070405a50004f0600e0200750081829c0801ce66008c706001020076
  | 6, 2, 6 => 0x818020074704560600e0204001c1b60600e058070409d6008180380801e0f6008a70040801c416008a7020071144160600e0bc0402007607c180381d01cf36008a6020071054f607ca40600e074076008181740502007678c1803c0e0200760081803a0e01c10613c180380801c2c60080140c081000760081803804021926
  | 6, 2, 7 => 0x600e0580801c2c6008184f80801c416060960380801c1b6088180380801c2c60081803a110200c6750020600e0200c60081803808030556008181740e0200760380801c4106ce46840020c40e0200760600e020070b0526008180040801d1c63d0022900e0204a6000a00601601c1050600f03807030106464180381601c106
  | 6, 2, 8 => 0x20600e234075170180380801d4f60081803c0e0102c600818020070b080623c18050ff020076008181bc0e020076848020600e02007646418038080301b6008180040838c07607c1803804074076000020140e0200753d0020980e020076008182d0082f00c600818020e301c4563d01803c0e01c106000020600801c805
  | 6, 2, 9 => 0x170180380801c68600818038044c0076000182580801c1b50080e010080b04160080801c45200416000020605d0200750600e3e0070401b60090a0600e0200c613018038010200760600f038083e0076008050380801c2c6130180380801c4560600e020b301c1b60600e0580401c2c682002060b40200760081803930020076
  | 6, 2, 10 => 0x9170380801ce6600818038ac0200c62d80203808030416008180389f01c1060600e020070b05760080e0200763c4163f0180380801ce5600000008050200741700e02007104bd684c020600e0200760600e2100801c416008180040801d1560005c0600e0200c5008180380c0404160000245c0e0200750081802007115156
  | 6, 2, 11 => 0x160040801c415000020140801c2c5000180382f0200c50004c0600801c455000180440e020075008fc060010200c623c220600e0200760600e0580801c6c600818038070b06c60001602007114415008180040801d496008fc06008030456008183f4081000763d01803808424106008180380801e1460081802007115496
  | 6, 2, 12 => 0x8ad0380801c416008810380801c41600801020071284168581803c0e01c10613018020070b04560620c03816020076060110380801c2c60600e020c001c6860080801c4a1144160081803807042156008310380801c0c6008a4060010200c60080e24c0801c4a60080e02007558416008a4060080304560004c06001020075
  | 6, 2, 13 => 0x1803c0801c805008014c00801c4160088f0600801c8b6000020040801d925009300200711441600a180600e01c1060600f038080305560600f1740e020076008180040801ccd60081885c0e020076008180204001c5a60081802007114cd60080e0200c104a96008a60380801c4162800229c31020076130180040801c2c6
  | 6, 2, 14 => 0x81801008030456864020600e0200760000224c0801c4a5008180380c040d06008a4060b42f0076008a4038082f04a60281802007040456008182d0a72cc0760080e020074e54f63d002060960200765c0022a00e020076008180393001d4f60001f0600e0740c5060b429c0801c1b63d0020c40e0200760600f0380801c4a6
  | 6, 2, 15 => 0x600e020073441b6000020380801d2950600e058070301060081803808030bd60081803c0e0301060001803c5d020075008fc0040801d4965d002060010200765d0020600801c456000022980801c415008180381401c10678c180381602007628018058081000760600f0393002007600818004040200c60604d03816020076
  | 6, 3, 0 => 0x17018038080740763d0180381601c1060090a0600e0200760091a03808030416009370380801c416008182d0042f00760080e0200c040416008a40600e0211c60600e020072401b6170022580801c4160600f1740801c2c61c4180380801c41600818220010200760001829c0801c39500a1a0600e020076008182200801c456
  | 6, 3, 1 => 0x9d10380801c4a6170180380801c2c60080e69c0801c416008180380801e1b60600e058083e0076000020dc01100075130180380801c1b62900f0380801c4a600002098082f007507cf40600e01c10600818038160102c65c0020600e38c0760005c0600e02007500818038070404160011903c0e01c1050081829c0801c806
  | 6, 3, 2 => 0x1700e020071144160602658c0e0200760600e02007128396170180380801ce960600e0bc0801c2c6208220600e020076008a4060010200760081829c5d020076008a40600801c456008188740e0200763d018038080301b629c310380801c1b60081803a1c020076060b40900e01c10600818038040211c60088f0384001d096
  | 6, 3, 3 => 0x8180100801c4560091f29c0e0200760600e0200712852600818258082f00760081803807040e463d00e0200742441606024038040200767501803c0e0200760600f0380801c5560004d0380801c4153f0710380801c416008180d8010202c6008182d00101c1061700e0040801c4160080e02007104a96008182d007040456
  | 6, 3, 4 => 0x24680e021565008a4038070404160005c0040801c415088180380801c4a60005c020071144150600e058080305560605d03816020076008a40380812841600818258080304160088f0601401c106000181d80e0200750081800404020076008fc03807040416008180380801d6f6008186600e0200760080e020ab030416
  | 6, 3, 5 => 0x2038040b0415008260380801c4160600e05930020076060a70380801caf60600f03807040416060ad0a80e020076008fc2900102007600818020071288060085d0140e020076000010bc0801c415008180380801e1e65c0020600e0200c64281803c0e02007606016010ac0200760600e0580801c4a6000180580801c805
  | 6, 3, 6 => 0x2901803c0801c456008180044001c1062d0240980e0200760081887c0e02007600818100070404560080e0100812841600818038160301060001817416020075008f70600e0200c60091a0380801c4160080e0040801d1c60088f2d00e1000760089e06001020076218180380801c7f60089e0600801c4560080e02007040416
  | 6, 3, 7 => 0x8b409801020076008fc004040200760081803808031f6607c8f0600e0740760000217405020075008b40980801c456008180040801d4f600818038080315760600e0200712857600818038083500c600818020071154f64640f038081000760605d0580801c2c62901803c01020076008180380801e2060080e01007040416
  | 6, 3, 8 => 0x7c020040801c4a61701829c0e02007600002060083a47f52900e0580801c4a60000206008030455008a403c0e0204a6008181d00e02007606001020070401b60600801c101141b6000020040801d1c5000180380801ce550085d0140801c2c6008180380442c2c6009f70600e0200c6000180900e0200c50600e0201d01d156
  | 6, 3, 9 => 0x818004080b00c60000a060070404552901a0600e0204a6290180380801c686008180202c030456008181e40801c4160081829c0e02192600002060ec020eb5000024f80801c41506217038160200760600f0040402007600818038b80301060088f0600e4c00760600f0100801c45600002060010200c53f0180380801c686
  | 6, 3, 10 => 0x75018038160200760600e0580801c55603c0e020070404160081803808030926008182580801c416028180380801c416884020600e01c10600818039030200c61700e020071041b60080e01c101054f600897004081000760080e0200c2d44163d0020614b020076170180380801d396000770600e0200750080e02109030416
  | 6, 3, 11 => 0x81803804020f36008220600e01c106008c70600e0102c6000023f0010200c5000020040801d495008181e40801ce4623c0e0204001c1b6000020600e3e0d055204c0600e02007600826004081000760000e2100801c4150600e0100801c686000020380c0404155c0020600e020076008182d0bc01ce66068180380801c106
  | 6, 3, 12 => 0x8fc2580801c4163d01803808101096008183b00e0301060001803c010200c5008188880e0200c60001803c0803045507c020600e01c10600818038083e4076000020204001c5a51c4180380801d9260600e05807040416000dd0600e0200750088f060010200c64281803816020076008f70600e0200760088f06008030456
  | 6, 3, 13 => 0x600e020070841b6464020600101c1060088f060b42f00762901805801020076060240380801ce6600818004070409d6008180380801e236008a42580801c4164640206007040456290180580801c4562081f0600e0740760081801c10274456000020393001d4f5008b4038080304160096c03807040416170180380801c4a6
  | 6, 3, 14 => 0x18038080306851701803884020076008180040801c2c6008180d80101c1060081803a2601c10600818020070b04560600f2580801c4160602a0380801c1060600e27c0801c1b600818038080322560600e0200c1041b60081803a2401c10617018039300200760600e0bc0801c4a60081803c96020076060240380801c2c6
  | 6, 3, 15 => 0x8180040401c2c6008960100801c416008b20600e0200c6060160100801c456008180390302007600818010070b0456000022900e0211c51700e0200763c4160080e0200789c416008a4038160204a6000710380801c4150080e020072d4416028180204001c45600002220010200755c01803c0e0200760609639c0e020076
  | 6, 4, 0 => 0x61320380402007607c1803c0e01c1060080e0204003041600018258e702007523c180900e020076008180240e02007654c020380801c41600002038070404150080e72c0801c4163dc1803c0e0200768a4020600e0200763d0020600e021e16008f70600e71c07607c022900e0204a6008188a00e0200760601600404020076
  | 6, 4, 1 => 0x80e01ce90404160089603808030416008fc0040801c2c6008180395e1000760600e0580801e2b6008180040801c6c6009360380801c41600a2a0600e01c106464020603402007600818020071b04560004c0600e0102c503816020070404160600f038083500760080e01c2c0404160080e02007129396214020380801c416
  | 6, 4, 2 => 0x89e0380102007600818038b80205560600f0040801c2c6008b40380801c4160600f020070b045600018004070401b5338180380801ccd60001801c101141b5008a406114020076008180390b01c10600896020071054f6008180200c114806008181742d0200760602a0c40e020076008370040801c4160002658c0e020075
  | 6, 4, 3 => 0x8182b40e0200c6008182040e0200c60081845004020076170020600e01c10678c02060010200760088f038070404160080e0044001c10678c020600801c4560600f0390302007600018058010200c50600e020071041b6428c10600e0200760000225808030415000180580803045506074038160200761dc180380801c806
  | 6, 4, 4 => 0x60960580801c416008d50600e0200c600002278010200750600e020070b06860088f06014100076008b20600e020076008180500801c0c60096b0600801c4560000f038070404151701803807040416008182581602007600818004070301060080e0040801d4f6000180380801c6850090a0600e0219260081801c0c040456
  | 6, 4, 5 => 0x23c180500801c1b63f00e020071041b6290180042f020076008180380801d9b6008fc0600e0102c60600e020073401b6008c70600e01c10628002038080304160600e0200706ce465c018038160200760080903804020076000020044001c10500818038088b4076008180380801e2c60081824c0801ca96000770600801c805
  | 6, 4, 6 => 0x600e0580801e306000021e40801c41546402038080304160600e0580835007607c180381601c106008184dc0e0200c60088f0384001c0c6008960380801c416008a40609301c10603cb40380801c4162900e020071041b63dc180381602007600818038080322f6008188b80e0200760080801c45778416008a40600e0102c6
  | 6, 4, 7 => 0x3804020071041b60080e3e0070404160600f0380801de16008960201d01c416170180380801cbd60080e01c101053960081a0380801c416060010bc040200760081803a310200760081801c10114e0600818020f901c8060080e020b301c4160081802007168416008180380801d2b6008b400408100076000a40680e0204a5
  | 6, 4, 8 => 0x6016020070b04560081868c0e01c1068c8020600e02007600818004080305560081817401020076130180380801c7e60600e0200706ce26008180380801d566008180200c154456008181740801c45607c18038080301b61700e02007040416000022580801c4150000a0380801c415750180380801d156060240380801c4a6
  | 6, 4, 9 => 0x8184c00801c456008181bc010200763f0710600e0200c60080e100071054f61c4180380801d4960081803808030a96008182980e020076008a40613e020076008182b40e020076008180040801c4a6060160040801c2c600a330600e020076008310380801c7f600896020070b04160081802007128456280180580801c416
  | 6, 4, 10 => 0x8a8180381601c1065c0180390b020076008a40600e030106008b429c0801c41600002060a6020075008184f804020076060a70380801c6860004c0600e01c10503c960380801c4160000e05807040415008fc0600e0301060081825c0e0200c60081803807041496008180380704115600818005300200760600e05903020076
  | 6, 4, 11 => 0x80e020073444160000f2580801c415170182580801c416008a40040801c4a6008184dc0e020076008a402007128456008188d00e0200c60000e0200c1041b52d81803c0e0200c6008fc0040801c4a60380801c4106c6861700206096020076008180980e0200c6000180042f0200c5520020600e0200764d80e0580801c416
  | 6, 4, 12 => 0x8010100801c4a67500206001020076008180380801e366750020600801c456280020600801c7f610ca40600e02007600818038070423560600f2b40e0200760600f0040801c4a60600f020071284560080e0200710490600818038040301060600f0380801d566008181e4084900761981802007115de6464020380801c416
  | 6, 4, 13 => 0x600e2e00801c1b60600e02007128686008a72580801c4161c4a40600e020076008181740801c1b6001420600e0200750081803807041ce60600e020076481b6060a70a80e01c106000181340e0200751701803801020076000020240e0200750089e0600e0301060081802007201de6170180380801c456130020380801c416
  | 6, 4, 14 => 0x896020071053960005c0600801c4550081801c101144160002a0c40e020075008a40600e0204a6008180389301c106008fc0600e01c10600818038082ac0c6061230380801c4a6008180c40e0200c60090a060010200760085129c0e0200760602a038082cc0760090a0600801c4560600e0580801e2c64b0020380801c416
  | 6, 4, 15 => 0x8180980e0200760088f0381410007603c0e020071049060600e0200706e3761c418038040200763d018039cb0200764640f0380801c416008180500801c4164681803c0e0200c6000860600e0200750600f4dc0e0200765d0022900e0204a600818038073cc1060005c06001020075008180040704041600818039330200c6
  | 6, 5, 0 => 0x818039c00200762d818038160200c6008360040810007600a380600e0200760600e020071fc1b613018038190200760380801c2c1041b6000ce0600e02007500818038040204a60089602007200416000020609301c105060010bc0801c2c60000e020071041b52580e0580801c416000020600e0102c5008310380801c3d6
  | 6, 5, 1 => 0x61a30381601c1062800229c0801c416060ec0380801c1b60600e0580801d56631c750600e0200760080e02007104c36000181d80801c4552145c0380801c4164640f0380801ce46000960580801c415008fc2900e0204a6060b429c2a02007600818020071156f60000223c14100075008182580801d4960090a3f001020076
  | 6, 5, 2 => 0x5d002060790200760080102007040416008a40980e0200760080801c1011441600818038040b06c6008964c00801c41600818039cd01c1063d0020380801c4162901803c0e0204a6008fc0980e0200768e4020600e020076060ad03816020076060160040801c4a60089602007128416060160200712845600896020070c0416
  | 6, 5, 3 => 0x8187880101c1060600f038040204a6008180d00801ce4600002020071684150623c0380801c6862804c0600e020076008180381d0301060600f0380801c1060001803c0e0102c50600f0980e0200760080929c0e020076008a4038040204a60600f0380801e3b6008b40980e01c10600a3a0600e020076170180380801c1b6
  | 6, 5, 4 => 0x4640e0580801c41607c022040102007646818038160200c6061370381602007631c180380801c1b60600e0212401c1b6008180380c3ac106008180380801e3d6008180382c0301060600e020074a81b60600e020c001c1b600826038040200763d018038084244160005c0380801cbd554c020600e0200c6000020600e030105
  | 6, 5, 5 => 0x8010204001c0c6520020605d0200760081829c0e0102c6000770600801c455008a40604e0200763d018038070423e60381602007104906008a4060790200760088f0613e020076000020040801c4a5008180380801c916060e70380801c4160081824c08100076068180380801c0c64644c0600e020076000a00580801c415
  | 6, 5, 6 => 0x170960380801c4165c0020600801c456009d60c40e020076008a406096020076028a40600e0200760600e020074701b6008182d00e0200c6008a40c40e020076008182d1cd02007602818020071144160081825ca70200763d00f0380801c41629c0e020071041b600a3f0600e020076008fc06096020076008a40380871c4a6
  | 6, 5, 7 => 0x8180380801dc26008f706001020076170180380801d8f60080e27c0801c416008f70600801c4560001803c0e0301050080e020070844160600e020070403960600e020e301c1b67bc020600e01c10600818020070b0916008181e404020076008180380801c7e65c00206001020076008180380c0406c6000020600801c915
  | 6, 5, 8 => 0x8180380801e40600818038083e06c60602a0380801c0c607c020600101c1060600e01c1006cbf607c020600704045600818020f901c456008182d008030eb60005c2580801c4150088f0040801c4a60600f0380801e3d61c4180380801c2c629018038160204a6009fc0600e02007600818258040200760281803804020076
  | 6, 5, 9 => 0x600e058040204a60600f5b00e01c106060010bc0801c4a6008181740e0102c60600e0580801c10600818038b8021566214020600e02007600018038160102c506026038160200760600e020075241b600818038081000c60081803807040e660000f0040801c4a5008180384001ccd60600e0200706d1560600e02007040526
  | 6, 5, 10 => 0x81800503020076000020600e0b06c5009982580801c416008182b4ac0200760081840c0801c4560080e01c1055c41628002060b401c10603930020071041b62805c0380801c4160080e0500801c416008180380c0423e6008a40600801cf1600818038041000c60380801c4a1041b60600f2d00e0200c60081802007040806
  | 6, 5, 11 => 0x4645c0380801c416000020500801c4153d04c0600e0200763d00e0580801c4160080e02007104c265d0180380801c1b60088f0600e01c1060089602007104bd6000022900e0204a5008180380801e41600818038081286c60600e0200704057607c182040e074076000020605d0102c5000b60600e020b550080f0389f020076
  | 6, 5, 12 => 0x600801c451041b61dc18020071148060081802007200c66008181380e02007600a420600e0200c6000180381603010500818038070420062d0240380801c416008260380801c2c60080e01c920404160602d0380801c2c60600f038081000c60080e0204001ccd6000020980e02007507cf40380801c4160080e5780801c416
  | 6, 5, 13 => 0x181d00e02007500818038080309d64b0022700e02007600018020071146850088f0500801c416060b4038070401b6000020600801cd650088803808100076008182580e0200760088f2900e0204a6008183c00e0200760080e02007104e46290180380801c1b606001020071041b60081803a0301c1060600e020071a1f66
  | 6, 5, 14 => 0x8189140e0200760600e0100801c1b600002060f00200750081803807042096008180d80e0200c6009f50600e0200c6008181e40801c2c6060740380801c2c6060b4038160200c60616c0381601c1068fc1803816020076000020604e0200759101803c0e020076000180040801c68500a430600e020076000a403c0e0204a5
  | 6, 5, 15 => 0x208020600e01c1060600e0bc0801c106008182580801c2c6028180380801c2c60080e02007254416008181740801c91600818038042b02c6008182b4b42f00760081820c0801ccd63d0022a00e02007600818038042cc076170180380801c1060000f0980e0200750000206096020075068180380801c416918020600e020076
  | 6, 6, 0 => 0x600e058081000c62d80206008030456750020600e030106008182d0a7020076008a40600801c5a6008180380801cf160600f2580e020076008180380801e476000220600e01c105000e70380801c4150600e100070401b6008960040801c41600896020071144160080e0200726441607c0203808030416008d5060b42f0076
  | 6, 6, 1 => 0x8180100801c5a6000020600801cf150001803c96020075008182b4010200760600f038f801c106008180380801e4a6280a406016020076008182b40801c456008180380801e496008180040801d566008180380704248600818020075584560600f038082cc0760000a020071144153d05c0380801c4162d802060010200c6
  | 6, 6, 2 => 0x840020600e0200760600f2d0a70200760605d0b40e0200760002603816020075130180380801c416008a4038071281061d4180380801c2c6130020600e02007692c020600e020076008f70611402007628018058040200760088f0600e1000c623c220600e01c106000a4038160204a5008180380401c9d6009500600e0200c6
  | 6, 6, 3 => 0x80e0203f01c416428710600e020076008182d0262f0076000181742d0200750600f0380801cd160080e2e00801c41600896020071041b6008182580801d3960081803804021e16464020040801c4160091a060010200c64640202007114416008184dc010200760091a0600803045600002060fd0200c5008184dc0801c456
  | 6, 6, 4 => 0x8f70600e0102c61301803c0e0200760600e058082cc076008a70c40801ce960600e020070b01b60088f0384001ccd6008182580801c8060081803808030e065c0020600e0102c60081852c0e02007606096038160200760605d0b40801c2c60080e0224c01c4165d11903c0e0200760600e01c102741b65401803c0e0200c6
  | 6, 6, 5 => 0x8b40380801d2960080e020ab01c4a6008a4060010204a60080e020071fc416008180380801cc3600a2a0380801c416008a4060081284562145c0600e020076000020614b0200750001825816020075008a40600e021566062450381602007600818038010102c60600e058f801c1060081803a4d0200c600818038040b0456
  | 6, 6, 6 => 0x600e020071b01b600002060010102c50000801c451041b500818098010200760080e93c0801c416008180200704045600002060040b04550081803808938076008ec0380801c416008180980801c4560080e42c0801c416464a403c0e0200760380801c4106df66009440600e020076008182580801c3060000a0600801c805
  | 6, 6, 7 => 0x600e0580801cd160001a0380801c41500818020070b05a60613748c0e0200760600e021ff01c1b6170020380801c4164640f038040200760081805004020076008189400e0200760081846004020076060b429c1602007600818004040204a60081801008128456008180384a040d0600001020071041b5008180040801c106
  | 6, 6, 8 => 0x613668c0e0200760600f02007040456060ad4c80e020076008c70380801c416280180580801c2c6464020600801c80600a510600e02007600818038010301063d0020040801c416280020605d020076008fc0040801c1060608103808074076008180380c0404567a0020380801c4160080e020074a84163d00202007114416
  | 6, 6, 9 => 0x80e020e301c4160600e020070406860080e2ac0704041694c020600e020076008180389f0200761700f0380801c4160090a0c40e020076000020600103010500818038040b01b6464020605d020076000020600c040455170182580e0200761301803816020076009c10600e02007600818020071165260600f0040801c106
  | 6, 6, 10 => 0x18020072001b50091a038010200c60600e0200c1541b60080e020071051560605d0380801c1b6008f70600e0204a61ec020600e020076130180440e0200769441803c0e020076008183c80e02007600818020bc01ce66008182d0010200c6028a40600801c456008182d008030456130020605d0200760005c06096020075
  | 6, 6, 11 => 0x8c70603e02007600002468010200c5008180380c0401b6000181740801c1b5000024dc010200750600f0380801c2168a80e0580801c416000180900e01c1051300e020070b0416008a40389f020076028180100801c4562805c0600e0200762901a060930200760004c0380801c415008ad0240e0200760080e02007105496
  | 6, 6, 12 => 0x8182b40e0102c65d0020380801c4164640f0380801c2c607cf40600e0200763d0020600801c806008180380801c4160080e01d0904041600818004081000c64645c0600e02007600818020400304560081803808748076008180380801e5460605d020070b01b6000022580801d395008182580801cbd60600f0389f020076
  | 6, 6, 13 => 0x20980801c4550088f06014020076008fc0380801c41600002060340200750080e0200c1054f60080e004040204a607c022700e020076008180380801ce464304c0600e0200760600e020071a0c963d0020605d0200761700e0580801c4160625003816020076008180d00e020076374020380801c416009040600e020076
  | 6, 6, 14 => 0x600e0589f02007629018020071141b60089639c0801c4160080e021db01c41600818038077841060080e0100801c4160600e0580801c216008180380801c95603c0e0204001c4a603c0e0109f02007600002004040204a50600f0380801c416008b4038070404160000209801020075008a40380801c416130c70600e020076
  | 6, 6, 15 => 0x2818020070b0456008360380801c4a62900f0380801c416060010100801c1b60080e1000704041606004020071141b623c1803c140200763f00f0380801c416008260380801c60600818004082cc07600818020b301c4560600f0380801ce46009c10605d0200760081825801020076008182580801c456290180040801c1b6
  | 6, 7, 0 => 0x8180200734445600818020072004160600e0580801c416008182040e01c1067a05c0380801c416214022580801c416594a40600e0200760600e02007148416000185740e0200c50600e020070b07e603c0e0100801c4160080e02007104686000180380801c7e520802060140200760600e020071043960084f0600e020076
  | 6, 7, 1 => 0x5c0180380801c1b60000f0389f020075130020600801c456008180440e0200760600e0580801ce4606096020071041b60600e0200715c416008181740801c41613c1803c0e0200760080e004081000c600a560600e020076008182580801c1b6008180388d01c4165941803804020076008180380801e556008180040801cd16
  | 6, 7, 2 => 0x1301803804020076038160100801c416008182a00e0200760080e020070b0416008ad0980e020076008180dc36020076008182d0bc01c0c63dc180380801c1b6000020380801c415478180380801c41600002004081000c50080e02007105816008180380801e376130fc0600e0200763f00e0580801c4161300206001020076
  | 6, 7, 3 => 0x20603c0200750600e0640801c2c6430020600e0200760000f0380801c415170180380801c4160600e0200700c2c6464180380801c686170020600e0200767b8020380801c4160080e020071b0416008180f00e02007606001020070b01b60600801c2c1141b60081803a4f0200760081803c5d0200760081803807040a96
  | 6, 7, 4 => 0x170fc0380801c416464021e40801c416170020040801c416008180f80801c2c617002020071144160000f0380801ce45170180380801ce46008a803804020076280022580801c4160000225801020075008c70600e0200760084d0380801c416008180f00801c2c60600e0bc0801c41603c0e020070b04160080e02007104aa6
  | 6, 7, 5 => 0x8183680e020076008180200708445654c020040801c4a6008180380801d4960000e0200714841531c1803c0e0200760080e020072004161700e0100801c41628002060ad0200760000e02007104395008181741602007600818038ee020076464022580801c4161ec180380801d4961701803c0e020076008970980e020076
  | 6, 7, 6 => 0x8180049f0200762580e020071041b60081827c0801c4560085d0380801c416008180040801c2160004c0600e0200750000e0580801c415
  | 7, 0, 0 => 0x280020600e02007041c0223c180380801ccd7000020600e020077398020600e020070315670001829c2a0380801d8020600e0040801c417008180380801c45105c00008182200e02007600174008180380801d8000081803807424106000020600e010080318000080e4c00801c416000020600e020073358008a818038160200760004c0600e020070b18000080e02007128416
  | 7, 0, 1 => 0x81803804020070b1c000005c0380801c415000020600e0100801d802290180380801ce9700818038040201d01dc000000206093020075464020600e02007041c02290180380801c2c700002060b4038070418023f0180380801c2c7000020600e020073cd800008a40600e0200760000206001020071058000081802007114416000023f0180380801d8022901803808074077
  | 7, 0, 2 => 0x20600e021c701d800008b40980e020076008180380801c4106dc00008180380801d4f600002744180380801d8002901803c0e020076000020600e7340801d800008180384001c106000fc0600f0380801d8000089e0600e0200760088f290180380801dc020600e0100801ce970001868c0e0580801d9ee008fc0600e020077008fc23c180380801dc020600e0204001d097
  | 7, 0, 3 => 0x20616c0380801d97007c020600e020077008180380801c0c041c0000818038083a40c6008a4060a70380801dc023f01829c0e020077000020600e0200c3ad802060b403808100077000020600e0202c0318000600f03804020076000020380801c412f5800000020600e0200c5000020600e020071a18000600e020070401b60088f0600e0100801dc020600e0100801c6c7
  | 7, 0, 4 => 0x8a40600e02007129c00000020600e020075008fc0600e02007129c0007c02060010200760011900818038070418002901803816020076000180380801c1b2fd80000818038070409d60001f00818020071158003f01803816020076000000600f038080314000088f0600e0200c6000a00081803807041802060b40380801cbb70081829c0e0100801dcf4008180380801c107
  | 7, 0, 5 => 0x600f0380801d4a00081803808100077001ee008180380801d800000020040801c415000020600e020071b180000002020071144150088f0600e0201d01dc0028002060b402007646402060b40380801dc020600e0100801c4a70000203801020071058000600e05804020076000020600e010070b18000080e02007114416000020600e020070b1800008180380801ce66
  | 7, 0, 6 => 0x81829c0e020070b1c003d0020600e01c1060090a290180380801dc004640206079020076000182d00e0200706d8000081829c0e0200760090a3f0180380801dc000081803807030106001e3008180380801d9190081803808100077000000600e058080314020600e02007030b574b002060b40380801dc0223c180380801ce970001803c0e020070b180000018038070401b5
  | 7, 0, 7 => 0x20605d0380801d80007c1803808074076000000600e0580801d400000220600e02007500018038081000706d80223c1829c0e02007700002060a7020073a5800000180380801c5253d002060b40380801dc020600e010ac020077000020600e02007201802060b40380801c0c7000000600e020070e54020600e02007040417000020600e020f801d8000080e020071041b6
  | 7, 0, 8 => 0x3d0020600e0204001dc00000180380801c57500000008181740801d4820088f0600e02007700818038082ac07105c0000818039300200760081803c0e02007041c020600e0204001c0c7008181740e020070b1c00008180380801c4a60000000818020072014000600e0580801c2c6008180380801c10341c000600f29c0e020076000020600e0200c15581f008182040e020077
  | 7, 0, 9 => 0x2428180380801d8022901803801020077008fc0600e020d401dc02290180380801c457008f7290180380801dc00060a703816020076001190600e0200706d8020600e02007424417000025b8180380801d800750020600e020076000020600e020071558000600f0380801c4a60088f0600e02007129c00008a40380801c4a60008f088180380801d800008181740801c2c6
  | 7, 0, 10 => 0x8182d00e02007105c005b81803c0e020076464f4008180380801dc020600e0040402007700002290180040801d8020600e0100801c4570000229018020071158023dc1803804020077000000600e0bc0801d41f008180380801c107000023f0180040801d800008fc0600801c456008180381602007041c000005c0600e020075000020600e01c101059700081803804020077
  | 7, 0, 11 => 0x818038040200706dc0000002060010200c500000008180200c115402060960380801c4170090a060a70380801dc003d0180380801c1b6008a40600e0200706dc020600e0204001c417000020600e004080318000081803808030456000020380801c101058000081803c0e01c10600018038160200712980000818004040200760000206004020071158000001f0600e074075
  | 7, 0, 12 => 0x8180200711540000818038080301b600000060240380801d400008180380801df660081803801020070b1ca0008180380801c417008180380801c2c115c0000818038083500760001f0081803807041800008180381601c106000023dc180380801da083d0020600e0200770081803c0e0204001dc005c0020600e02007600000008182d0bc01d400008182580801c416
  | 7, 0, 13 => 0x2810180380801d800000023f001020075464020600e02007391c000000203807040415008182b40e0100801dc00008180380801c926000020600e40c0801d8020600e020bc01c0c707c02060b40380801dc020600e02007104907000020380801d09105800008180040801c2c6000020600801c2c115919008180380801c41700002060370380801d8000000206001020075
  | 7, 0, 14 => 0x22580e02007105802290180380801c1073d0020600e02007105c023f0180380801c10700002060a70040801d8000081829c0801c456000000600e020071a1400008180380801de16000020600e020077798020600e020070b01b7000180380801c4106d800008b40380801c41607c020600e0204001dc000001803c01020075000000600f020071154020600e05808100077
  | 7, 0, 15 => 0x24681803808031800008184dc0e02007600818038082f007105c00280020380801c41600002060ad0380801d800008180040801c4a6000020600801c4a115800008180380801d56600000060160040801d400000022580801c4150000006016020071154020600e0100801c107000b600818038080318020600e0040801c4a7008180380801c4a115c000081802007114806
  | 7, 1, 0 => 0x8184f80801d5190081803808490077000020600e010081298000000e020071041b5000020600e02007041800000020600e0102c500002060260380801d800000180042f02007507cf4008180380801dc00008a40600e0204a6008182b4a70380801dc00008fc0600e01c106000fc1c4180380801d8020600e020071281b7000020380801c41241800464020380801c416
  | 7, 1, 1 => 0x1c4180380801d574464020600e02007700002038082f007105800008182d00e0200c6000020616c038070418022901a0600e020077008184dc0e02007129c00000020040801c4a500000008180380c0414000080e0040801c4a60001803c0e020070418000081803808030b560088f0600e02007041c020600f0380801c417000020600e021090318003d0020380801c416
  | 7, 1, 2 => 0x464020600e0100801dc00000022900e0204a5008182d00e02007399ca0008180380402007746402290180380801dc00008180dc01020076000020600e01ce90418f4008180380838c077464023f0180380801dc00008184d80e020076000180381602007041802060a70c40e020077000020600e0204003180000818039cb02007628002290180380801dc020600e0580801c417
  | 7, 1, 3 => 0x18038040200706d80000818038f801c1063d0020600e02007739c000080f0380801c416000020600e020b301d85c008180380801c41700000008181e40801d4020600e0204001ce9700002060960380801d800290180380801c1b6000020600801c457799743d0020600e020077000fc0600e0200706d8020600e4cc0801c4a700000008260380801d4000088f0600e01c106
  | 7, 1, 4 => 0x4c008180380801d8000080e0580801c416464020600e020070b1c02060a70380810007700119008180380801d800008180380801cd16000180380801c1b1a18a0008180380801c2c754c020600e02007129cf4008180380402007700002060b429c0801d802060b429c0e0200773d002290180380801dcf4008fc0600e02007700000008182580801d4000000a0600e020075
  | 7, 1, 5 => 0x20600801c10115802290180380801c417000f4008180380801d8023f0180380801c417008180380801c1055dc020600e0040801c107008180380801c10115c020600e0201d01c0c7000180380801c2c06d800000180380801c1b5008180380810007129c020600e0109f020077001190600f0380801d9ee464020600e0200770012c008180380801d84c008180380801c2c7
  | 7, 1, 6 => 0x8a40600e0580801dc00008180389f0200760081829c0e02007031c00008180380801c2160081803c0e0100801dc020600e020070401b7000f40600f0380801d8022901803c0e0200773d00223c180380801dc00000a006016020075001190600e0580801d8020600e0100801c4170005c0080e02007105800000020600801c5a53d0020600e020070b1c00008180040801c106
  | 7, 1, 7 => 0x2818020071154020600e0110b0200770000203804020071058020600f0380801c2c70001803c0e02007105800008a40380801c4160000223c180500801d800008fc0380801c416000020600e0200739180223c180381402007700818038160100801dc020600e020070b04170001f3d0180380801d800008180380801c416000004640f0380801d4003d01803816020076
  | 7, 1, 8 => 0x8c70600e020070b1c00008c70600e0200760000003c0e02007105400170180380801c4160005c008180380801d800000180040801c1b5000000600801c4506d40000a2a0600e020076000020380801c2c105800000020380801c415008fc0600e02007525c0046402060010200760011900818020071158020600e0580801c2c70001803816020071058020600e02007105397
  | 7, 1, 9 => 0x4c0600e020075000000381602007105400008180380801d4960088f0600e020074a9c000080e02007105396008180380801c412f5c023f01803804020077
  | 8, 0, 0 => 0x206001020075000020600801c4550081803801020076008180380801c456008180380801c4a600018038160200750081829c0e0200760001803c0e020075008180380801ce96008180380801c2c6000020600e0200750081803808074076000020600e0200c50081803804020076008a40600e020076008fc0600e020076
  | 8, 0, 1 => 0x20380801c41500818038160200760081803c0e020076008180380801c4163d0020600e020076000180380801c1b5464020600e020076280020600e020076008180380801c106008180380801c1b6
  | 9, 0, 0 => 0x20600e020075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf1113949fff95e7fc44fe727889bce4f113fffffff80003040f4707ffe579f
  | 0, 1 => 0xff10000183c7a3e038065900777635b0eed9677fff85c1fc44fe72788934c4
  | 0, 2 => 0xeeec6b783c00003c444e526081e8e0f1fe69bfe224d313fc40a420776cb3b
  | 0, 3 => 0xfffe6989e227f393c440000788934c40003fffffe20000307800407f89ffe4
  | 0, 4 => 0xf1100001e227f3933c391e1f8f80000f113f9c9fe200003c440a420001a860
  | 0, 5 => 0xc1000001e2205213c7c0000788814840eec0637e3e00003c7c0a4278f80000
  | 0, 6 => 0xf113f9c9e227f393fc4000de0f1e8fbf11000001dd80c6fc44fe72608088a0
  | 0, 7 => 0xf11139498207a3803bb018df889fce4fffc0607e2205210000f47c7889fcfc
  | 0, 8 => 0xc103d1c1fff85010f870b8387016340fffc0037e3fa72fc03b000df88934c4
  | 0, 9 => 0xff10290983dfa3ef07b000dfffe1484c103d1c1e2227293c4400007ff81484
  | 0, 10 => 0x3e1ffffffffddf7c00090207f89fce4fffc063601dffffffc7fff3e7868ba3
  | 0, 11 => 0xc10241801dd80c6fc7cfe7e7ffe001bc10fd1c67df85c7fffc000078880000
  | 0, 12 => 0xefd6f7fff85013c44b1adf8881404c1e0000182000003c7c0a0278889ca4
  | 0, 13 => 0xf113f9c9e2232cef078f4700776431b0003f9f9e3e05010383ffff8001ffe4
  | 0, 14 => 0xfffc2e09fe205c13fc4000078f814840003f9c9e3e7f393ffc00000001fcfc
  | 0, 15 => 0xe0c06060007adeffff0181f8881484fffc0007fffff393078f4700777ffff
  | 1, 0 => 0xc1e3d1c1fff80c0fffff47de0f00018c1efd1f7ffffff93fc49a621f081704
  | 1, 1 => 0xff13ffc983c7a3e3c449a620001eb7b3efc2e3fe227f393c7cfe7e7f889ca4
  | 1, 2 => 0xf1f3f9f983dfa3efc7f0a4ff8881484c103d1c01ddb2cec383018180000000
  | 1, 3 => 0xf11379c9fffffffc38065907f89fce4c1e3d1f183c7a3efc440a427f8e1787
  | 1, 4 => 0xf1f3f9f983c7a3e307800007f89ffe43e13fffffe27ff9ffc4ffffffffe8f8
  | 1, 5 => 0x3f9f801d80003c7cfe7e6081a8e0f1fd397e0000000003b000dff89bce4
  | 1, 6 => 0xc1efd1f7fffd8d6c3bb000078f9fcfcf1126989fe27ff93fff0001fffe1704
  | 1, 7 => 0x13949e3ffa3ec03b0000608120c0f1113949fff80063078f47c7fff77df
  | 1, 8 => 0xff13ffc860205013fff000dff8977c400ec000001c00063ffc00007889ffe4
  | 1, 9 => 0xfffc0001fff8006c03b000de081e8fb00e00031820000000004e5260f6001b
  | 1, 10 => 0x3d1f67c385c13ffcfffe788934c4c1efd1f01ddb2cec3bbf5bd80008820
  | 1, 11 => 0xf1f3d1f1fff80c03fff00000001fffc3e1c28099fdfafeffff0a020077ffff
  | 1, 12 => 0xc1ec00001c180c0c000fffe0000001bf11029080007ff93fc49be218081404
  | 1, 13 => 0xfffc0001e226f393078f47c67f7ebfb00e2c0b1fff80c6f04044500076431b
  | 1, 14 => 0xff13ffc80007afec00000007ffe9ca4f1102909e3e7f3f0f840b8278f9fcfc
  | 1, 15 => 0xc1000001e3e00003c7cf47c7ff9fffccfe00001e226f393fc44fd27ffedfbf
  | 2, 0 => 0xfff00001e3e05213c7cfe7e7ffffffff11379c9e3e0501003bf47dff880000
  | 2, 1 => 0xc1e000007c205c13fffde727fffffe4f1100001ffe7fff3c4400007f881484
  | 2, 2 => 0xff1fffce0007ff90000659de081e8e0cfec0607e3e7a3e3fc40a0260f00000
  | 2, 3 => 0xff13f9c9fff80063c7f00000777635b3e1c2e0fffffffffffffff260f1a8e0
  | 2, 4 => 0xf1fc0037fff80003fc4fff2788934c4f1f00001fff80c6ffff0b821f081704
  | 2, 5 => 0xfff0290983c0006c3bb018dfffffcfc0eec0637e2227290038000c00760018
  | 2, 6 => 0xf1f3f9f9e3e4d313c440a420071e878f11379c9e3e00003fc40a0278ff34df
  | 2, 7 => 0xffffffffe3e7a3e0000ffff9f081704cfec0001fe205c10038000c7f89ffff
  | 2, 8 => 0xc103d1c1fe27ff90f84fff27f89bce40eec0001fff85213078f5fdf8fe0000
  | 2, 9 => 0x1fff80003c7cf47c7f8e0003f1f3f9f81c180c0c0030001fffffcfc
  | 2, 10 => 0xe190701c058d03fc4fff278f9fce4fffd39480007f3f307b00007f889ca4
  | 2, 11 => 0xe0c0607e226f3933fb00000707eb7bff100001e227f39003b018df88974c4
  | 2, 12 => 0xfffc28099fdfafeffc400000776cb3bf1100001e222729003bf5bd9f7e171f
  | 2, 13 => 0x30102809fe24d313c440a4267f7ebfbff13ffc801db2ceffff6fdfe0f1e8f8
  | 2, 14 => 0xfffc003783d8000f3fbf5fdffffffe40003fffe0007f39307bf47c7fffbce4
  | 2, 15 => 0xfffc0037e3ffa3e0000fe7e6081a8e0ff1c06060007f3903bbb1ade0f00000
  | 3, 0 => 0x3e13ffc9fff8527f078000007060303c1efd1f7e227ff9000000007ffe1404
  | 3, 1 => 0xf1100001e3e7a3e3fff0a4278fffcffff1006000007ffff078f47000760000
  | 3, 2 => 0x3e102e081dd80c6cf870b83fffe001bff1fffcfe2227293fff018de0f00000
  | 3, 3 => 0xf1f3f9f983c7a3e3fc7fff39f0e17040eec8637fff80c0f078fe7e78fffcff
  | 3, 4 => 0xf1f269b87c385c1ffff000078f80018f1f13949fe205e103bb018d8001eb60
  | 3, 5 => 0xfffc0001fff80c0c00044107ffe1404f113f9c9fe27f393c449a627ffe0018
  | 3, 6 => 0x3e1c2e0ffffcd37fc4400007f8e00000003ffc9e224d313ffc0b8207000300
  | 3, 7 => 0x3ffc9e2200003c444e520001ffe4c1efd1f601c0006307bf47dff880000
  | 3, 8 => 0xf1126989e3e7f3f3040906078880000fffc01001c07ad83ffcfffe7889bce4
  | 3, 9 => 0xf111394800058d6fc44de720076001bf1126989e22481003bb218df889bce4
  | 3, 10 => 0x30102809e227f393ffcfffe7ffecb3bff13ffc9e2227293fc4fff2788977df
  | 3, 11 => 0xe0ec6b660205013078f5fd8077ffffc1ee41b7e3e7f3f3c449a6ffffffcfc
  | 3, 12 => 0xf1126989e2200000380659060f088b8fffe69899fdfafefc444e52608088a0
  | 3, 13 => 0xfffd9641fffffff3c474e53f889ffe400ec0036000000003bb44107ffe9cbf
  | 3, 14 => 0xff13ffc80004d313fc4fff27889bce4f113f9c800058d6fc7ffe7ff8fe001b
  | 3, 15 => 0xf11379c983c7a3e00000a427f89ffe4f11379c9e3f80003fc4bbe26781ebe0
  | 4, 0 => 0xff11964000000c0fc4400007f89ffe4ff11bf49e3f8006ffc44e520070c838
  | 4, 1 => 0xe0d9677fffa7293c7c9a6267f7635b0e000600000000003b8659c7ffffcfc
  | 4, 2 => 0xf1f13949fffb2cec00044100776cb20fffe6989fffcd313c7cba6e7ffffce4
  | 4, 3 => 0xf1f3f9c80000006fc7cfe7e788934c400000007fe27ffffffffffe7ff9fffc
  | 4, 4 => 0xc1000101e22272903bb90207ffe00000002c681fe258d03fff441007004300
  | 4, 5 => 0xeeec68183c7a3e3c7f4e5f8006001bf1113949ffe7ff93fffde7267f1ebf8
  | 4, 6 => 0x379c800010c6c380000067f1ebf8fff26989fffc8103c44de7278881484
  | 4, 7 => 0xfff3ffc81dd8000003bb1ade0f1fffcf1102909fe27ff93fff9a627f89ffe4
  | 4, 8 => 0xeec8637fffff3f3c7cde727fff635bfff3f9f9ffffff90380b1a000060003
  | 4, 9 => 0xf1ff79fffe3a7e9f078b06c78fe9ca4ffffffc801d8006c03b000d8000c820
  | 4, 10 => 0x1fe27ff903bbb1ad87060303fffc863660205013fc4de72788934c4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x53351b5a13210213220e0007bbfbfff01107fffffff0003220e00004404000
  | 0, 1 => 0xfe83800193c703e16f666eb566572525bb59b5bfffffc1ffa0ff8052ad32d6
  | 0, 2 => 0xaddae5ad93c700014894694e4e1c0d0a42664534a94cb4bfa0e0002d52cd29
  | 0, 3 => 0xffffe5adb507000295680005225325200007fffff6f0003278e0407f41ff00
  | 0, 4 => 0xc9938001d907c8024d186e8f6fdc000ec838001ffb7000000000007b37bf7b
  | 0, 5 => 0xc88380019327021327ce00000880084257c7fffb7ef0003278e00064f1c000
  | 0, 6 => 0xeddbe5adb76f36b7fa0e07fe4f1c0ffc88380006ef8ffff6a0e680209a80ad
  | 0, 7 => 0x537d1bff9307020095f197fe4c9c084ffff9a0391070000000007c008800fc
  | 0, 8 => 0xc89b800dffff3400d871f83d6db72adffff80a4a492354805f007fd2013200
  | 0, 9 => 0xff93810993d703eb27fe07fffffc084c9b7815aa40234036a0e0007ff1c080
  | 0, 10 => 0x361c7fff5995c94a91299297f41c000fffffffe02f8fffffa2ff813294b2aa
  | 0, 11 => 0x815a01ac26f837ff27ce07e7fffc0ffc89f800e6ef8ffffffce00076edc000
  | 0, 12 => 0x17c7fffffff34154cd59297641f200c9f7815b936f02b7fffff83a0008000
  | 0, 13 => 0xffffffff4ab434a7278e04004404000000001f9dbf7c818d831fff80003f00
  | 0, 14 => 0xfffffe01fd07fc03fe4e00064f9c0840000000193e70003ff8e000000032fe
  | 0, 15 => 0x240864040000fdeffffff8180800080ffff800fffff0003278e0001bbe3fff
  | 1, 0 => 0xc9e38151ffffc80bfffe07fe4f1c0f8c9e781f3ffffff5bfa0f9001b003f00
  | 1, 1 => 0xffdbffad914700a295f997f80003fff363c7e5fff6ffeb76fde07e7f41cd00
  | 1, 2 => 0xede3e5f193ff03fc05f007fa9008000c9a38150b7fb37fcd831f81809a00ad
  | 1, 3 => 0xf6037e01fd4ffca56a066807f41f200c9f781fb93c703e4056006b1b8e3f87
  | 1, 4 => 0xdbf79bfb93f703fb27ee06b7fdbffad36007ffffd07fc07fa0ffa97fffc0f8
  | 1, 5 => 0x1bfa02f8035bfffffffe0b180f8537d1bfe02f803fc01200297f41ff00
  | 1, 6 => 0xc9e381f1ffffc94ab32a00076fdf2fe815201a9fd97fd4bfffe0017fffff05
  | 1, 7 => 0x1b5bdbff03fc05f000040a100d041310159ffff03f727fe07fd6ed72d6
  | 1, 8 => 0xff93ff0824003403fa9e014d6417200017c015a02e803f7ffde000299abfad
  | 1, 9 => 0xfea78001ffff00a40090014e441c0ff017001f993470000000068064f5c052
  | 1, 10 => 0x1fe6c38fc03ffeffff52a132d0c9ff81f0b57b34bffbbffbda9128d29
  | 1, 11 => 0xffff81f1ffffc803fffe05680003ffe361c7e0f93c703e3ffff90300123fff
  | 1, 12 => 0xc9ff8000240834040001ffc000000ffa55a01080000feb6dd69feb120c3206
  | 1, 13 => 0xffff81adeefefc03230e02876f5f2fa88c280a1ffffcbfd048405400be00ff
  | 1, 14 => 0xfffffffe0000cbe80050002ffffcdad53350109ffc7ffe0d851f82e4f1c0f8
  | 1, 15 => 0xc9c38001dbc700036fde07c7ff1fff8ede38001fd07fc01dcd5fd6addacdad
  | 2, 0 => 0xfffb8001dbf702136fce07e7f41ff00f7377f5bb7ef341405f007fffdbc0ad
  | 2, 1 => 0xc8c380006c20fc13fffff807fffff84f77f0001ffeffff54cd40007fedc084
  | 2, 2 => 0xfe87fe020000ff580000694e4f1c0f8dbe79a0393e703e3fa0e68076f5c000
  | 2, 3 => 0xfe839a01ffff03e3b7fe00056ff72ff36047e03fd97fd4bfffff8064f1c0f8
  | 2, 4 => 0xedff81fffd970003fffffeb52ad3200dbe38001ffff34a7fffff831b0c3f06
  | 2, 5 => 0xfff3810993c703fcd9b1fbdfffff2fe244864a4a622361005e007f00be00fe
  | 2, 6 => 0xdbe39bf1dbf7cb5a05480426471c078f75b7fadffff0003fa0f90052bf32ff
  | 2, 7 => 0xffebfff5dbf703e00001f949b0e3f07dbe78001ff6ffc14058007c7f41ff00
  | 2, 8 => 0xc8a38051fd4ffca4d861feb7fdbffadfeef8001ffff0003278e07c6dffc000
  | 2, 9 => 0x15801adffff03ff6f8e07c7f4fc007edfb81f86c38fc1c0070003ffffc0fc
  | 2, 10 => 0x48a180515905c803fa0ffeb64f9c084ffff9a000000ffff279e0007fdbcdad
  | 2, 11 => 0x24087e07caf6cbfbb7ae0001b063f7bfea7800193a7035005f06ffd6ed72d6
  | 2, 12 => 0xffffe401b7ff37fffffe0002d40cd00ec838000824202a001b1fbd9b2e3f57
  | 2, 13 => 0x361c7e0fffb7cb5a94480426df3cdf9fe97fe0a02f837fd6a96694e4fdc0f8
  | 2, 14 => 0xffff80f793ff001fb7ff97fffffffad01587ffe0000340327fe07effffffff
  | 2, 15 => 0xffff80afb7ff03e0000197c6441c000fe879a020000c802b20b90064fdc000
  | 3, 0 => 0x36007e01ffff03ff278e054090e0d07c9e781fe0220fe1004400427fffc004
  | 3, 1 => 0x5335015bdbf703fbfffe056e4ffc0fffe839a000268ffff278e06800be00ff
  | 3, 2 => 0x37587fac02f803fcdd71febffffc000fe83fe00a64236a3ffff92964fbc000
  | 3, 3 => 0xc9fb81fd93e703f3fa3ff819b0e3f0509fc81ffffff0003278e07e6dffcdff
  | 3, 4 => 0xa57a65fc6e78febffffe05476fdc0fedbf79b5a6e20fe10489069480003f00
  | 3, 5 => 0xffff8109ffff341d4cd46d6ffffff07dbb78109fd07fc0204480427fffc0fe
  | 3, 6 => 0x36087e05ffffcbfe956806b7f45c00000007fff4afccb5bff8ff801b003f00
  | 3, 7 => 0x1587fadffb700014dd46fe80003f84c8cb80a402f803ff27be07dffedc0d6
  | 3, 8 => 0xa5126509dbe7cbf200080007f41c000ffff8101fd07fc03ffcfffe7bb1bff8
  | 3, 9 => 0x411101080000c94b4ddc6fe801200fff77f65ad4ab4c9482292014fbbfbfad
  | 3, 10 => 0x24006401ffb7ff5bfffffffffffcd29ffffff5aee7afebfff6ff8052ad32d6
  | 3, 11 => 0x240864a424283417278e6fc80243fff817e01ffffeffff6956997fffffffff
  | 3, 12 => 0xf7376400022000016a96694a0b080f8ffffe401b54f34a54cd468029928da9
  | 3, 13 => 0xffff9a01ffffffe14cf46d7d2ad3fd600000000024002a16a96694ffffcdff
  | 3, 14 => 0xffb7fe000000cb5bfe8ffd469a18dd0dbd39ba80000cbffb7ff97fa9be80ff
  | 3, 15 => 0x53357fffb7cf37e400000427f41ffadf77b7ffca6fa0002b76b96b7641f200
  | 4, 0 => 0xfe839a000000340548040007fe1ffd05a819a014afc03ffff6e6c22d52cd29
  | 4, 1 => 0x12041a52b76b36b76fde06a76f5f25224006400026800016a866947fffcdfd
  | 4, 2 => 0xdbe39a01fd4f34a548046802d52cd00ffffe5a1ffff0352b76b96b7fffcd00
  | 4, 3 => 0xdbf79a000000014bb7ef97c7b01b2000000000ffd07fca7ffffffeff51ff28
  | 4, 4 => 0x1000101eefe36b6b32b9292ddac00000006401fd07c803fffe69484404000
  | 4, 5 => 0xaccae401dbd7cbe94cd46d6800e00ff53211a01ffc7fc03fffffeb6df1cdf8
  | 4, 6 => 0x7ffe000000016a0600076f1f2f8ffe3e5a1ffffc94b900d90020988084
  | 4, 7 => 0xfff7ff5ab54b0000012192964f1fff853110109ffa7ff53ffff9427fedff84
  | 4, 8 => 0x1a849a03ffffcbe3fffffffff65f252ffe3e5f1fd97fc02b32b92900040002
  | 4, 9 => 0xf77f7ffea66a36b6270a06829be8dadfffffffe007800bc01b003da440c000
  | 4, 10 => 0x1fff7fff8220392900000000ffff800000200013ffffffff641f200
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 599 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 599 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 599 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 599 then wireAt i else 0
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
  | 4 => 47
  | 5 => 1014
  | 6 => 1594
  | 7 => 242
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xec0b44f8e74bfc20d5fd708dd0e2b68ace48ea6ecb1433dfc45d37b0c3e89b4ec1fc036fbddce637ae92e597ac4ef03aa09c93b1a04c9b7798d5991c792ac26078ecc99b60bb94725f76c1a55a000a78557de02155420903471fa6a446ad48c2416f5b473cff93b93920685e33c8eb202e6eede62a175fd62361a95f219e38eb1e489d4d1d2275031c77b5a018bad7071692d367137689e712513ca01011e2ef0fc1eab50e861e650964c27809599111063fd3120331ea78019990f8
  | 5, 0 => 0xbcc4b800b4ddc100b197b130b0fa4140b0d67040b0343ba0a7ca2f70a77074a0a4d98f509f7b9f709d43ae409b30680090d89e409000cea08f926db08f5de2408d3f6f208bbd92b0848cea5080f917907c0bf8607a998fb07711ece0762d0a0075411a507416ac9073cddbf072833b5070dc97106c0f4580670fc1e05d5cf5e05d05874058874e5056960490547bd8d04f932e604b93946040cdda2038955bd037d01c0037667580362bb6e0354fb3e033350e5031d9c1703004e0d02ed568002e412be02e3b84b0285408a02720b9e0208c12901e0fd8f01d4d20c01ccc12c013ae3fb011ae7d600ad474a00804c56004beb59004bbc7f00387fa9000f134a
  | 5, 1 => 0x166584f41638c3bb163457641615db4215ed3b1d15c5e30815a567d11560b5c3153a84d114fbbb4614f3645614ef54f714e17f6b14de3d761490f3f614779be21444e9a214448efc143a7c8c14392a991411cb65139f2aed1318f7d912dfdfd912c7958e12c4629712b8615112a81bdc12984978125f6971121d8da511b080991198566810c1652a10bb4004109bb60c105d1849105acf6e103889220fcdd4410f98cfe10f80898a0f6258eb0ef46d2c0edb7f830ea7bf630e8b87490e524d070e26af9c0de343b40ddb6daf0d4525620d3c1ecd0d31214f0d2bd7c90cd1bba60cafbeeb0c5ebf740c3c624f0c2768cd0bfcb3fa0bef51180be8a85d0bdfa3d2
  | 5, 2 => 0x20d64b1e20ae469f2091cd02207cbbfc207bfe9820517ce6202d27e02005ca661ffbfc3c1fdcfccd1fac04021f9d1b671f578faf1f574fb21f39698f1f33f5eb1f3073e81f16380d1eb230811e33f1491e25405c1e190f321dd045a41dbf8cda1d832bd71d51b3fd1d1c39c61cd3ab391cc9ea9e1c9fc53b1c8854931c6a4b3d1c5c3b6b1c53b5c41c1f54c71c04fe5d1bd9f8db1bba121d1bb506231babf34a1bab6e4d1b6a66aa1b2261851b1c9f491b1b4dc01ad06eae1acef4621aa838441a9e8b7f1a0eeefd19dfac4e19d45e50191eea111916787a18d84a0d18ca15b418afffba18929a5018807325183448dd180dd6bc17aadc8f173946ea16da975a
  | 5, 3 => 0x2bdb6a922b7f58ae2b6cd7692b6c394f2b5b9fca2b4045342b0ba7902aef39fd2ac685a42ac640122a770e7429eed68b29a8b8a8290cc5f128febe8f28e68b1228c8d6a328b0b643288871c127ca4e83279c54e1273bee41272fecfb27169e16270d4b4926fc623b26b8d4c426b547922696c9d92654e857263ea34a2639b6ff261a1b7725e9bec52565d7d125566b30255006622545768f2515df97250263f424ec2d9924daffc624b530382467f932244e9dae241b821623c7602023a1d14b2386ad3b2372253e236bf8d622ba7355228c5669225561142220d9162217a9c7220ce31321b1db4421a8b22c214c89cf2144ce08213fe935213f32c221120bca
  | 5, 4 => 0x34e16d4434be89c434b28fa434ade1b234934baa3476ad5e3423b29834238f2d3421bf4f340ee0d033ceb6f633a7ff9233a02fbf338dc3b73365a53033337731331f106232d12be332ab7cf332824dab3280022b327c30a53239015d322c386b320ec84b31e9092331cc04f831caf46a31bb3ba431a5e982319cf35931981efb317c0cbe316b436a313538243130ea6d30eff11d30d9c37930d945002fd44b0c2f8b23d22f88752f2f827f0f2f6813902f4653d02f311d632e7e89452e7cf4072e3ae20c2de845de2dce53392d86cedf2d7b7faf2d6eed902d4c01ff2d36d6a52d24ee4e2cfc09c52cddf2a32ca958eb2c8dfa692c2d2a2b2bea8ca22be701a5
  | 5, 5 => 0x40ab793d409393a7405b81034052559b403a3a063ff9a3b23ff1a0cf3f92b1f73f4f968e3ee287813e928f473e52ab9f3df345f63da34dbc3d9a5dd23d68d77b3d2050a73cf96d553c940be03c372f6f3bde8bc63bb594213b570a603b3d53b13b35d0863aac20e73a5bd97939dd637b39dccaf939bd2dd139b3aa64398d6b4139648ad63948fa6f39257ddc38faabee38c5b57c38bc53ca388a81eb38780115385e680f3858dffa385620ee381cfe80380e6fd538030bdb37fe38e537b7545a37a3a63237968d90379676db378fc4aa3759a6f0370c5b163709acd336f1a51836210c3a361bba47361023343608384335e20e6435dac39635d93f85358acb5c
  | 5, 6 => 0x4d3b4fd74d3684ef4d2dcd814d08ad684d067d404d030b484cd06ba44cce776c4c0c080f4b30794d4b0e33014acf36b94a91f9574a3802ca49f2580949e80a9049ca170b49c3a8d5497a1ed149256d5c4917e91e48fdad4348db646d4883b3aa483ca7a747a671f047a30576472e25f7460b6396460819bd45a31ea64595f1a2456df0c24522cd7744f1175844e7826a44e0d989447ac904446b10bc441d599d43e8630643d5b6c94385be8f434e69a7432f6490432808d34311ae9242e90c8b42e0d82a42d9e01e42d8109942d7cb6542d1c49e42acb9b7429830834287030441f7033241f56b7941f0a538419c71714182401c417fb8ae4109729f40df9819
  | 5, 7 => 0x584d6a3b58381a565828010057b370dc57a10be5579f947d579d53785795313857609835574d5b3e5724440a569084d25640c0b155d83b7f55ce091c554f6acd554f5969554221b9550d7fce54f1168454b5562d54a94c92549545695493a5435476401554655df354296b6453fff6cf536d61d5535da61052fb530652ed79fa52b9fb645272f2445233961a5209c6df51f9726951d7be1851ba2bb951a243e1516bb42351395022512afc2d510a014350ecb8d550ba090950aebb195041d6d250401c384fc90e354fb7294a4faf070a4fa71ff44f7915fb4f6731104f442bd54f18529b4ed344f94ecaaa114ec2b80f4eb590ae4e3e3a0a4e18b1994d7dc5bb
  | 5, 8 => 0x628f69c0625fc14e6246bd99623f718661d20c1a618af171618213e061509063613af937610f551561095a6860e99f8b60debdc660a11cb9607096bd602c150f6028332c5ffcdb395fdc1cd55fae663c5f9cd52d5f84236f5f80e6155f76c1a55f7194da5f5f5b205f5a4d3f5f4048c95f10ac455f03e11d5efaaf825e6032495e5954e55e56e42f5e4d11c55d4762405d3594fb5cf9c60a5cf3a9fc5cc5cf9c5c81c60a5c3d6f005c276b495c14dca15c13d1d35be8f3495bcabeb55b23a9a95b135c045b05fe125ae4cd075a2d398e5a2baddc5a11ad4059ebe1ec59dd4154599be9b259800cab592a8fc258f4c9ea58d4943458c4329b58bc41e15862cde0
  | 5, 9 => 0x70f715c170f615ff70e1439270dde7eb70b45fb4705f695e70424a5f6fb6077e6f4268d16ed6f7e36e636d966e20a2916e17f2426e13755c6e106d0b6dfaa6776de109246ce4722a6c9479f06c1540406b3f6c566b3eb0c96b34fb566b1a90126aa9f4eb6a85b2dd6a59fcb169c6f67769ba783769850b78697896576844976f6827ab436825bf6067fd530567fa33cc67f49f3567e22dbf670857c666e6195066dd1aa566c466de66703e476659e99765f8391265ba88e3659d12d86544cc6564d0ec7664c97bd264b113cd645efea8642eb4f4642830f26426f42e642692b463debcba63b0e8e363780e63633f94366336722763305d9a62fcc67f62afb988
  | 5, 10 => 0x7fb683687f95d5887f86bbd27f482aa17edd36927ebe0ce57e4bdc877dd06f277da0876f7d76798d7d0bd08f7ccd69db7cc64f177c84e7937c7656dd7c57e9fb7c2ab3557c203eb97c07f1c17b6c24957b2acea17b1aab7d7b0261427a27fef07a21ed617a2195c679f8716d79dfaac779606a5478c91c8278b4195678971324787b6d6777cf173477a2ca0377865dd1777f1efa7753361976f70c6476e5054276b58dd776b4822a76819889767a5f40763c43c875bd123f75a8745a75a14b4e7581cac67565cb2275627a32748954437483961c745f33c1745d9bbe74395c097436374e73fb6a6e7332371a7313142072cb48ca72acd7d571ca557071b7c0e9
  | 5, 11 => 0x928c7cbe923d57c89228d66a91e56a9e91ccc7dd9088b35a906efd64906d0375903236958fe9ca6d8f836d7b8f7cb67a8f424e9d8f237c108eff15438ee5c27a8eaf1d098e7037308e37eec18c4ddff88c415e028bf165c88b9b82f08b6e980e8b5d8be48b4cecc78b27804a8afb7aab8ae6f9b48adbb4e1898b3a8d896b0f5989505bb6893b425388ee5b7888c0f0ca88af757f889e633e884c0c67883259ee882aa5d187d5401187d1c8058722697786b9a03586b34edd84fbcec784c7e0ed84b39409848551cc842d2a0f836ead2983135c768312518682c2594c82b3c91482b2051981f02b7e81bc74f0819b5f23809ce9ae808ccbea7ffc9fb27fbdf71d
  | 5, 12 => 0xa72ee281a70c652da70be84ba706ec54a6ba2748a6b864b5a6ab4810a6870c11a6287445a60e3d69a606a709a4fe68e6a4902216a48506e9a44e4036a3fa14c2a2b4cda4a2ab1635a2a6acaca2967726a28554c6a273b418a24f5adfa2347cc0a1b2c484a162cc4aa09b4a5ba09032c2a0707b39a0403a889fdbc5ae9fd755c99ef4cfa09eb35c629e38da9f9de5f06f9d58068a9cc398119bb02acd9b6406069b2a7f4e9af648629acea3769a767ce799c771d699b3e285995e4c3a98eb6e34989ce8d79838f87b98384ce2978b998496cc25ab96be9d2896763c9f966ea4ee95e905e394ae3d479485ab3e943582c7942d46d9941a855793ef5d24930daa78
  | 5, 13 => 0xc139e1adc0faa813c09c03e0c0776ca2bfa0ce6fbf55ea1abe339271be2b1ae5bdeafa5cbcd21682bc8d2974bba87392bb9c716fbb4cfc9ebad2b946ba6b7f67ba5467d1ba2abc27ba1b872db88c54d1b82e20cbb7f3b464b77a681cb7285fd4b7143864b682615ab65aebf7b60fe01ab5bfe7e0b45e1e9cb41bdfa3b3bb7744b3b6375eb35c119bb33998dfb225e4d7b221e15cb20bf833b20006a1b0e057bab0d0df91b068492caff22eb0af462f20ae642c30ae1ef69dae07e0f9adc733b4adb7e8bfad1e3760ad05ae7fac715b10abea8af4abb6ed71ab66f537ab438f3baa4125c6aa2a967ca941d0dfa934dc85a8e616eaa8961eb0a7e77b76a7c1efdc
  | 5, 14 => 0xdff191c7de961201de832d66dde7286edd8a7783dd3a7f49dd1c28cbdca01a60db47ca26db403163d9e0d7fcd9652b0ad946331cd94629ced5dd4917d5a44d55d5803a65d554551bd54c26c6d5274031d4fc2e8cd47347b4d43112fbd2628606d25b8ceed20b94b4d149a22cd079797ecfd5caaace52c4face365d65cdf71ee9cd93602ecd411603cccfb8d9cc75cdf5cc4ae8cdcbfe343dcbeb4a79c9b38948c9a66b17c9395c04c6f83debc67c6622c6664525c6526190c6396890c5bd1ecbc579c596c4b840b0c45eb278c4493e14c3ddfc76c3969aa9c3851f5ec360868dc346a26fc3352724c3133818c2c0fac7c26a5805c23c1153c1ca6709c1aa80ad
  | 5, 15 => 0xff2d688cff07b99cfe7c0588fdbc3779fd88be30fca969f5fb0519b7fae79f2df94c1570f7d6472cf7aa584cf763577ef6f65b19f695db5af5d60d4bf4f78271f2b9715cf2a54108f2765820f273cdc0f20848c4f1d1cca8f11d13c6f113338ff0d7db08f0c9fc47f085f5ebf0078aa0eef18982eea19148ee28a100eabb74a7ea902df2ea1bd8ffea132764ea000b4fe9eb6b63e9cbe0c5e886b76fe7db585ee78b6024e74704efe73f9b31e55797bee3ea6e9fe26eaa93e1b8a1ade18fd127e13fd8ede0f7652be0f54555e0c27477e0b80132dff9ac67
  | 6, 0 => 0x64c099b06289bd10618b573060fdb4905d9187d05c0402305bfe30f05920706058920430578eca7057047e9056c82cf053c1c9e0510ad9e04f932e604ef4e1e04cdd6f904c01d7304a452060461dffc04519789043b779204362bd2043105e1042c0eb203e93b6503df100c03daa0a303d8ea0703d1223d039f004e037f41a603732ac50364a72a03600225035f4dfa0356207d0304abf702eb058102e87a6c02e3b84b02be43e202b3f8ad029a8661026b40010262e60101eff17a01e0cc6401df929b01c0ae8f01bf928a0199e39a0167b45b0132efe50123977a0104dc1700e9e49100b2feab008e6f8b005483210046f4b60046efd5002ae3a6001d64ce
  | 6, 1 => 0xdb4f8f60d7a72cd0d5e3aea0d40b0f40ce989c30cc8b49f0c7e7de50c7ccec40c5ebf740c21a1c00c159a030bd650430b8db5f00b768e190b726d460b710c2d0b5954f30b5655ca0b1920030b065d900aedc22d0ae321810ade87150ac433dc0a9fb4670a859b9c0a7364c80a03e2b509c78f6009c00d9a09b3068009b26f1e09aa0cfb097ba03d097b66250965b43d095bfb5109286ed90915bc03090f6918090d6eb408dbb60f08d8769f08cff5af08a23f14088bbdd50871e9ba0871cb1f086a275f080ea58f07c8b25707909dff0781fd82073b2f43072cd9110728aace072833b50708096906eb4e7b06dfcdc706ca58fd0696a89d0678940b0663b024
  | 6, 2 => 0x14731b461444e9a213fd647413f6e81613db48e613c68b0813a05051137692ce135bcc22133c9b8713195c251309f58712f83b3112b9fd4d12b3d67912b1852b12a8ee77129dfe451288ee2a123fed9d121ad4c912185c6a11f9edd011f92a8611f3001b11a013d9117fcf9b116b7904116aaa53115a5cd5111ab21910f5934610f398e210e9d43d10e90eda10e5309510c5698410ad4cad107d38d0107734ac1070a54c105d5473105287fc104bb8b9102cef5f10273c72101c0cac1008f6b6100729700fe781f90fe281f20fd51e2b0fcdd4410fb9fe590f9e18eb0f690af50f666dd70f528fb00f0bfb1b0ef61f850ef0e9720ee251b70eb7d8420df915d7
  | 6, 3 => 0x1c05fef21be9f5f71be11d8c1bcd0f0a1ba036781b80a4821b7b099e1b716d8c1b4ac88a1b4229b81b3ab03e1b2ce8521b22c5b51ae49aed1ad256f21ac9b8d61aa6397b1a9cf7a01a6f18581a6733301a048a0619dfac4e19cd888319cce36a19825a79197de8f81965f9c91951ac101949af15194359121936555e192ad827192a94fe191b5bbf18ce8c0b18afffba18907b54188a5eb8183acace17f3b30d17eab66f1794e3431773a9691743637d17353eb417338c1616f91c2e16dbe4e816458e30163424e8162a946a15fb06b415e7d96d15c7221e15b85b3815b1772f15982d7915446518151f252714e32b0914d7b51a14c7fc0e14c72b991495c976
  | 6, 4 => 0x22f10c1322e05a1222a99ccf22888f8c2243e2692238abbd2216817522104ba5220d77ad21fd217121c99be521c6893b21c0536b21b3f64d21a8620b219adcd9214bc1e121275ba6210185ed20e57bd420d64b1e206e5087205f4d0c20422148203756df202fbf562020313a1fbc84251f8726571f59d3971f55dfec1f4029661f3073e81f16380d1eae7a981e939a471e754a051e60d15c1e59afd71e50a10f1e2ba0b81e29e5df1e2551cb1e10be981d8a038e1d86f4c21d84fa5e1d2aadd81d291ce61d054f551cec3c2a1cebad9e1ce461a31cddd1841cd6d2541cc7e2d71c9469691c7bf3a41c7212831c6200b61c47feca1c2455471c204c9e1c0c14c4
  | 6, 5 => 0x29bbdef929acb3692996b0d1298e8c39295db26d290d552028f8a49628a8ac5c2845773a27f801cf27e2294927d0de0527bebc3027a80995279c250d2793b1cc278e59b42780e5cb270079d426fc623b26ec8dc026cf288c26a62d4e269c958626792b22265b743326550540260b7bf925f75b4525d2f9d425bdec5625b95ee125aee3fa25a6262e25940863258fc2bd2588c260256f68e025500662250ab53b24ece7ba24d52ca6249eea0a249be686249b183d248bac87247985a32467f9322463b4342460e84124298d69241b821624133d5a240d8b8823a5dceb2386ad3b237438ec236494d6235ed6af2355e4b12347737d2346e147231312802311a020
  | 6, 6 => 0x315e8b563152f94b313b98a83128334931255c9e311f3b2e30e9a17930df1069308f182f307b4ac5306b02302ff293032fa473fc2f8b23d22f1339232efbc28d2eb518e42e71161b2e3e75972e307bf72e0794482ddf99ad2dbe63ba2da416842d994d782d9128fc2d86cedf2d5907342d56fdb32d36d6a52d2a35522d20a0642c8a19b62c56ab272c50a23e2c4f21532c4520992c3f959d2c3561912c0c064a2beb35132be711222be4164f2bce8e692b7aa8ca2b7976c32b5c14482b4500dd2b3724822b25634e2af7ca4e2aeb8bb02ae745dd2ac7ba1e2aa220142a999b632a7f2c422a4be9df2a3778832a1576ce2a01ccb429fcaba329e7804929d1b7db
  | 6, 7 => 0x363e14e5363254cb361fedb53618cef13610233435f5a7f435edbe7635e7b92135dae29e35d93f8535cc1c4e35c5a12f35a0f1f1357f77a6357c24143574b175353dd47c353a101d351585553515593b3505583234d6d8b634be89c434b5192234b0cb8f34a462df34a0f2493498462a3497bce4348c46db34868e87346e918a3466de1434637c9f3457340c343cd5553436cc6c341b8bbf34073bd233d80d6533c18f8433be143a339fd5cb338dc3b7338a00fd337939623333773133318efb32f3a6de32e6858a32b833233287c029326fe653325ff70832559be532519b9532472503321d4dd03216e1eb320ec84b31f5e56f31eeb1e131a20927316f3368
  | 6, 8 => 0x3e4f75373e49a4933e48d4a43e336aa33df8dc6a3de06abd3d5665d53d4075763cb1320b3caa4d563c6cb8b53c0214b73bf165523bda85f63bcfed0a3b894bae3b64196a3b2e37d43b1e5a1b3b1421303b1392d43af30ead3ad62e4b3acca65b3aa316733a606af23a4a857e3a3a53b33a35d0303a3578003a266fa43a0d0ac83a0754533a03e4923a01d00539fd0c1939ebd0ee39ab209239589ce03944b584390cb8c038e7d91338d53c2738ce1df338b3dff538732e393835eb8e3830ff1d382535aa381cfe8038030bdb37f79a3137a3a632379c315d378ab61237400bb036920d293691b31d368e0d1f366d54c23666f398365740493646b8aa3645a02e
  | 6, 9 => 0x46995043468e6d95468606aa467a8d04466123a246261df445d6170045d2b7cb45ccacdf456bffb44535ec6645269fa444f637be44e0d98944c2cfb64476e3aa445b2846444aea3943e8630643e318934393205943734e37432f64904324b8bf431deb01431901b142f73de342e8a1c542acb9b7428d989c427f1ff24244a0e24210d92241fe54ad41e8eb0b41cb2f7d41c0e0e841ae5c73419101fb4182a5484182401c41736cc14172ab26416bbb054169a65940ce36d140c82de840aced3b4053bdbd4052a0b53fff87e43fd8b2773fd137863f99b62f3f95ae2f3f5d635b3f4a3df73f3e42403f2df1cf3f1826db3f0f42f83ee601e03eb6e9ca3eaa3021
  | 6, 10 => 0x4d6ab2ad4d5e98094d0e9fcf4d067d404d032f8a4d0299cc4cf43a724cf280764cedcc664c8880ec4c7936224c67d2ee4c5fb0ae4c52d1e34c4e72ea4c25c57e4c17dab44bc942c14bc6e8d04bb75dea4b9420f54b794a874b36cd4d4b04152f4aeff2e24abd2bd84aa524cd4a9023c44a891a5f4a76bbca4a6d339e4a4e74df4a3e3c624a2cfb0e4a29a3a049fea11049c04ff549a52f42498f23904975830c4951bd7a4951490648fe1a3148fce79948a877ca489b10c648876e6548848bcc4847ad404818da8f47e1d63d47ab30fb479e5e7e4792dcc5476189df473cff1747393f5c47306825472e25f74710e0c447043b7046fe510946e8ac6e46a7f74a
  | 6, 11 => 0x56b4c51e56b2bca7569c8b90564c93565606e4885602923155b299f7559567db557356a0554f6a7b551f1e90549851575487e91c544dfd1c541ed8c053fe04e253fd9cbd53db2bbb53d382ad53c34f7153c1c9a153bd633d53b5cdea539d8818538fb285538c6ae1534617a1533565ff53322eb452e9ba7052b9fb64529f97b5524953485210b719520444a35200147151f95b0e51d7be1851be297251900e37518b59705181ed3f512422d951078c8a50a60a2b50401c3850321f9250143d2f4ff4cf064fe384424fe20fa54fd7d7484fa4d6cc4f6b73554f6aa5084f5584a44f1b7b1b4f1921214ea169a04e94281c4e7a4c874e4baecb4d89c0dc4d86df32
  | 6, 12 => 0x5e1cbaec5df775df5ded0eb65d6fa9385d59940d5d0363f15cf6ce0f5ce091215cc09c6d5c9c331a5c6e134a5c66f95a5c48d24e5c34cd135bfbd4905be0ef125bbb25b35ba44ac45b4f406c5b3607505b34f6eb5ae4feb15ae4cd075adf94395abd08845aa3dacd5aa025925a87ab0d5a52c6e95a4a0be55a2e418e5a1cc70359f6b9fb59ef448359ebe1ec59ba754d599be9b2595f3bfc58ff8fbe58fa5a8e58f770b158f75aed58e6f25c58c2679458af9784587b6859585aa43d584d6a3b580fb533580aac0357f58c9057b46a9a579576ab57889aaf577b86cb57715f4357647bd95761180d575cb51c5750cf36574a5efb57052446570257cd56f7c428
  | 6, 13 => 0x65e9436365e0e92a65da05cf656c93bf656abff2653a509165035ffb64ecbd9864cff18e64ce36b564bfffb664a9ab3c64a6390c6464de7f645d1c326432baff641af74163fc720b63facccd63ee169863ea51d463e230b2639e7b376395b1f4633f9436633877d863356a9a62f7203662eb0b5a628a04fb627bb88f62446dd5623763e4620fc4fb61e6a37e61e0379961d20c1a618213e0613c88c560f0c1cc60df5e9860a891c2609a907560939635608f665e60439dfb603fd900602ee9946029e0ea5ff5b7315ff03dda5fdbb6be5fcc59ea5f9423af5f84236f5f7530385f4013645ef01b2a5ee7f2835ed4ebd65e97d1415e82b5be5e32bd845e216fb3
  | 6, 14 => 0x6d5a53076d3f55556d39f33e6d207abf6d0da1316ce4722a6ca34cf36c9479f06c6d183a6c4f30ed6c3435356c18e52d6c12b7dc6be43cfb6b1cb35a6b17bd386b14173a6ac41f006a68187f6a60cdb16a2a98036a10d57769c608fb69951bce69762fd46946bffa6945239469399656693899bf6937535968f6c7c068dd3e2768d180ae68cb0d7368c5e9e468b5438c68b235196894eaeb688d45ed686f6762686a785568100b18680ad10c67f64a4367dcaf58677a4ddd676a4d9d6731870e672c55066724cb326718c22367117755670b0b706709615e66f1ab6c66dd1aa566dc5ccc66d7558c66d4d2f866c17f1b66bb13366695dfaa666183d7662bd7b8
  | 6, 15 => 0x767716f7767260c57605c2c975ff193a75efb07474f479e974e1753d74ccd0bd74a16c947483961c7480d3d07477aaea745cfc96743e165d740baf5973fbaf1973e4d01373ca672973a7b60873938143736c0bfb735aedcc7332371a731dd7b37308fdf972f94ceb72d8b5ba72795011723bc333722957d7721ebf4d71908855713d99cb7139fde77128548e70e7f93270e1439270cae7ca70ac58bd701bd66e7017e5a06fec7b066fe9a6886fc6cc166f5c38666f29f9b56f20099f6f1b66776f0c402c6ef73f396ef1359e6eec6cd76eda017b6eadb7446ea13d646e9452ad6e636d966e5dbf0a6e58e9d56e47ae056e3b71716e13755c6da3b4166d9bf62f
  | 6, 16 => 0x7f5dffb97f30d2257f1640d77ee0d9eb7ed7b74a7ed5a1507ecb07137ebe0ce57eab3e337ea9835a7e6e14ab7e667ce37e5bd8737e006d167df394e07da39ca67d47ab107d2e058d7d1dd1ee7c6ca7c67c374c6c7bac93ce7b82971a7b6eb6897b3a363b7b329ee07b29f5077b1ebe4f7aef28277ad90f817ac68b0c7abf87967aa6e1657a9827537a776b9d7a6c2fa37a66340b7a56e92b7a1fe7d679f82a8c79edd0ba79cfef9c79a6d61d799dd88079772173796a729a792fe1c6792c581c78d3a66878aa46a9788ec9db78147fc57805deee77c3088977b5d47477947144776744b07742629476fde26376f70c6476d8e6f276bbf97f76b4822a76a7fdce
  | 6, 17 => 0x8afd054c8adcf7268ad300188a9281028a1b71f68a0bf74c89a0e2df8969d1fb895e119b89360db78924a1b68919d9c188c1c1b288af757f883f882087d829ee87d5401187cc21bc87bee915878089a386be98d286b9a03586b73c63868d07c98671f899863d0f8f863bde83863508a885e1683685b1064885a091e5859e37c8857aceac84fcb60b84fb576184c7e0ed849201248485e9b5847ad92184564e68842d2a0f842ae0e783da8bdb83d3c410839f2b3c8328a24d8320c26b82cf751382ccbb3b8270e16c826787e2821381d98209a74381d3fae881c2b0bc818402ae811c8b778070fc6a805bc8a5804e0db77fbf81fe7fb829597fb683687f5f3d37
  | 6, 18 => 0x969ae38d95d9715195c75f98957984ac9578d28c956fa9a6956a02a79546424995442dcb95298c7294e2be2394cc472194b988849487764e94580ad794487f0b942e635f9422df489389dcf293800c3393653755930355a692d1c91592cb366f92c354b992afb8fa92967d77929678d7928f8dbe927b3e359220534a918cb8dd90b3b74b90b151ce906efd6490412fce902dcbfa902695cb900a95118fbe541c8f84adbf8f5b40ab8ef61bbf8ed4ecfa8ea91e798ea71b518e91f7428e8731c38e1b32d68df0f1508db9aa488da3f5398d8a6fa98d86bc138d2f93368d296d798ce78f538cae0b1b8c8dadcd8c5695ee8c4107938bf7695e8bdd36698b703d3f
  | 6, 19 => 0xa2e5b4f7a2a6acaca2967726a29644aaa295bcbda27e1e97a254e4faa252f922a2003086a1a71ee0a1a684daa18c6593a18718c8a15198b3a1454acba0e38957a0e1d551a0d53b08a09b4a5ba08e387ca07c35afa06ef5089fb817149f61367e9f5dd5099f0864de9eb86ca49e13164a9dccca159da0aded9d7cd1db9d7a49429d5faeda9d502cd59d4bf3ff9d40dc669d2c6c779cf0e42c9ce1902a9c6c55239bd58d479bb4ab1b9b503fd59b11c62f9aff8ac99aaf928f9aac94529a7ca7a59a767ce79a69cd8e9a19d5549a181d8f99b67020999fe7bc997cc6bd9911a10698deee869899e1799878d25b97a16e9c9745414397416ad99716b1ad96ec568f
  | 6, 20 => 0xb1e784d1b1c37fa9b1bc0e0eb157e592b129d22db0d6726db066581eb0541282b002d1d9ae77d74fade2fa2faddea7d8ad8eaf9ead18f2d0ad07b5c5ad05ae7fac7950ffac63fec3ac55ac28ac27736fabe9507eab66b8e1ab397349ab00695baae33dc0aacdc4c5aacb8ff0aabbcf99aa24ccbda9f11056a9e39ea7a9e05a4aa9bdcdf3a99b710ca9995441a9728fc1a8f7262ea8bb6536a8817489a7e34b10a7d49e50a78f0814a78e95c0a77f607fa742fea4a70e0921a6f4b12fa6c94d29a6c1d13ba63e9811a5d19baca5c0d258a59faa39a57d1fdca546c854a5321e2da5300429a52b42f5a50043dba4c7ba58a470ea72a3f289aba389454ea3650b98
  | 6, 21 => 0xc0baba4dc0763bc4c026438abfd25feabf8267b0bf6167a7bf431b9abe79597ebe7247febe3ff3b8be3d997ebdc4202ebd983225bd53c836bd444366bd26b1b9bcd21682bbd353bebba87392bb407bb5bb3170febadd0adebac393ecba13798bb9c3fe32b9b0afa0b98e8086b988b9aeb982c026b84c824cb849fba1b8312347b80bfaa4b803af6cb7b3b732b7994444b73a8d19b71c290bb6cc70a4b6cc30d1b6221986b60a4000b603f13db6037448b5d38b86b5c9245db564f4a2b545393bb53bddeab51dd8f8b512d605b4ebe5b0b4b10ff1b4a4d0b7b44a28f1b41bdfa3b3b209c1b331484eb32bfcc7b31a485ab2bb820eb2b1ba1eb28b7e53b1f8dcaa
  | 6, 22 => 0xd204febfd149a22cd0dce8c6d068bba2d05e7cabd01bec28cfcbf3eecfb08969cf9dbae9cf549688cf1a69cbce52c4face060c30cdf71ee9cdca5e3dcd8f3d05cd8d926acd38c51ecc8710c4cb975ab3cb89612acb63b748cb44a743cb3968f0cb370373cb025c17caf4af09caa7c88dca210bcaca036c4bc9f1bfa7c9cbc59ec8fb9271c8bcfecec8a8c916c8155ba2c7f550e7c7bc2b52c7a558adc71c8981c7135f72c6706854c66432ecc623c3acc5fd9e63c5e586b0c5820377c4dde3c8c4b840b0c459b9f3c451e493c3cea4e9c3976b91c36bcc95c358fe15c30d3bdec2ff3e7cc26a5805c21ad213c1a8b600c174aab4c15649d4c10f0d39c10ab287
  | 6, 23 => 0xeba23326eb6f4c73eb523aeceb3c01fdeb397b52eaec09c3eabb74a7ea5995a1e9a5969de8d0330ce8b8a40ee868abd4e6f83f13e5c4aceee5a139cfe5514195e47c3284e4711aebe45b433ee42122b1e269044ae1a4417be1190fefe0f7652be0ea08dee0bd0580dff9ac67dfdb42f2dfbd70d1deaf8b9fdeaad6d8de95aa1ade0676fcdda8a1eedd6c2105dd1c28cbdcaa560bdc9d28d6dc274292dbdc797cdbd74a58db830b27db403163db13ea21dacf058edab4c1b2da3dc8b9da1ccaa9d9ccd26fd9a3e87fd9652b0ad8e8c029d898c7efd8239297d8219dded7fe89ead71220f7d6f0983dd671629bd5d7a2ced4fa7943d2b52528d254f6f9d21beeab
  | 6, 24 => 0xffbd0d8efeb317dbfe2c7532fde15abffc7b09e3fc3e9433fbe1bdd3fb94bedefaf6726ffaa9cdc7fa4328e6fa18c579f9f0ab88f9c8cd3ff9818a2df913435df800adeff763577ef74a156bf6f3d28af6bfd034f695db5af60924e5f489cb05f4586a05f42d53bff40871cbf3fd0e0ff3bc1a1cf3a77cebf357fb53f34684fef338b215f286b6eff20848c4f13a74a9f113338ff10dbaf2f0fb9201f0e5a9dff085f5ebefdce5f3ef7a7a96ef647c14ef6314f9eef18982eea19148ee3358eaee259996ee22fab7ee06f22dedb6f9f3ed8763fded376bc3ec992988ec16e3e1ebd4ade8ebc152bd
  | 7, 0 => 0x327a6bcf2fe39c9c2ec78b8f2e0794482d994d782c56ab272b5c14482a4d93002a49f71c29bbdef9298e8c392941749e292bcfa329014be228220329280cbdec27bebc302780884f266c889d2649ec732610100d24daf21d2429127222c1e95422474c8e21a8620b20bc0fdd205f4d0c1fc249c41f436d281e561c021e2ba0b81e29e5df1d3eae291ceeb5ef1c27b8bd1b8aa26a1b25f3a91ad5fb6f19ef57cd19b88af7199f5f9318808a7e184e1a8e16eb4bab119c9bfc10ad4cad105d54730fdbc44b0debe53a0d5df6510d0dfe170b9f98b20aa4161f090f691808211c8608088c3707c232ef078efde6073b2f430728aace045f366803558ff1001d64ce
  | 7, 1 => 0x62f7203662446dd5620c88e1620ace0861b03f6d618cfab16029e0ea5ef517795e82b5be5e59933f5e5072d55e32bd845c7e0bea5c34cd135c2e13b05b18a81b5a9c45fa592eb58e5915558a58ff8fbe58e6f25c58debd5458af97845876b19f57aad714569c8b9056832b8c564c935655b03962556b85ef55604128545eb2a0532816c45171b7b950ce08e55081c56d4f96a2a94f6aa5084e0ae47e4cee56dd4cd0e5334c5a1acd4bb75dea4acb0bbc49a52f4247e1d63d4696b54846261df4445b2846431deb0143111aac4207508d4093c2374043c9fd3f4a3df73c94afaa38df28253742f58d361fedb535ca52d8357eca0434868e8733445ff732a17189
  | 7, 2 => 0xa78f0814a1a684daa18c6593a0d53b089eb2691b9dccca159d7cd1db9d4bf3ff9ce146989bd674b99bbcfe5f9b6916489a7d73b99a2d7b7f99dba3bb99c05aac992a6f0b97ab739f965d278f92677485922a2e5091cd3e9491863ebb91223d3590b3b74b90412fce8ee8f8598dd2e6d98cf1d9728bf7695e88a81302886ab2df87cc21bc87341703839f2b3c81788a91807787027f5bec7e7eee0bb17d2e058d7ce14cc37b6eb6897aa2b587799176c1776eabe0736c0bfb704feb47701649ba6f5c38666e312aad6e1e5c2d6c44dd8a6c0ce20a6b17bd386b14173a6ae1d4516add4a646ac41f006894e69f68100b18655ea32164ecb13863bbb514636bbcda
  | 7, 3 => 0xffbd0d8efc6db732faf6726ffaa9cdc7f4586a05f2c3a399f10913a9eeac7819ee9983a6ee22fab7eba23326eb6ff03deb523aecea5995a1ea4f2e78ea290f74e8d0330ce67ee6c5e269044ae264b1f3e251e373e214b9b9e201eb39e0ea08dedf155b97dec5635dde666465d9ccd26fd946d8ecd5d7a2ceccfd8431cc603af1c67374c4c573413cc5375be9bfced975bc0693beb982c026b64ae254b6166fd6b331484eaf753242af69b01eaef8a561aec567e3ae36bc5dad551b1cabd556e2a9d1b302a9850e5a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc81030a1030000248100021030e103801000610384102081000a10084100061000000384101000010210000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x38d2019c2741c6738ca33004418c652946418820
  | 4, 1 => 0x1ce3394e3308e619ce3
  | 5, 0 => 0x22da421942380c62b0063016662ce019ce6510e5
  | 5, 1 => 0x398ac02d6b3a040510ca5980229805100c0014a7
  | 5, 2 => 0x984321cc0680ee32cca3bc87118467000602481
  | 5, 3 => 0x38a07810810988680a003c05580ab2196c01800
  | 5, 4 => 0x498a121c203bd4c68c47598833994012ce001526
  | 5, 5 => 0x186603d6c0180300006110076800159ce030983
  | 5, 6 => 0x380e1200ec000645118f009c4034a2208cb000c9
  | 5, 7 => 0x6900102c0f1bd81289ae0144131960590cd30080
  | 5, 8 => 0x380607940620ccb2ad462b420334e011c05000e2
  | 5, 9 => 0xe02004001c002906403ce702c0b200e002ca4
  | 5, 10 => 0x311ed1bcc1384a43900921823139435088539c07
  | 5, 11 => 0x394e060180514a739c685b403188621840728da7
  | 5, 12 => 0x680e50148b2000a219a9318c1081c53194b21c60
  | 5, 13 => 0xceb2282c11cc601cc770dc0108ca0002409820
  | 5, 14 => 0x798e548004010e51156701c2139c200240100da7
  | 5, 15 => 0x20585018213044410841014e0018af480e433c00
  | 5, 16 => 0x290ec088e0008065b160038005900000085314e4
  | 5, 17 => 0x284e50040b09967314013882538080788a030401
  | 5, 18 => 0x2ac060a484200ec110c3004a4088e10acc000001
  | 5, 19 => 0x388896150b0bc0c100e05000700c84300c139c21
  | 5, 20 => 0x3844008803090a769966098e12086101c8f784ad
  | 5, 21 => 0x1c420008008160284a06180711863004276b445
  | 5, 22 => 0x2c004e600007000040000b580043802441ca7
  | 5, 23 => 0x2bd623188039c60080ec3a885000001016c11c07
  | 5, 24 => 0x6800331cc0600c411c091140201c67001e7019eb
  | 5, 25 => 0x60040018073802e33480114470000020000
  | 5, 26 => 0x218eb608e2388060180601c8c200061808239d80
  | 5, 27 => 0x3580311ac380e433127300e001c6f32c4000c86
  | 5, 28 => 0x39c0359140380eb3900c0016329c0c3804103400
  | 5, 29 => 0x390e3318003902438c0639807019670840631080
  | 5, 30 => 0x5800c21c00001863ac46380070040039ce402cc0
  | 5, 31 => 0x4701d8438c84211803900461804
  | 6, 0 => 0x53de521c04000840000221c47388000008200844
  | 6, 1 => 0x485000a4000061bc8a014807908003ca40108f
  | 6, 2 => 0x1000010000000000008479c04010840000200020
  | 6, 3 => 0xa40140f01000328005008013c870000200000
  | 6, 4 => 0x148f244807c1ef781ea7900c0188b211e200007
  | 6, 5 => 0x2808d001603bde15840203c840008009c0f2c4a0
  | 6, 6 => 0x78844508400008101422018807958f788e4
  | 6, 7 => 0xc0021082009a551c806888f210870000478002
  | 6, 8 => 0x1042015e421001080000300702c8f0100539042
  | 6, 9 => 0x79da4200e021c470004003607008040088408404
  | 6, 10 => 0x6896479080111e4008e421ce47822018490300a0
  | 6, 11 => 0x1d802100001c4001c8f20084028801004001000
  | 6, 12 => 0x210001100f0ac423008478005210260140401c00
  | 6, 13 => 0x3000000518086b280447b040000e08800f000e5
  | 6, 14 => 0x210e4000e400004600807904f005e02004402400
  | 6, 15 => 0x38002200000022004600200220000f11002211e0
  | 6, 16 => 0x101e01300012ca57880f3108f23000230ef23000
  | 6, 17 => 0x7bca028804000020808401040044e08008f001a2
  | 6, 18 => 0x8816080042200006100020046218802000401de0
  | 6, 19 => 0x80006800f6802478000210800108f0108c00000
  | 6, 20 => 0x11ea21004000027b5ec2880111084590ef
  | 6, 21 => 0x2800400447100010902708084100201008720004
  | 6, 22 => 0x90a1080e6210000014f388003800c03004589e0
  | 6, 23 => 0x20000514a7001e250401799ef200042018420800
  | 6, 24 => 0x200a2b0080d82004080820102779220000a0
  | 6, 25 => 0x2294403d4079d4000084385820000000004111ea
  | 6, 26 => 0x51000000000b440080a4210041000f2948b00006
  | 6, 27 => 0x3c0011cc22108a2080203451201e00018420000
  | 6, 28 => 0x10e000000010050000000000000040080001140
  | 6, 29 => 0x109a70000021c000008400000000a009c04004e0
  | 6, 30 => 0x1048f2080d7894c001e000c000000a000ca781e0
  | 6, 31 => 0x8002200492100401c0078000214803b40000000
  | 6, 32 => 0x1e400004001a0034007800079000201e078082
  | 6, 33 => 0x7c4507804063004780002100220800200803a8a0
  | 6, 34 => 0x89c0400000000002100268800580202100250004
  | 6, 35 => 0x4023c4003c800004b01047201e0001ed791a4
  | 6, 36 => 0x11c800102b11c40010076906d034847900418002
  | 6, 37 => 0x40011a57804f788800000b210a003c8010080
  | 6, 38 => 0x340028000101e0001a42000d101e27814f79c04
  | 6, 39 => 0x8900083c8f21084131e010002500042000089204
  | 6, 40 => 0x2904410000010820108021180000e01008011080
  | 6, 41 => 0x780800100200187384040b040100408888260007
  | 6, 42 => 0x460f21c8714080630000000039184010800100c
  | 6, 43 => 0x842738084200e4790400008011c0c2908f00000
  | 6, 44 => 0x5bc82000000300c03c800088c010801008020001
  | 6, 45 => 0x30004794a423004200440108c010003bc00280e1
  | 6, 46 => 0x10800008e43888103c0003c800000000004030c4
  | 6, 47 => 0x4610e720000880a0200442100401884
  | 6, 48 => 0x1004480e7000002088488080001848c000011a4
  | 6, 49 => 0x21100800200842000039c040104020000
  | 7, 0 => 0x200002000020044210001080003c000000420084
  | 7, 1 => 0x2100001084000002004401004211e22000003de4
  | 7, 2 => 0x20004000001008420080201e0000800080278004
  | 7, 3 => 0x2008401080000800000400000000042000000004
  | 7, 4 => 0x20080780442000f2008001084010042000401000
  | 7, 5 => 0x8020000790400000021002008000008000000
  | 7, 6 => 0x2000001000000041000220000010802104010884
  | 7, 7 => 0x21004010840100420084
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 186 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 176 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 186 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split z4_144 (range_split z4_160 z4_176))))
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
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1469 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 1456 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1469 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160)))) (range_split (range_split (range_split z5_176 (range_split z5_192 z5_208)) (range_split z5_224 (range_split z5_240 z5_256))) (range_split (range_split z5_272 (range_split z5_288 z5_304)) (range_split z5_320 (range_split z5_336 z5_352))))) (range_split (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 (range_split z5_416 z5_432))) (range_split (range_split z5_448 (range_split z5_464 z5_480)) (range_split z5_496 (range_split z5_512 z5_528)))) (range_split (range_split (range_split z5_544 (range_split z5_560 z5_576)) (range_split z5_592 (range_split z5_608 z5_624))) (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split z5_688 (range_split z5_704 z5_720)))))) (range_split (range_split (range_split (range_split (range_split z5_736 z5_752) (range_split z5_768 (range_split z5_784 z5_800))) (range_split (range_split z5_816 (range_split z5_832 z5_848)) (range_split z5_864 (range_split z5_880 z5_896)))) (range_split (range_split (range_split z5_912 (range_split z5_928 z5_944)) (range_split z5_960 (range_split z5_976 z5_992))) (range_split (range_split z5_1008 (range_split z5_1024 z5_1040)) (range_split z5_1056 (range_split z5_1072 z5_1088))))) (range_split (range_split (range_split (range_split z5_1104 z5_1120) (range_split z5_1136 (range_split z5_1152 z5_1168))) (range_split (range_split z5_1184 (range_split z5_1200 z5_1216)) (range_split z5_1232 (range_split z5_1248 z5_1264)))) (range_split (range_split (range_split z5_1280 (range_split z5_1296 z5_1312)) (range_split z5_1328 (range_split z5_1344 z5_1360))) (range_split (range_split z5_1376 (range_split z5_1392 z5_1408)) (range_split z5_1424 (range_split z5_1440 z5_1456)))))))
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
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1895 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 1888 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1895 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 z6_688)))) (range_split (range_split (range_split z6_704 (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800))) (range_split (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864)) (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)))))) (range_split (range_split (range_split (range_split (range_split z6_944 (range_split z6_960 z6_976)) (range_split (range_split z6_992 z6_1008) (range_split z6_1024 z6_1040))) (range_split (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 z6_1104)) (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168)))) (range_split (range_split (range_split z6_1184 (range_split z6_1200 z6_1216)) (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 z6_1280))) (range_split (range_split (range_split z6_1296 z6_1312) (range_split z6_1328 z6_1344)) (range_split (range_split z6_1360 z6_1376) (range_split z6_1392 z6_1408))))) (range_split (range_split (range_split (range_split z6_1424 (range_split z6_1440 z6_1456)) (range_split (range_split z6_1472 z6_1488) (range_split z6_1504 z6_1520))) (range_split (range_split (range_split z6_1536 z6_1552) (range_split z6_1568 z6_1584)) (range_split (range_split z6_1600 z6_1616) (range_split z6_1632 z6_1648)))) (range_split (range_split (range_split z6_1664 (range_split z6_1680 z6_1696)) (range_split (range_split z6_1712 z6_1728) (range_split z6_1744 z6_1760))) (range_split (range_split (range_split z6_1776 z6_1792) (range_split z6_1808 z6_1824)) (range_split (range_split z6_1840 z6_1856) (range_split z6_1872 z6_1888)))))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 407 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 407 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 26 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 26 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff00000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_31

def target (x : Fin 6 → Bool) : Bool := (18446470220000134894 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129188__k11_aux

theorem PEqualNP.Outside.V_meta_129188__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446470220000134894 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446470220000134894 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129188__k11_aux.upper, PEqualNP.Outside.V_meta_129188__k11_aux.lower⟩
