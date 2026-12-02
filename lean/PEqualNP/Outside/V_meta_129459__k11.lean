import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129459__k11_aux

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
def goal_15 : Nat := 0x2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae2eae
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xcccccccc0f0f0c0ccccccccc0f0f0c0ccccccccc0f0f0c0ccccccccc0f0f0c0c
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0000000f0f0000ff0000000f0f0000ff0000000f0f0000ff0000000f0f0000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xfafaaaa0fafaaaa0fafaaaa0fafaaaa0fafaaaa0fafaaaa0fafaaaa0fafaaaa
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xfaf2eae0faf2eae0faf2eae0faf2eae0faf2eae0faf2eae0faf2eae0faf2eae
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeeeeeeee2eae2eaeeeeeeeee2eae2eaeeeeeeeee2eae2eaeeeeeeeee2eae2eae
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xeeeeeeeeafafaeaeeeeeeeeeafafaeaeeeeeeeeeafafaeaeeeeeeeeeafafaeae
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaaaaaa0fafaaaaffaaaaaa0fafaaaaffaaaaaa0fafaaaaffaaaaaa0fafaaaa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffcccccc0f0f0c0cffcccccc0f0f0c0cffcccccc0f0f0c0cffcccccc0f0f0c0c
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffeeeeee0faf2eaeffeeeeee0faf2eaeffeeeeee0faf2eaeffeeeeee0faf2eae
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_15
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (6, 2), (4, 5), (6, 7), (15, 7), (8, 9), (8, 10), (14, 10), (15, 11), (12, 13), (15, 13)]
def r1sG : List Nat := [0, 0, 6, 4, 6, 15, 8, 8, 14, 15, 12, 15]
def r2sG : List Nat := [1, 2, 2, 5, 7, 7, 9, 10, 10, 11, 13, 13]
def mpG : Nat := 0xfff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd8d7772f9ac9c1fdb2daeb8d5ebc126cebe4779b37f3f5057e3d3b0370a245616bd3049
  | 5, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00c0c0ff00f000f0f0ccccaaaa00ff
  | 0, 1 => 0x3333cc000f0f5555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x531b432a1452194532843217452614532143421432104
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
  | 0, 0 => 0xa20b34fe0f20f3cb34a2001f
  | 0, 1 => 0x4cbb200c35df
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe40030fc0c00c383b6e7903f
  | 0, 1 => 0xc493803c7186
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

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 2), (0, 16), (6, 2), (6, 38), (20, 16), (48, 16), (22, 18), (22, 54), (32, 34), (36, 38), (48, 50), (52, 54)]
def r1sG : List Nat := [0, 0, 6, 6, 20, 48, 22, 22, 32, 36, 48, 52]
def r2sG : List Nat := [2, 16, 2, 38, 16, 16, 18, 54, 34, 38, 50, 54]
def mpG : Nat := 0xfff
def pool6G : List Nat := [95363928066]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5222b96dc3a832fd5fb4918d19745bb86e9c2f85330ac993e52eb7d359d7af40ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00a000a154014001540142a802a8000000011001100110011aa000000aa000140014001400142200220022002200000000550055
  | 0, 1 => 0xa000a000a000b54015401540002a8022002a802200005500000055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x531b4a521459214521845321475314562145324432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffcefcf20f33cf0adc0cc0df
  | 0, 1 => 0x523ff0cfc30f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf88efaf88032cf2a88fcd077
  | 0, 1 => 0x577ffafff30d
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 16), (8, 24), (20, 16), (48, 16), (28, 24), (28, 60), (40, 56), (44, 60), (48, 56), (52, 60)]
def r1sG : List Nat := [0, 8, 20, 48, 28, 28, 40, 44, 48, 52]
def r2sG : List Nat := [16, 24, 16, 16, 24, 60, 56, 60, 56, 60]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [30907055476752]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888888800000004444000044440002200220022002201010101010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf233c3cab4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83fffcaa0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 5 := by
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

theorem low_60 : Lower dom_60 roots_60 goal_60 5 := S_60.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_29

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff00000000, 6, 38)] (by decide +kernel) (by decide +kernel) low_15

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa00aa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_54

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (4, 5), (8, 9), (8, 24), (12, 13), (29, 13), (20, 16), (48, 16), (20, 21), (29, 21), (28, 24), (29, 25), (28, 60), (29, 61), (32, 33), (36, 37), (40, 41), (40, 56), (44, 45), (44, 60), (48, 49), (48, 56), (52, 53), (52, 60)]
def r1sG : List Nat := [0, 0, 4, 8, 8, 12, 29, 20, 48, 20, 29, 28, 29, 28, 29, 32, 36, 40, 40, 44, 44, 48, 48, 52, 52]
def r2sG : List Nat := [1, 16, 5, 9, 24, 13, 13, 16, 16, 21, 21, 24, 25, 60, 61, 33, 37, 41, 56, 45, 60, 49, 56, 53, 60]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 1
  | 4 => 65
  | 5 => 536
  | 6 => 393
  | 7 => 30
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbac3bd31
  | 4, 0 => 0xf7a2b905f5fd488df3d9da56f2fb7281f19ed627eacac46be98767a4e73c5ef8df319130de65ad04d9f31ffdd693e53ed48c760ecd048388c1948c19c16dd0fbbdc85d22bda1a204b1e9ac37b186158da4c00a9ea4994f80a3603dfe9c41f1ab9061fd778de02db185e3d24480818ada77d0998174dc130b6f20ac466b39558566f552416329234a6170fe235b1806fb5adf3fa457356860566d767b524d091b515580454e79142e4e5259104dc8d4cf4b3d81734a20d0c6493e7553401ffb733f5bd0de3c53cc7c3bc7b91d363cd594297894b52771fc152751f71b25f67d67234b79f822bf66991ca1ce671854b8c510be65070f059b110b781e4103ed7b37
  | 4, 1 => 0xf7b61283
  | 5, 0 => 0x20919e102011ff711dfb0b3b1dedc8ad1d8f17f51d3a5bfb1ca8e4481be0366f1bde04401a4cf6831843077417affd69170ff57916cb27d5147a7c80140b4b7d138a417313640794130556dc12e0945811defc6011ac7d341175b3f6112719b6111a6f3910c8f01410836e23105cb3050fbb749a0f2f613b0f21d0cc0e6cb43e0e47204e0e0657900de791320db01a610daff0450d8c099c0d77e0280d64d7280d3b03630b7d5bcb0b183ad90b033de40a972e000a105bd409e548e309e3c14e0984487508bbcf400899a055086aef8e064ac4e106149a97051f6180019cd65a0186dbfb0160805e01499ed000ea0e2a00e87d7700bab9b900b386b0000d6ce7
  | 5, 1 => 0x40053f933fdf17f43fa2b2643f6d7f3d3f5baa653f0db7943f02724b3e2f4fbf3c9d8fd83c0cb15c3bb0bb333b5baf0f3b520a7b3b35c29d3aa9af3e3a63ed503a24ad3d3a053c9839f7f13d399e787d39994085395f422e392ef46238a1b82a387d97e837337a4e36a766ef3592c64e34ff15213466969734509ff834421b7c34407998340aea533350e73c32c2f62732509ed431ed082a31d894b2316987842fb576c62f349eed2f1708272ed5ee352e3fd1472d75a4bc2b6e80c52a70151c2a407cd62a2f97ce285a20862805146226a15690267a9b722612b94025e2bb0725a9ce35251b8a6024b1d7f3231515472312171622b17190220d18e221734212
  | 5, 2 => 0x5d9b48db5cdb50c85c5b91075bd46bef5b1e04635a90a01e5a82bd765a2d5e96594ea65257922b045758fe5557395e095552437f55521963552e32ba5507004654f392c754f368ab54a84f8e541e66c053ef87fb53c8ccdd5363749c533cb97e52f87eed52bfd07a5264524151b369015185ea6c4f08a7674eca9d804e8982934e79142e4d6b76254d62d0454cf0d1f44c102eb24aae5a734a89207149d65841496087f64855afce47f6ff1647ab8b3d47a73aa54798b629477d02e9473a057145816c3d449a410f447385f14441741443a24acd4394011043039db142f70c7242d29a89426b12b741fba8d241fb7eb641c213e041a1e46a40fdbce5402ec5c3
  | 5, 3 => 0x80145ab97f81ee867e98dc417e4549697dc5d77b7d1db9a07c0995e17b398eac7ac4dec97a9e23ab79975e75797330507930128278da814178a1c0dd784a90927803523e76643b2a7563e38b7517cdda74b91d227473f79373be092c73388c6772ef1e7a71e8f1c771b04354703b1db06fbbc0dd6f4395556e88c4df6cbbb0a86c2f9d496c1ee2d76b76af486862cdc167a35195674622a866e771f066ba0f4966ad7399669bfe176689feaa665b5e916621603a6619035765f5da8565b515f5659d3459656c09a964cc808664b223c361c1332d618636ce617efe5e615b859160c210d2601049855ffc3f905fe743c35f9883cd5e5df2175e08d11c5dfca290
  | 5, 4 => 0xa52cc5eaa50cae9ea4c00a9ea4ae5ed0a4869feda4541905a4353d8fa3b26c95a383d79ba3265936a2c3285b9fce69379f6cda109f35ba289e9d4b659e475f629debba6f9db7f1b39ca3a18f9c92460d9b4fab029a94785a9a69739a99b7981a98fdb23498d5f41898bbab62962babb195d77efe957eb203956d4bee95646c7b9554ae049520014b9342c610923b0f8d90c5e9e98f6c8dae8e1b79768dbcc8be8d82ca678c51136c8c4bb7658b9a53a78b8202478b59eceb8afb3c338a92ed6f8a7c6c0189c6920d88f189aa889689fb87d0eee187bcfb838744db828706adea86fe5ffa857f596b8563a62b84546dd4826b29b28228175681697bcd8123b7b3
  | 5, 5 => 0xc086ee10c0630767bfc2c37bbe12207ebdc85d22bda52ca9bcbabf19bcaa5343bc2eabbabbbb9820bb941469bb2f895fba7cbbbbba0669e8b9e4b2ddb99e8d13b9129d88b8a80af4b8964874b8814fd6b7e11edab7dad59eb7c5cfa5b79335e5b759d392b7550b7bb6624b37b625bc6eb5717e0cb5254638b51b53eeb50b2ceeb47f198fb2cd8ad6b2b1d796b2417777b229599bb2292f7fb225c437b20a464eb20548d6b1de1662b153f9fcb142551caf7648c1af37e60aaf112aecaeea3562ae5d0088ae56697bae2c27c8adeb1307acb69d54acaf820fac968142ac12460fab7def33ab225252a9df8752a8d38ddaa7d8eeb2a7d7a0bba6e58fe0a6597c81
  | 5, 6 => 0xd3195e28d2b425d4d2b3fbb8d268e29bd1eee3f6d1bc72e2d168bb2bd10a0a73d0d20906d0cbf88ed045f5a7d01159c6d000edf0cfba61c6cfa23d38cf854667cee006cbce6b44a6ce2fc76ccdbae6aecd37041acd167fabccbb0b7bcc2ef81ccc021cb8cbc1de76cba47410cb9ff4e9caf58248ca94d9f0c9fb638bc9ca4074c9a567f0c940902dc9201be3c90ba4ebc870d6efc7e7a903c74878e8c6d74ba5c6242583c5b79223c5981224c503773cc4fa987ec4a64b39c4837affc39ed1aac3586d80c35561c1c325b069c2cce36ec2999d0ac2744a75c26e32b6c240d00fc1e21f57c1b39b35c1b0d08ec1aae3e9c1948c19c1775215c15c4e6ac087182c
  | 5, 7 => 0xf52e8b6df499ce99f302c1cdf279b02ff20b3972f15e3fc4f0db6ecaefe84dc2efbc6b68ef18e3f6ef01eb82eec84a2ced641f0cecdbb786ec9530f8ec30d88bec24d236eb55d165eaf844c9eac66b09ea6371c6e9fb0737e8bab34ee893f830e8354778e822043fe8108ebde7fb4921e6adbb8ce4a804fde41bf19ee3b33c7fe3515f3ae28d6eb0e26d432fe236a178e1d7f0c0dfdd0702df6dd66fdeb675a8de9107b9de47d385de21088cddb671ccdda18900dcc22a69dc421de3db463241d8f6dcc2d851332bd7b95473d77420f8d6d46918d64b9f8fd5b2602ed552be11d5403d63d53d5d83d5323613d4f9f116d4063ec3d3af844cd3ac8ce1d3749a04
  | 5, 8 => 0xffdad9cbffaad520fecd79dcfeac6c12fe8ab7f9fe1d05b6fca6e4a6fbb29d43fbadf6f8fb5529fdfb4aedf2fb19ee34fad2f0c3fa1cef74f9972809f97b3602f8c43ac4f80811aaf71871dff68ec198f68c5e80f602ae39f5f4ee65f54305a8
  | 6, 0 => 0x33dc4ed8332976b232ebfd3a327c7d0432624a78326065323191ecb130ead9672fa0b86e2f9ed8a72f8f29322eddd8cb2d299f7e2c9b71eb2b5fa73329ea52e6285a2086270d52a326a1569026460bbe25a9ce35256e45e72526fd3b24ef50452442a6832329fa6321232dd120355bd41f9cacc51ddbc15e1db81c0c1d1d25d51c751f171bde0440195f743018e97c3c1886e88916d8fd21163e719b15d43e8b145aaf3b13fb8a601351829f121598db0f85a7b30d14f4620b8b0e640afefb050af9e00c0a972e0009457f8709449fd608f8b39005cb228a05304ddc04c36f2003b7da4a023e0b8701fcf090019f1084018aaa500182928b000d6ce700006513
  | 6, 1 => 0x50d3b5b050825f8b4e2ffb6d4e2f9c214dce4ba54d74c1dd4c65983e4c06e7864b29f2c94a9ddf6a4a501a0d4a0bfdc8499f19ae494068f648cb8ba94798b629472c22c9470002204637ada745f80ba545ab9a48449a410f449839e4444e756c44417414441354f34405c44743e2c35c43dfc31f43bf601d43bc545e438ca30643693baa43008fa742e5c3df42871327421a8dd241fba8d241fb7eb641d7980d41b065994149bbcb40bda86c3e2f4fbf3ccc34383bfb07063a26d96d39c39dbf399ca66b3955af80393df5b3390efd91390346af38481177382d598f37d9ef1637bbfe18367fbd94358d480d352ee47534ff152134d6177a34421b7c343d686b
  | 6, 2 => 0x7d0dd7437c198fe07c14e9957bdf91897b80e0d17ac4dec97aa3c0637a1ea62279d2025a79bff56a793edcd2788d02857803523e77e32820778349ad76ade485747a5434747577fd744bcd4e7445d9ac73ee40d5710d2bc4704f405f7043915d70235e056ed843656e66862c6e5917de6cb46a0c6b5f37666b3e973e6a82152d69cb52bc6921a5eb6888f6dc6877815a6711cf2a66c80b756685bbcb661c95a366096fec64c593d5648c8d73646a8f5861c1332d61bc536d5f3e9b105ee01e1c5e540abd5dcf7d955cf611805b9ff6d75a3787bf595dcf5f58b410995842d63c55b9b0ae559928b0546d316053ef87fb5376c9735363749c51b16e515185ea6c
  | 6, 3 => 0xac092051abd57362ab5134f3aaf972f6a980142ba9550c6ba93cae5aa7cef30aa6e0c42ea6821376a6762fcaa5e25b97a52ef9e6a4d17b18a44567b9a3491945a05639b79ff788ff9fbd8aa89fbcd9fb9f9a15b99f6683e59ed5c8239de7d92b9d0094709ad58d1b9ad404d699b7981a987c09cd9852f4fe9816f00697d04698976864ab974433399673bc8794b450c593f13410938a29819360afdc928b07269130054090b5a53b8e72be008cff9f0a8cd8e3ec8c7e9ded8c77ce8a8b84ec7a8b7f2d768b14505d8ac5c83f8a4c3b80897288078785bcf0857113ac82d51104827b89de8228175681d6f8c081357f0280cc67217f346c797dffc10e7d1812c8
  | 6, 4 => 0xdd59c1a7db02d8fada69793eda226944d94f56b4d8b6a7a5d857ce59d7f91da1d6f5bc3ed614e71ed5fe33e3d5b63666d56418a1d53d5d83d3798aa9d2cb44ded21a5b9ed210ff83cee006cbcd133ccacc3269eecc003137c9f928a4c9ca4074c9c77a93c96b8fbcc7a5af52c72d62cfc700fc03c50133acc2be4c71c208d707c1a35669c17980f9c164af82c0ca2c5ec047a634bf6964e8be752266be12207ebcaa5343ba5ee3dab9c634cbb8be70f9b8a80af4b80761e7b79a6cebb70e598cb6fe88c0b67a6c83b673a5c7b61bbbcbb5b50a3eb5810d73b4e69fc1b447dafcb2b79cd3b061d295b01c6963af7648c1af2a4383aeea3562ae1a988cad8e852d
  | 6, 5 => 0xfbdcfa7dfb7e49c5fb534a36fb439ac1f9da22edf94173def908b37af7808877f71871dff6b9c127f68c5e80f66afed4f64c7153f62dadc8f4a6a8c5f4610fc5f3ab496ff34c98b7f2500e80f24fe464f22bfdbbf21735f1f204cb47f1fa7d4df18ea2a4f10fecfaf0f73589f0f135e9f09884d1f022b37aee1b43fded93737ded5c34eaebdda1e5ea3d2c9be8bab34ee8865fd0e85c0296e822043fe7fe8f50e7ad1545e72101e6e7146636e708ad03e702f0b4e6a9fc4be6a2df1be68852d7e5b63f85e5537acfe4f948cde4c76770e3c1d732e335c3d3e23bf65ce236a178e1c2782ee0a604e7e054aec2e02f146adff5a6efdff51e1cdea8d90cde3cdcf9
  | 6, 6 => 0xff343c92ff18b6cdfe6b3c8cfd3c3506fd0694b5fc3f9204fc35c778fc32b63ffbf13dc3
  | 7, 0 => 0xf5eee4dae8865fd0e3c1d732e335c3d3e054aec2dda09adcd56418a1d3b21256cc9e836fc7ac3e4dc50133acc2be4c71b9bca21db673a5c7a323d1d6938a29818cff9f0a788d0285782e51cd6921a5eb6888f6dc66c80b75653667d8390efd9136487f0130ead9672f8f293226460bbe1c4a1dc11944d73e
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0003003300330033003cccccccc00000003300000033000000c0c0c0c0c0c0cccf333333303030303cc000000cc0c0002222222222222222
  | 0, 1 => 0xc0c0c0c0c0c0c0c00000003333000000cccc0000cccc03333333330303333cc008800cc008803030303030303030cccccccc0000cccf030000030300000
  | 0, 2 => 0xc0c08080c0c0808303000003030000cc00cc00cc00cc03030030330300303c0c0c4c4c0c0c4c70303333303033330cc00cc00cc00cc1111111111111111
  | 0, 3 => 0x8844884488448844303030303030000cccc00000000000333333330000003300cccccc00cccccf333000003030000cccccccc00000c0f322222233222222
  | 0, 4 => 0xc0c0000000000003030303ccccccccc0c0c0c3300003333000033cccc0000c0c000000000000333333330c0cc0c00c0cc0c3333333300001111
  | 0, 5 => 0xc0c00000000000033333300cc0c0000cc0c00003000300030003000c0c0c000c0c0c00000000033332222c0c0c0ccc0c0c0cc000000033333030
  | 0, 6 => 0xcc00cc00cc00cc3033333030333338484848484848487300000033110000cc00cc00cc0ccc0e222111122221111cccccccc0c0c0003300030033000300
  | 0, 7 => 0xcccc8888cccc888b03020203030202000cc00cc0ccc0ccf333222200000000c8c8c8c8c8c8c8cb300330030003000cccccccc0000cc00000333300003333
  | 0, 8 => 0xccc8ccc8ccc8cccb000300030003000cc00c000cc00c003333333330300000cc008000cc008002020202020202020cc00cccccc00cccc033000000330000
  | 0, 9 => 0xccccc0c000000003300320033003200cc00cc0ccc00cc0f330330033303300cccc0808cccc0808022222200222222cc00cc00cc000003333030300000000
  | 0, 10 => 0xcc000000c0000003330333033303330cc880000cc880003333333033333330cc00cc00cc00c0033330033000000008888000088880003333303033333030
  | 0, 11 => 0xcc00ccc0cc00ccc3333333333333030c8888888c8888888011111100111111c0c0c0c0c0c08083333333302020202ccccc000ccccc003333330000000000
  | 0, 12 => 0xcccccccc0c000c03322332233223322cccc8800cccc8803333333300330033c0c0c000c0c0c003333333333332222cccc00c0cccc00c3030303030300000
  | 0, 13 => 0xcc08cc08cc08cc0a200220022002200cccc8888c0c08083333330033333300cccccccccccc0000033033300330333c0c8c0c8c0c8c0cb333333300003030
  | 0, 14 => 0xcccccc00c0c0c000000330000003300c0c0c0c0c0c0c0000000303000003038888cccc8888cccf300330032003200cccccccc0c0cccce200000022000000
  | 0, 15 => 0xcccccccccc00cc0030313130303131388cc88cc88cc88cc022002200220022cc00cc00c00000033303030333030304444000044440000000111100001111
  | 1, 0 => 0xcccc0088cccc008b300330033002200c0c000c0c0c000c33003300220022000c0c0c0c0c0ccccc033003300300030c0ccc0cc00000000101010101010101
  | 1, 1 => 0xc000c000c000f333202033332020ccc00000ccc00003333333333333300c0c0c8c8c0c0c8c8000303000003030cc00000088000000033003000330030
  | 1, 2 => 0x80808080808080b3003300220000000ccc0ccc0ccc0ccf333333322222222000088880000888b03330333033303300c000c000c000c0033003300220022
  | 1, 3 => 0x8888888880808083333333330302020cccccccc0088008b333333300300030c8c88888c8c888880331133003311330c0c0ccc0c0c0cce323232323232323
  | 1, 4 => 0x8080000080800000033003300330000000000000c0ccccf311111133111111c0000000c0000000000000000003333cccccc88cccccc8b333333332323232
  | 1, 5 => 0xcc0ccc0c00000003030200030302000000000cc000000cf300330033003333ccccccccccc0ccc3333323233333232cccccccccc000003300330033113311
  | 1, 6 => 0xcc00cc44cc00cc47333030333330303004400440044004703033303030333000cc008800cc008b333333300002222cc00cc88cc00cc8b333003333330033
  | 1, 7 => 0xc8c80000c8c80003030302030303020cc00cc00800080000330033113311330000cccc0c0ccccf303330333033303ccccccccc0c0c000033003300333333
  | 1, 8 => 0x4400440044004400000000000330033c8c0c8c0c8c0c8c3030303030003000cccccccc888800032323030323230304040404040404043333333330003000
  | 1, 9 => 0xc0c0c0c080808083222322232223222cccccccccc88cc8b020302030203020cccccccc80808080000000011111111cccc000088880003333333322002200
  | 1, 10 => 0xcc80cc80cc80cc83322330033223300cccc0000cc000003200320032003200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201003
  | 4, 0, 0 => 0xc050400409040a1040904000f405151400405041300409041200405010a004050700114040a100e404000f0e4050a000d40c0904004090b0a004090408004050706004050403004
  | 4, 0, 1 => 0x518041640918040a404120022405150021420040a00405070a1f40504001e41d04001641c040a0040504120040512001b4051a0400419040a00418040a0e4050400174050410164
  | 4, 0, 2 => 0x9040a004090a001b404000e2f4040a002e4040a000e40a001b0e4052d002c40504002b4040a002a4050429004040a0028405040027405010026425090400405240a004092315004
  | 4, 0, 3 => 0x507153540408000e40518041240918150a405340a00402073300405150a3243105040041d041200425050100418150a0e40530001640400162240504121040504001640500161b4
  | 4, 0, 4 => 0xb0a000e4
  | 5, 0, 0 => 0x15000f38225071d0a00405250915003853f150a000e507150a002850515041200505070b3e005250507003d53c150a003850507231510505073a3b00525053a003850507150027539150a003850507081037505071500365
  | 5, 0, 1 => 0x5071529005050747460050507450800505073e0037505070016375440507003750507430a00505073b423750907410a005071d18040a50905040a00525050704105050718150a5150a1038225053f040800509070a00375
  | 5, 0, 2 => 0x504f040a0050515003638507150036225071d080037505074e0a0050205070037505074d0a00505074c46005054b15000f507150a002a50507040a4a505070a1b4a50507490a105050749000f5480715000f525050733005
  | 5, 0, 3 => 0x9410a003850559150800558070a003750518150a3850718150a225090a0037385050715002b52505075700505075646005053f55150a5053f15081050554040a0052505075300552070a003753f150a512250507180a465
  | 5, 0, 4 => 0x561150a0050515600038505070b0a00505075f0a00505070408005050708001b55e052315005050704002650550150800544053f150050507155d0850507150a5c50507155b0053f3c15080055a0715000f5093f150a005
  | 5, 0, 5 => 0x50715102656707150a0050507660b0a5056515080050715000e2f507150a002e525050718045256407003755e250504005055646003852505070040507564600225050704630050507100f3756205040a0053f1d1508005
  | 5, 0, 6 => 0x5076f000f507660a6e22505040800385056d071500507040800225056c04080056b050a001b550150800225150a00380e5053f040a105053f04000f505070a006a505071508105050769003756807150a0050507410a005
  | 5, 0, 7 => 0x2505077200571050715005071d000f3753c071508005052d15000f5050704120050559040a0050907150a005050715631050507180a705050b0a00385055f0a00385070b0a002250507450a105050745000f505660a6e385
  | 5, 0, 8 => 0x5150a517850550040a00505500a001b5050a00373850507045d0a50577071500505410a007650507157500505074960005051508007450507153e0050507150016509150a730053f3c040a005056c0463005071d0a10375
  | 5, 0, 9 => 0x5041200405071512105071d450a00509150a0076505077b0800505077a4600505070a003d5053a0a003853f1d040a00505150810385071508102250515081079568150a0038505410a003854f150a0038507410a00225
  | 5, 0, 10 => 0x7153e002250715001622507153b422250507233a0050507040a10505070a101b5050704000f50507000f1b505150800165053f1508515050412003850565040a00509150a0038505070a7d7c5071d156300505072300375
  | 5, 0, 11 => 0x5071542805053f0b0800515040a000e5050718150857f020715005410a00382251d150800385050715007e50205150038550040a002250507330a0050a00373822505153e00385051500163854405150038505153b42385
  | 5, 0, 12 => 0x58150a00385053f08003750507570a00505078500375050715100f505840a003850507150083505040a0074505151210385250207150050507530a00525050700825071d15120053c07040a005053f18040a507810a00375
  | 5, 0, 13 => 0x3c0715000f52505073a1050541040a005050730000f53105071500505040a1038507040a102250504000f385056c040a10505040a10795250507103750704000f225056c04000f5053f2315005071d0a001b525640715005
  | 5, 0, 14 => 0x5070a00405071508000e50915040a0050515100f3850715100f225053f490a005250507450050507860a0051d15120038505040a00165053f040a5150507040036525053f04005055015003656b0518150a53c07150a105
  | 5, 0, 15 => 0x5158b00385053f15510f505071510365051512008a50507890a0050550450800505070a0088505870a00375050718040a50507180a1b505070b080051d040a00385051504001656c1d040a0055e05040a005050766086e5
  | 5, 1, 0 => 0x3f3c150a515050763003750507720a005050718150f51d150a1038505073a080051d15000f3850507046000505073a00265050741080054f071508005050715030050507235700505070800375050700372658c05040a005
  | 5, 1, 1 => 0x7040a000e5070800372250507040a5c53f1d150a515071d1500365090715080050518040a3850718040a225056c18040a5250507001b56b050b0a0054f07450a00505078d46005050a0040385070a00402256b050408005
  | 5, 1, 2 => 0x5074112005050746008f5058e150800505150036165071d18150a50507120037505075646105053f150800505071585005054108003850c090715005052315003850550040800505080037385053f043e00505071560105
  | 5, 1, 3 => 0x50704081050507666e0f500040a000e4053f661508505490a003854f07040a0050550150810507150a100e5580715080050715000f0e509150800385250504003850507840800525056c040050507920091505070a00905
  | 5, 1, 4 => 0x907040a005050756009552505151038505120037385940207150053f150800225071d56460050c09150038505150a73935580715630050507151300505070a00825090715120050507330026505070b0a10505070b000f5
  | 5, 1, 5 => 0x5073a000f50507410a1054f07150a105050741000f50507043e005050704001654f0715000f5670715000f5440507040050507043b4253c070b0a0050541120038505070a1037505040a00405050a001b4050507000f375
  | 5, 1, 6 => 0x71d0b0a005053f040a00525053f15515053f0a001b56b05040a10505070a009a5071d660a6e505071500995071d04080056b0504000f5501d1508005020507040057f0507180a5050715989750507960a00505073a0a105
  | 5, 1, 7 => 0x5071510165440507151050c050715005050715630050009040a0049e0507150050907150a1050507450a005090715000f59d070a00375058e040a005091512003859c070a00375051508730053c070a003750507159b425
  | 5, 1, 8 => 0x5040a00a2505a1040a0050550040a105050a1037385055004000f55807040a005070a103722505000f3738507000f3722509040a00385a00507159f525050718155000504001640507180a6e5052d150a0050507153e105
  | 5, 1, 9 => 0x507150017505070800405051508007950515003826505071500a550507180aa350507a4040a5a005073a00505410a10385071d15081050541000f38505074ca3005071d410a005053f0b0a51502050715105053f66040a5
  | 5, 1, 10 => 0x5071512005a90507180a505071a150050507180b0a5053f0a513750507a80a0050507840a105050784000f505071804085050700363751907150a0053f040a002253c07153e0050507159ba7505070a00a6505150800385
  | 5, 1, 11 => 0xc051500385071d153e005071d1500165071d153b425050704100f51c07150a00505156300385071563002255807150a10505aa1508005580715000f509150a1038505450a00385050756a300507450a002250915000f385
  | 5, 1, 12 => 0x5040a730051d410a0038505b00a004054405077b005050715001e50507180a37507af15000f5501d040a005050715ae00505070a001b56c58040a0051d0a003738505040a00ad50507ac0a005ab05073a0050507155d0a5
  | 5, 1, 13 => 0x53f150036505076000375050749080050515120038507151200225051512080052505070b0056b0518040a5b2150a00385053f153e515250507666e505150800785051512007651508003822505b10a003852007150a005
  | 5, 1, 14 => 0x5070a6eb55250507410056b050460005050715b40050507300a005055018040a505040a00385050a001b385070a001b225056c040a00505040a00795056c0a001b505070a00b35071d040a105071d04000f50507563a005
  | 5, 1, 15 => 0x15120038225504f150800505072304005071d15100f50550231500505500800375070a00370e50504000f16505aa040a0050507ba002c5b90507150059c07150a0053907150a00505070a00b850507b70a00505b61500165
  | 5, 2, 0 => 0x25055004005250500373850507bd0a0056c040a0022505077b0a005053f156000505070a00bc502071500265050718040f505071500bb505150a1038505070a104050515000f3850507000f40505610a0037525090715005
  | 5, 2, 1 => 0x4f070a00375050715be0050504120a0052505410038505077aa30050515b40038505040a00785040a0038225
  | 6, 0, 0 => 0x6b0507150800600050718150a5001d150a0038505074c1508006050715000f976050715840a0060507150a008a6053f070a003760507040a000f6940507840a00605070a004237605071508003668c0507150a00600053f150a515000507150036505b607150a006
  | 6, 0, 1 => 0x55007450a00600050756460050507150a10c167f0507150800605150a00388a600050715600050550071508006053f07153e006c00507150a00605075615080060507040a001060507150a100f6050715bf0a0060507ba150a006050715040a10605071504000f6
  | 6, 0, 2 => 0x5070b0a005000507660a6e500050704080050507150a460060005501508005c30507150a0060007150a000e505071508006e6071d150a000f6050715c20a00605071500100f6250507150038625056c07150062505071508006071d15040a0062505071500266
  | 6, 0, 3 => 0x71d150a00106050723150a006050756040a00605070a080037605078d150a00605071815040a60507153b080060005070a0037500250515003850507150a00406050766150a0060507150800516050715000f2c69405150a0038605071508a30066b0507040a006
  | 6, 0, 4 => 0x5150a4600386006b05040a00507150a4600226053f07150a0060507660a460066b0507150a1060507410a003867f0507040a0066b050715000f60005073a0a0050507150ac4006055007040a006000507150810505070a0037386000507410a005056c070a00376
  | 6, 0, 5 => 0x440507150800605500715000f60566150a003860766150a002260907150a00386000507153e00500050715001650044050715005000507153b425050756150a10605075615000f6000907150a005250507040a006058e07150a006050718040a0060507150800376
  | 6, 0, 6 => 0x71d15080050507150a00c667f0507150a10600020507150057f050715000f6000550040a0050507150a008f6050715c50a00600050a00373852505071504006053f0766150a600070a00372250507040a006e60507150a00a2605a107150a006055007150a106
  | 6, 0, 7 => 0xa90507040a0060507043b0a00605070a7d00376000507840a0050507040a005160507150a00c76053f150a003863f07150a00226250507150a10625050715000f60507040aa3006053f150a0800605150a004238607150a0042226050715490a0060005410a00385
  | 6, 0, 8 => 0x507153b000f6c80507150a006a02505071500605071500510f625050715001060507150a730060507040a003760507159b0a00650071d150a0066c5807150a0060507150a00ad6000507040a105071d56150a00600050704000f5050715006e0f60009150a00385
  | 6, 0, 9 => 0xab250507150060507150a00386056c07150a0060507150a007960507150a103760507150a08006050715000f37600071d040a0050507150a002660507c9150a0060507150a00766071d150a006e600050715100f505077a040a00605070a000f3760507153b0a106
  | 6, 0, 10 => 0x71d150a10505070a00377c602050715000f6050715450a00600071d15000f5071d153b0a006050715000f166053f15040a00605aa07150a00605070a00103760507150a63006071d150a0051605150a73003866b050715600060507150a00ca69405071508006
  | 6, 0, 11 => 0x507150a0078607150a00382262505500715006056c150a003866c07150a0022600050718040a505150a003893605150a0800386250507561500607150a0800226071d150a003760005150a003850005070a0040505150a003876605071508460060507920a00376
  | 6, 0, 12 => 0x90507150a0060507ba15000f625050715006e6053f071508006940507040a00605071508004266b05070a0037600050723150050507150a7d0060005070800375cb0507150a00605b0070a003760507661508006050715120a00605b60715000f605071598000f6
  | 6, 0, 13 => 0x250507153b00694050715000f60507040a460062505071500516504f07150a0060507150a000f67f05070a003760515120a00386000507490a0050550070a003760507560a00376050715040a0060507150a001b605070a0037916002505070400500150a0038225
  | 6, 0, 14 => 0x515040a003860715040a00226056c15040a006050766040a006250507150037605070a006e3760905150a003862505073a0a0066b053f150a00600250507151050507150a00c1600053f15080050507150800a762505070a00376055407150a006940507150a106
  | 6, 0, 15 => 0x5073b0a00376620507150a006cd0507150a006050715920a0060507159b0800605070a0051376053f07040a00625050715009f605150a000f38607150a000f2260507040a00426a00507150a006250507153a0060507150a4610605071546000f60507150acc006
  | 6, 1, 0 => 0x71d150a4600605150a0010386000507150800507150a0010226000507150026505b007150a006050747150a00605071500420f6ab0507150a0060507150a003665e250507150060005070a103750507150a002c6000507000f375050766150a10605076615000f6
  | 6, 1, 1 => 0x71d0a00375050715ce0a006056c0715630060507150a00916071d66150a006055907150a0060507040a007060005071563005000507450a0050507150800386056c0715080060507150a0095600053f040a00505074c150a006053f07150a106053f0715000f6
  | 6, 1, 2 => 0x56507150a0060507150acf00600050715120056b05150a003860507560a460060507150a10c76050718150a00600051508003853f071d150a00600071508002256405070a003760507150a60006071d150a00426055007150a006050756150a0063f3c07150a006
  | 6, 1, 3 => 0x25050715460067f05150a003867f0507660a0060507150aa30060507040a00386056c07040a0060550150a003865007150a002260507040a080060556150a003860550150a080060756150a00226000507040a0050005070a001b505075615460060507151200386
  | 6, 1, 4 => 0x6b0507490a0060507150a081069405070a0037605071508000f6000507150a10500050715000f50507d1150a00600051512003850507150a00746a90507150a0060507153b0a006050715d00a0060507150b0a0062505150a00386050766150a6e60507150408006
  | 6, 1, 5 => 0x2505071500426050741150a00625050723150060005040a003850507150a003760007040a0022500056c040a00500250507003750507150a10386050715000f386056c07150a10605150a006e3860507150a1079607150a006e2262505076615006056c0715000f6
  | 6, 1, 6 => 0x5153b0a0038607153b0a002260507150a3e0060507150a00166440507150a006053f07150a5160507153b0a42605070a460037605077a150a0060507153b4600605150a00513866b0515040a00607150a005122625053f07150060507153a0a006002505073a005
  | 6, 1, 7 => 0x5150a003738607150a003722605070a00374060507660a00376071d150a003866c071d150a0065e0507150a006071d150a080060005150a103850007150a10225000515000f385050755150a006020507150a006000715000f2250507150a00b560507150800106
  | 6, 1, 8 => 0x541150a003860507150a980060507d3150a0060507d2150a0060507040a001b60507150a00806055015040a006053f070b0a006640507150a006
  | 7, 0, 0 => 0x507150a001060507150a000f6050715040a0060005150a003850007150a002250507150a00386056c07150a0060507150a08006000507150a005053f07150a0060507150a004260005070a00375050766150a0060507150a460060025050715005940507150a006
  | 7, 0, 1 => 0x71d150a0050507150a00376000507150a10500050715000f50507153b0a0060507150a00516000507040a0050507150a006e6250507150a0067f0507150a006055007150a006050756150a0066b0507150a0060005071508005
  | 8, 0, 0 => 0x507150a005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fe01e3f58fff0200007c40ccbf7fffe046c00f880005440
  | 0, 1 => 0x33408d801fb03fc0771ffffff003e20665fb93ff027f807ec0
  | 0, 2 => 0x30008018004003cf8f186fedbcfff7fe7ffbff0e0539ffabbf
  | 0, 3 => 0xf0ebe399a0403c00201ff8107ffc1dff800403ff0236007c40
  | 0, 4 => 0x6fffffc801fc47f03fe0001fbfcf20249ff813f
  | 0, 5 => 0x3f60001fbe0c0fa8006001833008c001fb0333fdce007ee4
  | 0, 6 => 0xf0c1c39fe04fccdaab6007ec00f3e3d87f51ffff0200067c58
  | 0, 7 => 0xf03fe0601fb03c3073fe00100ccbf72079f183ff02701f803f
  | 0, 8 => 0xcfbf7e061f18030f8c1ffffc0003e2000151003ff8ffe00380
  | 0, 9 => 0xfc8080061f1803df8f79e7ef8f03fe000000003cf881e68100
  | 0, 10 => 0x3e2067dfbf000f881ff7ffc0f3e30786040000a881f97fe4
  | 0, 11 => 0xfbe3e7ffff9000f881ff83bfccbf607fe0403f0ffc1fe0100
  | 0, 12 => 0xffc08c079f1e3c0ff81ff8387cc3f707ffff03c2ff89997ec0
  | 0, 13 => 0xf3e3c0015103c0ff81fe7ff8ffffe079e0e7f32fdc9ff8124
  | 0, 14 => 0xff3ff007800e332fdc006801b0fea3f879f183ff027e005440
  | 0, 15 => 0xfffebc1fe04ffc3af8e0000000f3e20665fb93c057001f803f
  | 1, 0 => 0xf03fe0079f10302fd881e544033409ff860e13f3020066811b
  | 1, 1 => 0x304081f81ff0300fd81fffff8ccbf72064009000a881e10384
  | 1, 2 => 0x795103cf073fffd5400000007e7ff9f020509e18100
  | 1, 3 => 0x2a207ffff03ff0201ff8384c03f607fe0efccf023e66d55b
  | 1, 4 => 0x2a207860e0000007fffffff003e2000000fffcfff1ffffe4
  | 1, 5 => 0x3f4080601fb0003000e1e7c7ffffffe7e5ff93fffa801e7eff
  | 1, 6 => 0xffe3ff9bff6fc3070f9f7efcf001c07fe04003cf8f1e1ffc7
  | 1, 7 => 0xc03f60661fb803ca881e1abbf0fc01f9fbf5efffffc1e183bf
  | 1, 8 => 0xf141c0000a1f32fdc9997c60ffeaa0665fb93325549fffd60
  | 1, 9 => 0xccaa20061f183fffaf0187c60ffeaa0000aaffc0aa81ffd540
  | 1, 10 => 0xf3e3c079f1e3c0fa80187c60
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3fc94e3878fffc001547810ccb336fffe66ea8f324abd66d
  | 0, 1 => 0x334ccd8007e49540fd5ffe66daf3c3c6659993ffc0db906600
  | 0, 2 => 0x334ccd990664abcf0f192e609ccb33266f99b58e3c39542992
  | 0, 3 => 0x528f519a664be8c001ffe00555c3f7fd1e64bffc013fffe7d
  | 0, 4 => 0xcc9000666fffccc955f815fa33000007ffcda33edffe000
  | 0, 5 => 0x3000007feae8f324461818330ccd0007fff33ccca001ff6
  | 0, 6 => 0x50c3c39be67fd9a9fed547992af3cfda815803fff325567818
  | 0, 7 => 0xffffffe659991433f3fffe000ddfb36d798183ffc0d00b806d
  | 0, 8 => 0xffff3ec618182b8f0e1ffe600ae3c382251992bff0faa00782
  | 0, 9 => 0xfeb000579e1e2bdf0f3de7e78fb7fcdaae19b6bcf021f6e000
  | 0, 10 => 0xaa300077df9f3e8fc21ff7ffeaf3c387d7800140ac01fd7ff6
  | 0, 11 => 0xafbc3e7ffffdb77ecda000182ccb3327ffc027f8ffe5fe6000
  | 0, 12 => 0xfffc0c7fff9f7fcfff5ffe787cc33307ffffffeaff2d996600
  | 0, 13 => 0xbf7c3c82941a3ffccc9fe7ffaffffc928e1e3f73cccbffe064
  | 0, 14 => 0xff333002801a332ccc002800955eb36d79c1a3fff3fe005000
  | 0, 15 => 0xfffc3c19a666d57afdea18605af3000775f9d2a85324000000
  | 1, 0 => 0xfaffcbd79e1e322cc095e7068334cffa86181373c000440992
  | 1, 1 => 0x1040c1ff5ffdba8fc21fffffacdf3368240192a8e000a10786
  | 1, 2 => 0x114804d79c001cf3f3ffff66d05c036ee79f9d020c08a18605
  | 1, 3 => 0x55e3327ff9993ffcc0bffe604ddfb36a861e1ccf333eefdfff
  | 1, 4 => 0x4023002861e080033ff54799288300000001b7fffffffff66d
  | 1, 5 => 0xbf7000661998003000b5e787dffff3e7fffffffff0215e79fa
  | 1, 6 => 0xaf3c3c7dbfe6c0003059b666c50c3c3fff81b6bff0fbf5ff97
  | 1, 7 => 0xd83b006659992bcc0c0a18f9705ccffdfbe7efffccc0a187ef
  | 1, 8 => 0xaa14080001e1f36ecd9996060fffb006e5d992204001ffe060
  | 1, 9 => 0xccb3326efd9b7fffcfb996664fff332000264be8ec01fff068
  | 1, 10 => 0xefbf3e7f9f9e3e8f0211a7068
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 212 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 212 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 212 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 212 then wireAt i else 0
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
  | 5 => 182
  | 6 => 154
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x506bafc0504427884e2f9c214d75d2834c4d99754b16b6464977a7894843bb29472c22c94712da57466d874045f80ba543e2c35c43cb305f4298a2634202696241d7980d41b065993d06ba2c3955af8036fb77fa367fbd9435b560253426683c324fbdff319450c030ead967306431562fa0b86e2c9408452ba307122b8e0a1d2afe16d029d0e71627b1d390270d52a32594ed48255aeae32526fd3b21e882421e3db6131dfaa2761d304b8c1c4a1dc116d8fd2113b69feb138d8e06112682810ff49f000f89cc220efdb8c30ba6e7190b8311020ac396b8095a4f9509457f8708c986a208b46d510543520a0507d24a031b25530182928b012c0d91008b5d72
  | 5, 1 => 0xb673a5c7adcd7710ad42c5dcad029ac3ac5c9811ab1db9a8aa1d3045a8278f7ea7917a23a543f737a454f775a427ef35a4086f5da055bd5a9f6fb87f9cc9256d9ad58d1b97e650a695ccfaf9924831019158140991300540912274d190fe5cc8908fbf909003ac318e6b66dc8de1080a8c77ce8a8b84ec7a85da19218557f36684c8a95682d511047eeb74987e4bf07f7d909d0c7d57894378f1195278b70c52788d0285782e51cd771336247551c519747a543473ee40d5708db607661c95a3653667d863418e25612786165eb2c1245cb2ce5758eff59a580322c057b30433571ac81f55d90bb554cf8202533f0c8052fa22df524699ac5221d82d50df79e8
  | 5, 2 => 0xfc7fe239fc2323b9fbb36f5afaf67945facc52eff6b9c127f62dadc8f5eee4daf4bd66c2f4bc1a41f09bc323f0696569f0467c5cefd1bc74ef870bcfee30414eed93737ded681b49eb3a1e25eb1aa93ce9f227a2e85c0296e8004a91e7fe8f50e6c6a7e3e61dbf77e3e339b9e3c1d732e335c3d3e3115bb7e23b9ab7e09cb756dee81923da2e9f5fd86beb13d7dfd7b4d6d7f5dad6b088a7d56418a1d51dda28d2b01556d290150fcc1476cdca0e2c82c96b8fbcc8acf433c7383a96c1a35669c0593570bc20f7bdbbfaae96bba0846dbb3e2c85b7a8a290
  | 6, 0 => 0x69393e0e68c5b77067f91058674d25b6653667d85f542ded5d5700715c2c0a3659e07bb95864bb4f56955d3e54a275ab524699ac523d81b04ecd458b4e47719d4a751f1f473ecbde44460e5c44099ede437d8b7f433ec291412fc6e540a3b3863f7c887d3d1515133b801f0536487f0135abe04d3537f89934e41ba73426683c33054d3b32d20854327939dc31a0703c2ff1d6852f4207b62ec86fcd2e2278742d3836de2c3cc1332962e93a24a78eaa241d2fd823b7f5d72100ebab1e3db6131c4a1dc11b386f901acbddc71a81b71a1944d73e16bb6d73145db8a313e1957a124c7d47120450360ef334200a06008705b71bd003b5e5e90112603d0060053e
  | 6, 1 => 0xd1df93b0d1191397d0da2292d0588d27ce921bc1ccb48c12cc9e836fc99fd69fc7d0788ec7ac3e4dc5ba9f02c57e2f84c2a4578bc1ca31ebc13e1e8cc0e48d2fbdedfb5eba6280b3b9bca21db750cc4db6ac893fb4d3ee5bb479dde1b3a11441b36c735ab0b46aecad029ac3a9fd5440a8c1066ea7305970a323d1d6a304fa49a0ffbe869f96776399574d2198cb39c2947c008092bc0a0791ef97289132a11390fe5cc88e58c91a8af98e908af95795856ec4e7848fb5f9818a6f76817645f3802e4f707f6599de7ef7c7907ebff4367c91e56d79b80d74794d8385782e51cd761bee3670d058066f06b7816c6881536c091bb66b8d93ca6b5a01f66a00ee96
  | 6, 2 => 0xfffcab18fdf10938fad67edcfa52787af5eee4daf0bb3d21ee3f4a8eee343dd0ee30414eed697ac1ed448ad2eb0c2bfdeaf3f0adeaadceb4e97b344ee6804f56e66f4d47e2065f60df966d64dda09adcdab5d8dfdaa42842d8d4ca31d831c29dd5faf238d3b21256
  | 7, 0 => 0xc57e2f84c2a4578bb479dde1433ec2911acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4c100801008c1008410006100c41000e1000a10000000081000210000001c810048100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x18a26751591587825395855765413210
  | 5, 1 => 0x76c515018999687582712a6527657b73
  | 5, 2 => 0xd830875675203911584a695520814555
  | 5, 3 => 0x8315588c8571521337d5615539151718
  | 5, 4 => 0x96d27395864139591c28618906723389
  | 5, 5 => 0x5256939512515105055d61
  | 6, 0 => 0x31995527555152255556585855658525
  | 6, 1 => 0x22725552557552525223953985521355
  | 6, 2 => 0x553985565612555562555555555285c5
  | 6, 3 => 0x5525555575255392a555525515552525
  | 6, 4 => 0x52555252552222162552257572
  | 7, 0 => 0x55555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 65 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 65 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_528 : ∀ i, 528 ≤ i → i < 536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 528 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 536 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 (range_split z5_240 z5_256))))) (range_split (range_split (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384))) (range_split (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)) (range_split (range_split z5_464 z5_480) (range_split z5_496 (range_split z5_512 z5_528))))))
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 393 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 393 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 30 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 30 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 48, 56)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (0, 16), (6, 2), (4, 5), (6, 7), (6, 38), (15, 7), (8, 9), (8, 10), (8, 24), (14, 10), (15, 11), (12, 13), (15, 13), (29, 13), (14, 46), (15, 47), (20, 16), (48, 16), (22, 18), (20, 21), (29, 21), (22, 23), (22, 54), (31, 23), (28, 24), (29, 25), (30, 26), (31, 27), (28, 60), (29, 61), (30, 62), (31, 63), (32, 33), (32, 34), (36, 37), (36, 38), (40, 41), (40, 42), (40, 56), (44, 45), (44, 46), (44, 60), (48, 49), (48, 50), (48, 56), (52, 53), (52, 54), (52, 60)]
def r1sG : List Nat := [0, 0, 0, 6, 4, 6, 6, 15, 8, 8, 8, 14, 15, 12, 15, 29, 14, 15, 20, 48, 22, 20, 29, 22, 22, 31, 28, 29, 30, 31, 28, 29, 30, 31, 32, 32, 36, 36, 40, 40, 40, 44, 44, 44, 48, 48, 48, 52, 52, 52]
def r2sG : List Nat := [1, 2, 16, 2, 5, 7, 38, 7, 9, 10, 24, 10, 11, 13, 13, 13, 46, 47, 16, 16, 18, 21, 21, 23, 54, 23, 24, 25, 26, 27, 60, 61, 62, 63, 33, 34, 37, 38, 41, 42, 56, 45, 46, 60, 49, 50, 56, 53, 54, 60]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 51
  | 6 => 583
  | 7 => 1299
  | 8 => 394
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa07e01fb90321c6f0c1389ce
  | 5, 0 => 0xfcae912af7b477b2f04b3544ec7e9eddeb5d4fedea303261e92dc255e0b0ab73df737ec5ddf100b1dda33baccdd1040bc7bbe56dc00c431fbe4dbacab97eb479b9142c06b40f1f93b2ddd81eaa57f42ca480d993a21c1fcca12246a898d7aaff98a358ee929077688d4d24568b8c4030864c3e86845113ca77e6e170738521ea69f0053666483ec461f49cde613d66cc5be0bd17547d34335476bb4c4d04a8804337beff3f63c9a43aefe65133fe58222e4718072cd921ff2483c8071d697fa710a387e60b5bc3a90485544b
  | 6, 0 => 0x1c3f645e1c1599361c0160791b73c8431a5661b71a40f815199dd98217efa341175d6c47163559a8161caf03158d112f157f3991154fcdaf14ca52ab14286c7813e5b0d91392bf1b12f6189b1193ade3119380261180c7d01143a97910b7998d1074ea590fd976680fa452a20fa2ec800f2a5a410e688c9e0e5370570d128d140cbf128a0cac04340c8642670c07b8990bc26cb40b1338780aaf4d9209d1767009a0ecc40981581a0934785808a18c2f0871501e08241d8b0811f57606b92f31069b269b05ffed6b05cff2a2058efa440583422604d9084403f476ae03d7f6f602f3aab902c2107702ab0b6701f94bf2018f208500f253ad00ed4ed900e26d5d
  | 6, 1 => 0x37ca3d2337c0050137a0a313375fb4b037136628362fd3fb3602f66d352e08f935244af2342c72ab33bc05fd33a4ef98339073bb32e3d99c32a2513032544c21323d98d6322bb5d331db644631a7f2833192219f31105e492f7403fe2f1dd5df2ed22f982ddd4e492d516cd82d1100d02cf769d22cf578632cf2d9552c8a7aec2b2c16b02af252692aadc14e2a28944a28ddd14328d14bc72884433828308f0a27c2e3ac279c8c5625fb634625cfee9e253dcc152537c88e24fb25fa24e121fc24c3f7b824778da82444d59f22a97f232227a7d622148c0e218d944121137b2620cb2ae31f869aad1f6e84d71f4be0651eedb4ac1e90d13c1c624f891c518c73
  | 6, 2 => 0x550b875653c6b00353a3635453917a3a53418ff2532b2cf9522820b05216f82b50f54a7d4f4dfeb54f34ece14ed33da94eb59fa74e560d574e46b5b24e38d3074d90f0214cf5dd8e4c9d8aef4c7bc4734c7189704c1db4e24bce11fb4b5fd99149d2e73f4964aed54945224948f57ff548936428483a2b4147742026474dadde45f9d70245e7e8144515c40c44a23b90446da40d444fec94430cc6d742e743f742d219aa427d86ef4261ecc441c8ebc3414c871840b79ec33fe8a6ec3f517ee13f517ed53f1fc1513ce80d9b3c9eed293c6c68f53c3ca5973baa28013b33fecf3a6a89c23a472fa93a39942e3a0ef85d399707d9397531d03939b145390e90e4
  | 6, 3 => 0x74c0d74b74a73830749aecf57469bf447362ee9e7336cb6a72dc697372bac0d1726aa364722aedf371b9291471818d007118eb8c70bb7ec5709e00ea7067f20d6ea8d27b6e8633bd6e29e32b6df7f22c6db989c56d9c922a6c7c38a26c34c57e6baf11396ac894dc6a8c71726a3e29c06a2ab2d06a26d70569d810ea697a5a8069439605693650a267c79e1567c180dc6714cdb466f9d92f66cf03ad646428286435b720636ca34e62b513a862835624601f9b275f35f9945eddc6785db4974b5c2a78405c25d8dc5bf788b75b88e6595b56bf765ac99c475a7eb5e759b6027d598ffec459480505593c8cb2591e8e0357890e4f56f6006a56e34620560f890f
  | 6, 4 => 0x8e9a34d38e84a7798e30d21b8d9b05e68cdd263f8c4a686a8c32a5d08bfa771e8ae12d728ac708988aa9edff8a8ae52e89c6fe5988ee46338846ec65881eace887bff4988757a23686f12fa68680402786766f78866fa6358642e26b858ffb1684c33193847687cd8373d4f78326cdd5831fe72383059c8d8293b02c8283ecca82584a87817b8609815baf6c80b5fb7f804778e67f74bfdd7f26206d7e6cdfa97e42e95d7e2203987db30b077d63bf8a7bf5fc737bb8fc0f7bb6ece77bb49ebe7b822e067a9d362e7a5ff8767a089127798e7280796beeb9792375dc79079c9e7818fb0277f9f68f76c822de768a06b675e884d3753bb79d75359c4374ccf822
  | 6, 5 => 0xa8d7fed9a7b032f9a75d707fa752a894a600681fa5c841c3a50e0013a443ee95a41b7748a35559c1a34ef7c3a347e641a3110985a1d65438a18fdd66a153cd07a0fd2790a0c5258aa01c8aa99f97d78d9f40f13b9eee65149ed75ce79e6b53659e40969c9db120409d6c73f59cd96c1f9cc6b3c99bbad6529ad50e539aad57ee99995c50995dfb0b994d83eb993c46e598a3f6b5981afcb597ca377c97a3c53496d022fe96cad76395766cf095340fff951ad1a794e6d8bd94aa8ff1934dc0c59339721393353f26932fe7629329ca29930ec3bb92e22fed9250764f91444c5490e8a77a901c0b268fd18f148f9b9d3c8f4db8a88f4a87aa8f411d858f2188db
  | 6, 6 => 0xc4f9b659c4d18c0bc4bff212c33fbc17c33ca7c5c2d6683fc2c4c756c21eef70c1a3ae59c105f637c025ce7fc014746dbf782fa8bf50ee5abe53647fbe127548bdaf93fcbd9a53b8bd1a3cccbd0c01ccbce87625bcd072d3bca91ae2bc55ecdebbfba6ffbaeea8e0ba2e2840b9da2cfdb8f1576bb85a8107b856ecc9b8495882b7183819b6f36d70b574e0acb527a96ab501ec56b4e54c79b4c3f7b5b482f0eeb34c3481b3283de5b2e43f60b2936c67b2809211b2007252b19239e8b177a21bafd002d0af9a10f8af33ddceaef1b274aec57826ae6de5daae5ed616ae2f45d7ae0e98deacf91325ac808f96ab3e61ffab3bdbd8aae66973aa4c7228a93ba6e9
  | 6, 7 => 0xe0402588dfee6405df55d633dee94f4dde5fd5fedcfa8335dcc8e14bdbc9ce52dacc33ffdaab32efda8a71d9da1f16d1d9ab7494d96d9d38d8efcb27d89d03bbd897bd76d7e0de2ed7db876ed75c2b7cd7319e81d716abd5d6f2363ed67f17bad642408ad57b2759d5691791d5261d26d4e1b138d4d1eeccd43bd96ed3dc9806d380173ad2bbf53cd23c4106d1d19080d19dd96bd17615d7d13fc2fbd02915e7cf9d89d4cf3ac673cef02630ce773a63cdb89df2cd9a097acd99d142cd5e1364cc85c0abcc80e888cbd33c18cbc0cfc4cbb1d069cb6222b6cb45a701cb150d8ec9eea297c9bae7a5c93c6f9dc93a1aa5c9255f8fc7c62104c6b97b78c5df4252
  | 6, 8 => 0xfce4815cfcae912afc48b4fcfc45030cfc40f0a2fc2305dafc188430fa6b8647fa55cb11f8d81c5cf835839ff7d9fb2af73af9a5f6326a1af5737ddcf4cc952af48cdeb9f48981fef485ba5cf44472d1f3f9d53ef3c0e7e7f30c5ff5f2f607caf23ac100f1e0a72ff1df3872f1825414f18093a8f14535bdf0b925d1f076769df06a5848efa478c4ee935297ee54fc9bedb711aeecc52c5eecaa7c0fec124412ebdc7580eb723cdaeb441abdeb40484dea61ecdce9efb04ae9aff823e93ae359e923d34be8a4de48e81381bae7e34cdee7b68914e781d94ce76a22c4e6828bece6785e84e66b2a98e547170fe2de9d27e25daab1e199202ee13de02ee0428c8c
  | 6, 9 => 0xff88ed7eff6f2b20ff2a1ffaff255ec9ff0b0fb8feabf47efdc04887
  | 7, 0 => 0xcfb2fe10cedc5dc0cbd06920c8f5fca0c8642670c1dbad20b71a1530b122d8a0b03a6c90b018c320b00fc670acbec790ab4da9b0a9a02810a8e4aa60a8d848b0a3c32b10a16e8b30a0b8f2909f7e23309ae65c8099f7102096bda9709324348092c900108f576a908743952080b01b407c5c6e5072c5978071542fc06b92f31069c74cd0685ca9d06509fbd06346dac05f7bab90587e53a05564022054420de053b580f0488d7a504887fe704886bb1047666c9045dd128044974c503f5d275035a89b902f6097d02d3543102c210770269a966023400260223d4620200d1f901e8513e01c289de0108e5b400e8f1250088ae1700776e280063290e002e01eb
  | 7, 1 => 0x186521b918586aa41849b63b17f9ad8717e9d51617d2d3df17be65d617a983b51787f8a116d92f2b16a0377716992b53164e8b7f15f77663159cf6ac15892a96154ab0921537748b152a8e2c152301d014c6e9a214a12c09147e6fab143703d2140d7c1713cf52bf13c3c6f113c34c8f13c1f59a13bcd8b81338ba141319824c130d28a912f6189b12d1c16312ca5ad012a72040128a7d231280c9e31228b4f2117c5d7a10f199e710e6e94c10a3a207109b27f8106fb9701054d13c1034faee10221f960ffcf04e0fe4807a0fc937ce0f79a0070f6a07010ec8dbcb0eb7a5e40e8677ed0e793df60e70cb270e68e1d60e26c5220e1a86fa0d8ca62f0d1c783f
  | 7, 2 => 0x25806c8925261eb125221c5c24d6385b24d4c45a24b30e0f24aee481248a45722486df6d245c44e424411adc2411ef622406c30a23a70eef23a4b18c235bd25d2336da2a2268518c2264a50f2203f36021a4086a219ec3c921958f5321294e63212859a62123956b210be0731fed371c1fccafb91fb8f8211f4be0651f45c32c1f26afa41f03663b1e9b5fa41e76d5dc1e4b19101dd4b4591dd45e7b1dad5ce21d715cbb1d6af0011d3340931cb186291be566f21bd246171ba06f611b8f739a1b4655be1b42b1e41ac30f491ab702c01a9f88d11a8622171a5b607d1a490e301a2a190d1a07791719f498b919ac813e19a999ec199dd9821985a3501913dd41
  | 7, 3 => 0x31696c6230e888ae30a8fd4b309abab9306e2d2c305344f8304c08022f5778172f17d01b2f16662e2f08f5352eea2c722ede0bd42e85d2d02e2207a12dab4fcb2d45fe3d2d297a042cddccd62c197c892c166f692c0645762bd6d1f12b77e6432b53f0a62b2aacc32b1e192d2ae763372a938c8a2a815de32a7d035e2a7bfa672a42c8d42a3744eb2a13841f2a0a02e52a06110729f55d0729ecd1b829c047002987648229351be128ee4ed028e4761628b37d282886b73b285bb2f5285ab5bc28308f0a281a8c0b28156ed628073987277412382709047326e31d5326ae38cb26adb1c2266bf315265322a2264238f3260f9b8a2607f10e25d6a84a2586011c
  | 7, 4 => 0x3b15eec93ac6f2c43ac3df373a8b160f3a89dedd3a472fa93a288cc93a00546e398d3f37397531d0395aa7ae3945cef138d7266d38a98755389ae801389716f13852bb353825b5a73813a48c37d37b42377c2d26373c409436eebd8f36d7a2e736979f0f3695c0743667ad59366673c7365431f136149b0335ea576235ba858c3583b552357f32003563c0c33556bd4b354d8b9b3544149235429a7d35144a5834a8d1893493b376347ce3673462b20a343afc2a341d7fb9341aa60433fda96533c0695633bb4c74339b778833988fc133798ac133733214335b928f333f52203303042432cd9bd432c8ce8c32a3b0fb327887f8321f7b4831e43ac6316b575e
  | 7, 5 => 0x485808ec480d38b34787f8474705cd0c46fb998146b953cb46b7a8a046a68bd7468109b64679e4714622075a46026c8b45c13d3644d4ac1744c96a084481eb894443a62e43ef480443c7088743c3c2f543b0ca6143a9331343444f4c4326af23430b7abc430b449442e3b17442d2c4ba42b5ce4342a194c041e4d9174175ff7f4126cd624110500040fcc6c0409fdf8e4061b8be404565ad3fcfe6593f517ee13f4436e83f2faa393ef547203eaa72463e7371593e498ccc3e4237dc3e4237c93dfab1c83d78517b3d7411403d5e093e3d50c5083ce3502d3ce04da03c8824a43c7bdabf3c34a86f3c11e8613b90129a3b8382913b65c5763b6208a63b22fe0d
  | 7, 6 => 0x5480069e546806ba53fce3d253fc1d2153dc4835537cba175371a5d052a828be5276fbb4525bf1425212e8a0518b7826512280e45110bf15510e482750ef325250e6fc6a509816835090647c5089445a505f27c44ff08eca4fe3b7534facca034f9848c44f4a472c4f31d25e4ef461ac4ea3ed1d4e6207364e3d00674de2f5b84dbaae1f4cf8e6154cf63ec74cdff1574cc485d94ca4ab114c9579064c8109bc4c7bc4734c76823a4bd18b054b861d0e4b5fd9914b1ac0df4ae5d6f34acfcc974ac95b1d4aa5a7154a723d414a45679f4a3ef3444a35ad2d49eb457449c60b8f4971837a494b1132493a3d1d49255008492308b449116282489020f2485a481d
  | 7, 7 => 0x5e53fbc75e4f28b75e3b45e55e27db945e0e9ba85e02fe6f5dd236365dc987855d7fe0e25d64b2555d4f38c45c52b90e5c48e8f65c105c1d5bd700805bd4ebe25bd0e3475bab2ab15b9583c35b8e86565b6abffd5ad3fabf5a78710d5a6d00095a636f4c5a4729ec5a21302d59f81b2a59ee1c1d59d0df6659be7c0b599cda565962a6fc593ca6445905151058958aad58711516586a9f7b5825535257ec495157cdfde557b1a9c8579c1b515789a14a577d114156e3462056df74ad56d42e4b56ca85d756a432ef5675ea5a5628f99d561247ff5605378355ed9ebb55d012745582290e557be241556c11fa5562347f554a2b935512be1454b82ef454a74545
  | 7, 8 => 0x6cced5246cc2f9956c8e742a6c390a986c2a1b106bf854e46bd5743e6bad3a476ba2f0366b692bef6b5bbbd86b467a036acd70e56ac7ced96abe13446abb37fc6ab4197c6a767dda6a34970269e7dffb6968ecf16950f80a694c143368dd9d32683394b668147d2c6809b71d67f45a5f67866c0366fa0d3d66b7c787669ea43a668d81b9668ac46f666f0f8f665f0a646643d6af66405788663c6d8f663c5f79662dcb096608ecf96597413665311e6d64e707ee64bbaf2564a674f86473e4d3646062936456dc30643018b163a920e463a7a6cf62a0087c62887c90620606e5617a25746174733b613b6e896139509a60db29cc601495f75f1d6e745ef7d2fc
  | 7, 9 => 0x78ee12a17886a66078628601784fd3e1782d19fe7818985b77fe487d77fdc25377d68fcc77ca71f777b53b0877b01d8477a10ee477881506775e03777714fef876dde86976cd884f76c822de765fa8b5760bbd91760051eb75c37ae1757a55fd7579502975538ec175376d9a753634f475319e5874ececb174b81c4374ae7ec67471dcfa74667a767407fdf774074d4173bf068673bd8ac472f849007273ef4a71e3ab977102c9b170cc62d87058a1c770534f06702b4c8d702a428a6ff3e55a6fece49f6fd1d1596f8b24a26f8b17d96f41c2626f21a2976f04ae7b6ee6d7d06ece6ac86eb472ad6ea6f1676e94eacc6e91edbf6e6f5ae16e1290706cde6513
  | 7, 10 => 0x885717d387f2ce1b87eaf9ac87c2a8ba87ac320f87a1c454877b97b7874d6d9a871a19df86bcd8c88687fedd866fa635865d7e20863d4efb85cf672a859f4d148571ef1a8531b6ac85314215852f922984caf04984b0a6eb8457b17283782aca831446b882e891d382ddb2178267cffd820dbd0381879df1811edcdb80b6e4d6806679807fe679027f9664af7f8f6eb47f6de7717f0bcaa07ef646b87ede96aa7ea3ecc27e7c16927e50744f7de1e0b37dd476287d5109f17d02dd9b7c512cca7c1eee3a7bf5a4097bebfb5e7bcf57037bc9eff47b4f17267af949f97ab941ba7a85d1e37a74a95e7a640cda7a3c0cd47a29c2e879bad0e7790388cc78fcbb27
  | 7, 11 => 0x986ec6fd98626438983f192a9812139997df09b797c8e5b3971583949701f0a596f75bfb96ca63f496a3f34e96a29ead965e1c71964156e495f27fed95cfb36b9583ca159577c3e5950d55609350edad933d53809315db5592db42fe92a9857a9115f498910b26b990e962a490cc528d90b16332908a0cd7906c1d3a902db54c9010fc2a8fc7e6248f40361e8f0322378ee6b0a28eccc0c28e9dc50a8e95a76a8d79ec1f8d1464758d0505c08ce099228c9e536c8c8ce7e68c5a88e68c45bd688c32a5d08bf7e0df8babae038ac820828aab49968a6bf9928a444fb98a28b0a889a09f65898e32b48976929a895db6348906e48e88aeeafe8890c3658876ecbf
  | 7, 12 => 0xa57062d6a4f26d37a4dcd29da4998c22a485bf34a45b2434a4466b63a405e777a386afa1a360b7d0a33f9980a32caaa6a3204d04a318a1d4a2fa2faaa2c31652a2ba84fba2735b25a26708c6a2221931a1de8c01a1de1ec3a1dc2441a1d55f67a1c86e9ea181270fa0ff04eea0e2e2a59fe231b49f64701e9f25d4119f0938889ef14d789e561f909e48511d9e38bfc69dee32299d6ea0eb9d467fb49d3143529d2829629cc820cb9c9d023e9c5af4d49c5805e59c395c149c223ffa9bd5408f9bc61ad49bb5f0e79b891da29b5e11429a4d065b9a415cca9a3a80909a2164189a0e8eaa99fba19499ccbbfc99bb6cd6994721eb98fb2ee398d2922898aae84f
  | 7, 13 => 0xb388d7c6b38055ccb35342f9b2f6e630b2c9aac5b229b465b2211ee0b1bcbe73b19239e8b0cbfc68b0cadd84b0c5e3bdb0978fccb066cafcafcccb66afa641c8af3abee1af341158af038765aec28149ae7609c2ae6ecbb2adcfc4e9adbabcccad3b22b6ad151e7eacf5f316aca7e99cac75e027ac1f2e23abf7402aabf6549babe269b4aad49031aa9db08baa98f6b1aa638de2aa6055e9a9bcc1d5a9b8be52a9473fb0a93ddb13a91aa052a8c88c08a8baefcca86b26e8a8558b8fa8385a62a8143bbea7855057a7624ec1a73ab6dca73a7872a72b52eba71cd471a6d55f93a6d23fe5a6c8cf8aa6be4bada68aafb1a60decc0a6020892a5d7344ea5c841c3
  | 7, 14 => 0xbf997c7fbf57004ebf06554fbef3878bbeefc134bea38046bea3756dbe98dd1ebe535032be455178be0eba85bdf5c14cbdaf7198bd078476bc9c1792bc51abf1bc44a856bc37cfd0bc3511edbc29645cbc0efd9cbc07de1abbf9078cbbb41925bb10a233bac8c892baba09b4ba49024ab9a95f0bb96c1877b91362d5b9127b6eb8d105e4b8c0616fb8aa0e55b8a95c0bb8a334e5b8924500b86d4f0db856ecc9b7e5d99eb7e5449fb7bdd87db76d4b36b7614564b7431f6cb713f750b70202f1b6f5cfb7b6a6843ab6805442b67f25d2b594a0e0b5881dc2b57df353b546966db526c203b511c67bb4994de8b45d2a7eb41583edb3ed0e76b3c23862b391be5a
  | 7, 15 => 0xc9fd9282c9e49618c9a94d91c9a5e978c95b70ffc91d6c7bc8bdc5ebc85fca76c836ce1ec7dca5a6c7d2b10dc7b01438c76c2398c7163040c6f719adc6d3d34fc689236dc67de15ec64a2021c5ca82d9c5a1fadcc5955dcac57802acc56e78c2c55bcc56c53d3bcec53a0b19c5333de4c4f84c6cc4e6ecd8c4a884eac481f33dc413a21ac4045b33c3d3b0b0c3b673a9c3914056c3806a2dc33ca7c5c334ff6ac32e8d08c2c87effc25456e4c2310ae3c21d8ee0c1ed4205c1e95167c1e82bb4c1dd8b08c19b2b03c130d326c130435bc1065b16c0d6614dc0533ba0c0355850c03061c1c021e8aac0151dc7c00fd89cc0090ca4bfc304d7bfc2cf60bfaca056
  | 7, 16 => 0xd7dd70f3d7dca9b7d7d6624fd7d07c6ad782b7f3d7262b41d713fd92d6df148cd6433e3cd62bc2ecd61c7e10d55db243d525e02cd5215934d4661a5cd3cef3d4d3c76aebd3a0a3afd31e7778d2f559ecd2decdf2d227d0dfd1f3036fd1e6bb65d1727ef8d143eee4d10cfc2cd08aa771d0653eb8d0354d02d01a9810d00d9c13cfe3018acfe03210cf531ce7cf328514cf11b43bce865987ce767132ce618d3bce3e1cecce3c1774ce3b01e1ce299d6dce167d2ccdd5a6c3cd58f4f1ccef75c7ccd0a3cdccb9e8c8cca65d58cca16fe6cc72b7dfcc6cb95bcc43b551cc1125c1cbd25794cb2bf6b4cb20c785cae38dadcac5d9d8ca759632ca500f83ca0ebf73
  | 7, 17 => 0xe4684281e4107072e3418f9ee31b808ce313fe82e2bd1a7ae29b75c5e25e5f8de2558029e25361dee2358c6ae21e5bb5e21ac389e1ebb5c1e1e919b7e159561fe12eb717e0f9a729e0e63ca0e0a82078e046cba2e020d982e003a00ddfed313edfebd7ebdf55875cdf4725fcdf1c9502dedcd705deb791c9dea1f402de693edede650b96de4f8b32de2f0a1eddbce7addd5b1d16dd1e79d1dcfa8335dc9a57d7dc88bd26dc5a2452dc11afd1dbffd919dbf4e9d2dbef9039dbdd1e5fdbbc35d5db5eb4fbdb439f28db0d4fcdda77be57da477606d9eb3274d9e10c6dd9a5a933d96c5648d95092a7d911d691d8615116d8411102d81a2197d8160beed7eb936b
  | 7, 18 => 0xf0e84a99f09e59e9f076716df05b68bdf0466515efb63622eef1fd61ee9f2fcaee74e4eeee6fbd74ee6a6e1aee281129ee1d5a03ede5f475edde9266edb3a456ed57678ced3ec7dced323122ed1e0483ed0ed96aecfffb57ecfaf159ecf45b25eccdf227ecba5f34ecb85c84ecad8a08ec81e83bec6faf52ec6abebfebd63117ead1ea91eac7c14ceab666dfea8d4603ea7a8b37ea7409eeea700de8ea3b36c7e9be2e73e946a70fe8c20684e8c11443e8590490e82229dce80c8df8e7d124c9e7c858fde7bd644fe7a191c1e793db04e781d94ce714a3fce698d9d7e670267be64ad0f5e5f5dd18e5af496fe545ad22e4e56094e4d64d19e4d3d87ce4a6f8a6
  | 7, 19 => 0xfcb4572ffbe6f336fbdb921bfb91756afb485b27fb4212e4fab88f04fab598aafa763213f9ccf89af9ae0d82f99a9fd0f992a491f9632db3f95f3747f904ca64f8c26b80f8c03208f8754b92f8245201f824510cf81222f0f808e58ef7fb39cbf7d6bc27f7925f9ef678a2a8f66c9399f64bd6faf641b1f8f61890e0f616889ff60dbad2f5f73892f5bbc497f59e82f0f55c25fff54b818af51910f9f4e20ce4f4cca799f49190daf46997c9f4310ef5f3f86b51f3e85e65f3c5dea7f3c4d8d3f3c0e7e7f39f176bf3469893f30c5ff5f30a45edf2cc57fcf28ce93df26f05e5f26dd267f23ff936f22a4136f20d5143f209136ef1b2696ef1763d7bf1246e03
  | 7, 20 => 0xffff1c53ffe879b0ffc7c7e0ffac666fffa41e88ff7347a4ff1f078cff04f27ffef86276fea80b5dfe9cebe8fe786220fdfdb85afde460abfdd6409dfda1cce8fd76c08dfcfcc44bfcd65ab7
  | 8, 0 => 0x2b86ab602b82c1162a3002a72a2df25e29767f77282cd4472792c85a2649f7a9251458342459756a2448776323bbeb8023317c9722ef1fa62295353b209d3f9420640ac42013f7481f2e6b4f1f019f701de052241dd9d3ac1daff8c81d715cbb1d5335221b73b20c1b5222fe1b2d93c11a84e4be19bbc92a188ce57418472a3e17fa5679168aa1d416146e5d151c1d8c14464f3e1365597211a36a19117f857510e6e94c0eb7a5e40e793df60d18496c0ce130140c144c070bcdc8410bbdfb110b00fc6709d4320a08743952083a5173074730140746432405d40aa9048e9be00419bb5603ead5be03bd77c4032db16d02f0abea02e41be10254648e00e87db6
  | 8, 1 => 0x54a1f7225485769453dc483552ae6a3850d16f5950cabd514ff0798d4f8f778e4e2e8a344d7209674d5d3ce54d16b6164a3775da48d5ab8b486da4f448491b2c4846332c4820d57c47f4d63b47db016f47a6f9a9478c1c8246fa79ff45b7ac424561b8ea4489481043d1633f437ec68e432ff053425f2ac441cbf2d740a4db7140108e773fe011bb3fc10d1b3f7bcc053f6f3bfc3d739dd13d5afbe43bfafa423b0050263a83587a3a7958593a74ed063a5366c439d4951e392fcdfd38948af4383b2726375eeb7f370bea1936eebd8f359595c534b1063634871feb320dc10c31dd47043115336f2f16662e2e556bec2d3138ba2ce688d82c7270a62c064576
  | 8, 2 => 0x7c4941047bc249377ab941ba79bb382479606c73790417ae77aabff175baee1874c6474174b81c437415fbf573bd8ac473b2ed3b7192213d7112400670ba8e8f6fd1b8bc6ea6f1676cb5f6c46af912b26a9de1476937f48969167c386901ef8968fd90c1681bd21c6794da4f6764cc5166de8000663a3ff765602ca664b7f46263bebf1763b0c5166399af8262f3cb2a6226ff5060d3977e60a9e8376069e45f6034a2615fbc9cb25f8e45915f7a3fc15f6f3a435e4f28b75dd0b3515d92aea65d8d91c45d285faf5d18de3b5d0d2eb25ce9d39f5c9b13dc5c099a345b600a505a6b723f5a40727c5a258a4859aa3da55935cc645892feb0575d5f3b554c4e07
  | 8, 3 => 0xa27d0eeaa18262d4a15a5a56a0b3da36a0b02db9a05d83d2a024cf9d9f74d70d9f4c9b4d9eb21f6b9e38bfc69d914bd69ce6e84e9c96a1ba9b9bd1129a18b1df99028b6a9840216397cade5a96b0aa6396953ee5965df89c96463848949a14299158b15390cc528d908a0cd7906768508f398a538f0269148e3009248dc528b18d79ec1f8cb46a808c724dcc8c660fa48b46b88b8a4c0e6f89c516a28900634588436add87cc1e6387217e1485e2a16d8560cba684f8c50f84d153478466218a82b4482a828abfd28267cffd81a612638114682b809f3ad6804c5aa37fbb106e7f3479cf7f0040ef7ee503647e798a957dce62717d7ee0797d43eb207ce87492
  | 8, 4 => 0xc5c94473c4f21481c4cc9260c4573e7ec40cc5e0c3ac9e2fc31dcb29c2cd7433c28f2ed8c26dc188c1d2ca17c19b2b03c03061c1bf4a0935bef2f018beb30845bd9a7622bd8fbf92bd677566bc951576bb70237fbb2ed8d7ba59828cb9e66ee7b9127b6eb8ee932ab8d56787b7d8c7e1b74461d5b72b7cfbb6e29f9bb65f2d36b57df353b542dd97b4da7167b42c17e7b39e5a20b38f9d3cb25df19fb249320fb1c5136bb119547cb0a11c10b048aadfb02fc370aff69d0caf01d779ad654d41ad29947ead1c2467acf8079cab295580a8c88c08a85f0cc9a840e5b1a6a63e66a631ece7a623721aa5cf2b97a5a19c53a4a6f237a4980c50a41ffa6aa2d5ce1c
  | 8, 5 => 0xf904ca64f6ac8fc7f678a2a8f6642105f615faa1f48a1354f3f1549ff37d2702f209136ef1ca4bd1f0c4d02ef0a6189ff09c931ef05b68bdee75cb34edd6a083ed32607aeb8cf794ea849342e9a74482e8c20684e84bfcf3e7d23e51e649d77ce60a1520e3dfa8a3e3d8eaa9e3cb6756e2ae9235e2a34b34e27ba15be1f4a98ee0e63ca0e0c81507dde57a71dc1ec7f8dc01c559dbd7bb68da9e41b8da2ac12ed890fd71d83a6b14d7570834d6fe3960d6e11357d5c899ebd54d1745d2fb19d7d247a5cbd227d0dfd1e411f9d08d2951d05e714acf42a826cd152cf2cc888911cbec4a2acaf033bbcad21e93ca050c3ac9e8970cc9420fd4c8478375c83842ef
  | 8, 6 => 0xfe6c4d51fe264b1efcc79f3cfc9bfcf9fbd52950fbccf520fb6d237dfa9cb574fa6a76e4fa378408
  | 9, 0 => 0xfc19eb1bf261849fe76204e2e6675ac6e5e062f9e1e5382cd0f9f2e2c6b92d9ec2d4d0bac17b78fdb77b56a7b686afd0b2d2a895a98d55bea17d05419c2bdace91b0e21c8f3271f6894c85118591cbce82654400812fa48b6d0235a364559dca56dc861b4d8e30d04cc164f63fe6b3ad246efac40617a70d00b358a7
  | 10, 0 => 0xeb4dbe4d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ffffffff00000000ffccccccffddccccf000f000f050f050ffffffff0f0f0f0fffccccccffcfccccff00ff00ff0fff0faaaaaaaaaaaaaaaa
  | 0, 1 => 0xaaaaaaaaa5a5a5a5f0f0f0f00f0f0f0fffff0000ffff0000f00ff00ff00ff00f00000000ffffffffcccccccccccccccca5a5a5a5a5a5a5a50000ffff0000ffff
  | 0, 2 => 0x5555555555555555ff00ff00ff55ff55aaaaaaaa5555555500ff00ff00aa00aa00000000f0f0f0f0ffffffff00000f0fffccccccffccccccf0f0f0f0f0f0f0f0
  | 0, 3 => 0xf0f0f0f0f0f0f0fff00ff00f00ff00f000000000f0f0f0ffafafafa0f0f0f0fff000000ff0f0000ff00ff0fff0fff0fff00ff0fff00ff0ff0f00f0ff0f00f0f
  | 0, 4 => 0xff00ff00f050f05000ff00ff00ff00ff00ff00ff00f000f0ff000000ff550000ff00f000ff00f000ff0000ffff0000ffff00ff00f000f000aaaa5555aaaa5555
  | 0, 5 => 0xfffffffff0f0f0f0ffaaffaaff55ff55ff00ff0000ff00ffffffffff0f000f00ffffffff0a0a0a0aaaaaaaaaafafafafffffffffaaaaaaaaeeeeeeeecececece
  | 0, 6 => 0xfffff0f0f0f0f0f000000f0f00000f0f0f000f000f0f0f0f0000000000ff00fffff0fff000000000ff00ff55ff00ff55f0f00000f0f00000fff0fff00f0f0f0f
  | 0, 7 => 0xf000f000f000f000ffffff00ff00ff00fffff0f0fffff0f00000000055555555ff0aff0aff0aff0afffffff0fffffff0ff000000ff000000f0f0f000f0f0f000
  | 0, 8 => 0xafafafafafafafafaaaaaaaa0a0a0a0affffaa00aa00aa00ffaaffaaffaaffaafffffff000000000ffaaffaaff0aff0aff00ff0000000000ff00ff00fff0fff0
  | 0, 9 => 0xff00ff0fff0fff00ff00ff00fa00faffffffffff00ff00ffffaaaaffffaaaaaaaa0a0aaaaa0a0afffffffff000f000afafafaf0f0f0f0f00000000f5f5f5f5
  | 0, 10 => 0xf0fff0fff0faf0fa00ff00f000ff00f0fafafafafafafafaaaaaaaaaa0a0a0a0ffff00f0ffff00f0ff00ff00fa00fa00ff00aa00ff00aa0000000000000f000f
  | 0, 11 => 0xff0fff0f0f0f0f0f00000f0f0f0f0f0f5555555500000000ffffffffffaaffaafffffffffff0fff0ff0fff0f0000000000ff00aa00ff00aaff0f0000ff0f0000
  | 0, 12 => 0xf0ffff00f0fffff0f0f0f000000000ff00ff00ff05ff05fffffafafffffafafafa0000fafa0000fffff0f000000000a0a0a0a0a0a0a0a0ffffffff05050505
  | 0, 13 => 0xfffffffffafafafaf0f0f0f0f000f00000000000fffff0f0fffffafa00000000ffffffffffff0000ffff000000000000afafafafaaaaaaaaaa00aa00aa00aa00
  | 0, 14 => 0xf0fff0f0f0fff0f000f000f000f000f0eeeececeeeeececeff00ff00ff0aff0affffffff0000000fff00fa00ff00fa00ff0fff0fff0fff0fff00ff00af00af00
  | 0, 15 => 0xffffffff000f000fffffaaaaff00aa00ff00ff05ff00ff05aaaa0000aaaa00000000555500005555fff0fff0fff0fff00000ff0f0000ff0f00ff00f000f000f0
  | 1, 0 => 0xff00af00ff00af00ff00ff00ff00f000ffff0000ff0f000000ff0fff00ff0fff000f000f000f000fff00aa00aa00aa00ff00ff00aa00aa00ff00ff000f000f00
  | 1, 1 => 0xf0f0f0f0a0a0a0a0aaaaaaaa00000000ff00ff00ff50ff50ffaf0000ffaf00000000000005050505ffff0a0affff0a0affffceceffffcececececececececece
  | 1, 2 => 0xffffffffa0a0a0a05f5f5f5f0f0f0f0f00ff0fff0fff0fffffff0000afaf0000ff00f000f000f000ffaaaaaaffaaaaaafffcfcfcfffcfcfcf0c0c0c0f0c0c0c0
  | 1, 3 => 0xffff0f0fffff0f0f0f0f00000f0f0000ffff0000ffff0a0af0fff0fff0f0f0f00f0f0f0f00000000ffffaaaaaaaaaaaacccccccccececece000000000a0a0a0a
  | 1, 4 => 0xffff00ffffff00f0ff00ff00ff00fa00ff00ff50ff00ff500a0a0a0affffffffffffffffaa00aa00f0f0a0a0f0f0a0a0ff00ff00ff00aa00ffff0000ffff5050
  | 1, 5 => 0xa0a0a0a0f0f0f0fffff0f0f0f0f0f0f00ff00ff00ff00f00f0f0f0f0f000f00050505050505050500ff00ff00000000000000ff000000ffffff00ffffff0000
  | 1, 6 => 0xff0fff0fff00ff00ccccccccccfcccfcff00ff00ff00ff0fff00ff00ff5fff5faaaaaaaafafafafa00000000a0a0a0a00000f5f50000f5f5000f000f0f0f0f0f
  | 1, 7 => 0x333333003333330a0a0a0a0a0a0a0a000000000f000f00ff00ff00ff00ff550f0f0a0a0f0f0a0a0f000f00ffffffff0fff0fff0f0f0f0ffafafafa00000000
  | 1, 8 => 0xaaaaa0a0aaaaa0a03131313131313131ffffffffafafafaf00000000f000f000fffffff0fff0fff0ffffaaaaffff0a0a0f0f0f0f0a0a0a0afff00000fff00000
  | 1, 9 => 0xffffffff0000050500000000fff0fff000000000f0fff0ff0a0affff0a0affff0f000f000f000f001111333311113333ff00ff5fff00ff5fff00fa00fa00fa00
  | 1, 10 => 0xccccccccdcdcdcdcffffffff00f000f000ff00ff00ff0ffffff0fff0f0f0f0f000ff000000ff0000aaaaa0a0a0a0a0a0fffffafafafafafa00000000fffffff0
  | 1, 11 => 0xff00aa00aa00aa00000000fafafafa00ff00ff00ff00aaffff00f0ffff0000afafafaf0000000000000000fffffafa00ff00fa00ff00faffffff00ffffff00
  | 1, 12 => 0xffffa0a0ffffa0a00000ff000000ff000000000000005555ffff0000ffff00f0fffffcfcfffffcfcff00ff55ff55ff55ffffffffff0fff0fffff00ffffff00aa
  | 1, 13 => 0xffffaa00ffffaa00fafafafaf0f0f0f0eeeeeeeeccccccccfafafa00fafafa000000f0f00000f0f0fffff000fffff0000f0f0f000f0f0f00aaafaaafaaafaaaf
  | 1, 14 => 0xf0f0fff0f0f0fff055555555505050505050505050505050050f050f050f050fffff0f00ffff0f00ffffffffffff0f0ffaf0faf0faf0faf0ff00fff0ff00fff0
  | 1, 15 => 0xfffffffffffff0f0000000ff00ff00ff05050f0f05050f0f0000fff00000fff0af0faf0faf0faf0fffaaffaaff00ff00fffafffafffafffa00000fff00000fff
  | 2, 0 => 0xfafafafafa00fa00afaf0f0fafaf0f0f0000fafa0000fafafff0f0f0fff0f0f0fffff0f0fffff000ffffff00aaaaaa00ffffffff50505050fffffffffffffff0
  | 2, 1 => 0xfff0ff00fff0ff00f0f0f0f0f0fff0ff050505050f0f0f0ffffff0f0aaaaa0a0fffffffff0f0a0a0fffffffffffafffaff000f00ff000f00f0f0f0f0f0f0f000
  | 2, 2 => 0xfffffffffffffafaaaaafafaaaaafafafff0fff0ff00ff005555000055550000fafafafafaaafaaafafaaaaafafaaaaaf0f0f0a0f0f0f0a0ffffff00f0f0f000
  | 2, 3 => 0xffffffffffffaa0000f0000000f00000ffffffffffffff0000000000aaaaaaaa00005f5f00005f5fffff5050ffff50500000000000000f0ffff0aaa0fff0aaa0
  | 2, 4 => 0xffff0000ffff0f0ffffffaf0fffffaf0fffafffaffaaffaa5555505055555050aaaaaaffaaaaaaffffffaaaaf0f0a0a0000f0f0f000f0f0ffff0fff0aaa0aaa0
  | 2, 5 => 0xfffffffff0f0f000fafafafaaaaaaaaaffffffffffffa0a0ffffffaaffffffaaeeeecccceeeeccccfffff000f000f00005055555050555550f0f0f0f0fff0fff
  | 2, 6 => 0xf0f0f0fff0f0f0ffffffffff000000ffff0f0f0fff0f0f0ffffffffffaf0faf0ffffafafffffafaf0505050555555555fffffffafffffffa0f0f5f5f0f0f5f5f
  | 2, 7 => 0xffafffafffafffafffff0000ffff55550000f0000000f000f5f5f5f5f0f0f0f0f0f0f0f0fafafafaffffaaaaffffa0a0ffffff0fffffff0f000000005f5f5f5f
  | 2, 8 => 0xffff0505ffff0505faf0faf0aa00aa00fffaffaafffaffaa0000aaaa0000aaaa0000005500000055ffffffffffffaaaa0000050500000505aaaaaaaaaaffaaff
  | 2, 9 => 0xffff0000ffff00ff0000000000f000f00000000f0000000f000000000fff0fff000f00ff000f00ff00f000f000000000fff0fff0ffa0ffa00f0f0fff0f0f0fff
  | 2, 10 => 0xfafaf0f0fafaf0f0ffffff00fffff00000000000ff00ff00fffff0f0ffffa0a0f0f0f000f000f000f0f0a0a0a0a0a0a0f0f0f5f5f0f0f5f5faf0aa00faf0aa00
  | 2, 11 => 0xf0f0f0f0a000a000ff0fff00ff0fff000000000000550055ffffaaaaffff000000050005000500055050000050500000f0f0a000f0f0a000fffff0f0ff00f000
  | 2, 12 => 0xfefefcfcfefefcfcf0f0f0f0f5f5f5f500000000000000ff0000505000005050000000f0000000f0ffffa0a0a0a0a0a00000555555555555f0f0f0f0fff0fff0
  | 2, 13 => 0xffff000fffff000faaaaafafaaaaafafafafaaaaafafaaaa000f000f00ff00ffffffffffffffffaa000055ff000055ff0000000055ff55ff0f0f0f0f5f5f5f5f
  | 2, 14 => 0x50505050f5f5f0f0f5f5f0f0fafafaaafafafaaaffffffff00005555fff0ffa0fff0ffa0ffffffaaffaaffaaaaaaaaaaaaaaa0a0fffffffffffff000
  | 2, 15 => 0xf0f0fafaf0f0fafaafaf0000afaf0000f0f0f0f0f0a0f0a0ff05ff05ff05ff055050505000000000f0f0f0f0f0f0a0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18080e00403014080040180802004
  | 5, 0, 0 => 0x30343c0a00281804010007541a070e02800a030386c1400506804140009a80c1a1a0500140c190c02800a0d038381417506858200a0aa83414000a04d424110384000a0d03828120b5030340e0a07a834020e0500141a0c0500016a060382812085
  | 5, 0, 1 => 0x158340e0a1528a4060d038a140c0d1382800a0d070280026501834140012a8184804050014060d008282ea0306858140050901c300a0028180e180505d40c230c02800a0611028001f506858141709a834420e0500140c020084000a0603828401f5
  | 5, 0, 2 => 0x30601400132818180a00021424231882800a0d050004a1350304432100028346007050014060d0500028a0d0b02800135030142c100028bc0c0200801406010d82800a0d17040141550681c14150fa8345a0a0007d4580d0082800a030082800085
  | 5, 0, 3 => 0xc1a010500140c320802840a060101c001d5
  | 6, 0, 0 => 0x3034803f050018063e0681c14006030f40e180500181a07080282a3c6018181a3b0500181a0705000263460301c620a0b8d980c3a1c8e014006018dc1a070500180c0d19040140060300414000407580c231882800366018180e0a0b82180c0d050006a266068280026098d185e0d1981c14176
  | 6, 0, 1 => 0x31300e0a2587d8940d0382800136030340e0a248018060d03828540060681c14000f92180c0d038288e4661781814001282180c4506910200a6080282e260402d8860d08028002660901c620a000d98060606908140060690414000f8d18240d03828001f60688414000f82d8580d03828001f6
  | 6, 0, 2 => 0x3034ae0a0005181a0705000261d603034200a0015980c072a828a80862984014001302d81a3b08028000b617834a40a0002d81a51050003e0b606864200a0002d80c010d828001d603034420a0014185e0d050009e0b603034200a0013989a0d038282e1360684014000a02d80c010802800086
  | 6, 0, 3 => 0x6884200a0b82d80c640398c14616310340e550518585e600681c140060903446100500180c010d8401400603034be070500180c0d038282e5e6018340e0a0b9758b80d03828001362d834663f050018060d2d01c140062981c200a0002d85e0d038282e1360303414000f9658b007050003e0b6
  | 6, 0, 4 => 0x360340e55051858d66a038282e1f62680c1a0a0009981a0105000161d62d8340e0a0004d852030681c14176018340e0a0b82d806060680414006018340e0a3480180c3d0c8c414006310348810051a18560d03828001f60301c14000f99d81a07330282e1d6178181a65050018240d0384014176
  | 6, 0, 5 => 0x1780c1a0a000998c40d050003e2661783414001282d80c0d3b82800766030340e750007d80c3d0881c001f6178181a740500189a030681c14006018181a44051a18e60d0384014006031c8200a0002180c0d089c4001f603034e00a0007d8de0d03828001362d834826e0500181a07050003e6d6
  | 6, 0, 6 => 0x1480c1a810500189a0306a0014006179fc1a07050018c40d39040140060681caa0a2a02d80c7e06910200a603034fa100500180c3208028f87b601834020a000758860d3d0fc14006359a8f43f0500181a0108028000b60301c14170407580c0708060140060301c14000f9e580c370682800786
  | 6, 0, 7 => 0x340e100505545e0606a1814176360340e0a0007d8000d16840140050688c200a001b580c191c84014006030350c0a00075800060683014005031306410051f180c0d0d028005e6018190a070500180c10050010808601834d40a000998520d038401415603034180a0020d80c0d41028001f6
  | 6, 0, 8 => 0x31034200a002118c40d080282e266032300e0a0007d82407080280008603034420a0022d806064501c1400603034420a0b87585807080280008636034e4100500180c0d0c84014006032240e880007d80c58050003e266030350e0a0007d85e0606828004f60183402100500181a07080282e6d6
  | 6, 0, 9 => 0x69c8200a0002d80c0d03828009660681c1417098f180c110384000366030dc1a0a0025585e0d1082800136178340e0e05001806064a01c14006030f48831051a180c0d49828001f61480c0e0a0002180c0d491c4141f6030352207480018de0d03a3c148e6030351a100500180c530384014006
  | 6, 0, 10 => 0x6884cc0a0007581a070505c161d60183414004d89980c0d00828001d601a681a070500185e060681d32006360340e100505d806060681c1417636034461005001806060688c140060304014002c82185e060685814006030340e0a152619140708028000b6018181a0a0b89992e030681c14006
  | 6, 0, 11 => 0x30f4e431050018560708028000860684014004202d81a16080282e0b60301c200a101ed80c0d22028d01d6031600e100505d80c9f038282e9e6032740e0a0007585e0d1099814176018b01a070500180c32080282e08603035380a00095800060681c140950691014680584d85e060680414176
  | 6, 0, 12 => 0x5180c1a07050018b60d1099814006030841400040758060606a041400603034a40a0007d81a2d080280034603034e2210500180c0d050003e4f60301d10000f82180c4c0384014206031900ea2051f18060d038282e1d603035260a0017980c0d50828001f60303402100500180ca00384014006
  | 6, 0, 13 => 0x684014002c82d80c0d0b028001f6018ac1a070500180606050004c08617834660a0009980c530802800566178348866051a18060d03828005e6178181a320500181a07050003ea46030f4620a0021180c3d188282e266178340266050018de0d1099814006018340e0a000f185e06108282e086
  | 6, 0, 14 => 0x30e414000faa585e0600828000860329c0e100500181a0a0b89816136018181a70050018de061082800086032a014000f89980c3a118c414006090f40e310500180c3f05001060862d818420a0002180ca70802800266178181aa60500180c31050004c3662680c1a440500180c0d5284014006
  | 6, 0, 15 => 0x303414000f8958060d0382800aa62683414001304d85e06068280056617834663f0500180c3b050003e086030341417130758060d0382800ac6148340e0a0b84d80c19050003e08603034200c0500180c0d0382812ab603034420a0020d8060d050004caa6178181a0a0013980ca803828001f6
  | 6, 1, 0 => 0x1783414001304d8580d03828001d6018181a210500181a16080291c3c60681d10000f82d8060705000101d6032b81a070505d80c0d038101400603034880a3404d80c0d0802800ad6030340e0a0b87585e060688c141760329c200a0009580c0d0b0101400617818880a3402180c0d11828001d6
  | 6, 1, 1 => 0x901c7210050018060d03828005d603034420a2380180c07050003eb16030340e0a2a22d80c0d03a208e1f6359a88810051a180c7a108280008603034e20a002c180c0d050004c5e617834420a0b82d80c0d0b04014176068841400058758d66a0395414616030340e0a0babd85e060086c14006
  | 6, 1, 2 => 0x183414001302d80c0d038416c00603035020a0007585e0d330282e26601818b007050018240d0384014006030356a100500180c0d5a040140060699814001307580c0d19028001f636034a2100500181a07052cc16b26178181a074400180606069441400614835020a0004d8240d0802800266
  | 6, 1, 3 => 0x178340eb80505d85e0d00828000b6030401400278218de0d10828000b60681d700a000758060d5b81c140061480c1a070500180c3706a4c14176030340e100502581a3f05001060b6359a814000f8998b60d10828000b603034f40c0500180c0d080282e2561480c1a0a000998060d10828001d6
  | 6, 1, 4 => 0x30340e0a002e581a3b050003e0b6158340e0a0007580c0a00098101d603034020a002f580c370691014686148340e0a2307d80c0d5e040140060327c0e0a002ed81a07050003eba603148200a0002180c0705185560860303414005c89981a160819814006038282e1f0402d8860d03828001f6
  | 6, 1, 5 => 0x178181a0a0005180c07051f03e7b60304014001319d80c3d600fc140060303464100505d8f43f05000100b60303414171304d92e0d038280013603034420a002ad80c0d118282e1f60311014680f82185e0d22028d00b6030f40e10002fd85e060505c4c0860303414000f95980c070511d7c086
  | 6, 1, 6 => 0x30e9803f0500185e062981c140060330c1a930500180c0d38a0014006068401400131b580cc203828001f6359a8200a0b89981a7a10828000b6018340e0a0030580c1608028000860303434100500185e062982800266178181a3b0500185e06068641400606840cc0a0009585e030680414006
  | 6, 1, 7 => 0x3034200a0b95980c64038c414c76148342c100523980c10050004c796378340eb80518580c0d10828001d6000340e0e0500140c070d828001d60303422710800180c070c02800366218340e100505d80c0d038018c1f6378340e660515198a060681c1446606900140005b118860d1184014006
  | 6, 1, 8 => 0x6948200a0002d81a0705185560b60681c1400098f180c7105001960860680414000f82d80c0d28828001d60303402210500181a10050009e0b60681c14b33082d80c0d0382966b26518340e0a0004d80c070802800796030340e006507d80c0d6484014006030dc1ac80500180c10050004a086
  | 6, 1, 9 => 0x308c14000f82180c0d038a0001f60691014680f82d80c0a0b87c4c086678340e100500185e0d0505c4c0b6178340e0a003398060d03828003460681c14475f02d81a0a00098161d60681c14000fb3580c37068282e2660301c14000fb318d80d0802800266018181a0a000998de0603828a8086
  | 6, 1, 10 => 0x6858200a0002d85e0d10ae0140060314c14000f89980c1918828003661601c14000f82185e064e81c1400603034e80a00075894030681c1400603034320a0007d80c0d328401400626834880a0004d80c0d050003e146030c8200a0002180c580802800266178181a010500180c9f050013c266
  | 6, 1, 11 => 0x1780c1a070505d80c0d6a1c414006310340e0a0b87d80c530802800d36018340e0a0007580cd10681c14d2631034460a0007d80c0d43028001f6033441a930500180c5303828001f603034840a0007d80c0d491c4200a60681c200a003418060d050004c1d60901c14000f82189a030681c14176
  | 6, 1, 12 => 0x148340e0a5984d80c0d03841ae006018340207050019ac0d0802800aa6178194e0a0009980c0d2002800c460308c200a0b82180c220802800a964501c14000f82d80c712c02800cb60320414000f82181a10050004a0b60304014002b02180c0d108282e1f6178181a0a003558b8030681c14006
  | 6, 1, 13 => 0x1781914070500180c37068681400603035380a001d98b6030681c14006033604410050018de0d03828a80b6178181a720500180c0d0c84014176178194e070500180c0d29028001d6069c414006582d89a0d168401400603084aa0a0002180c0d050009e1d631034f43f050018060d3501c14176
  | 6, 1, 14 => 0x3034020a0007d80c0d03829666160301c20880002185e0653828002560681c1c0a0007581a23050003e0b63103446100505d81a070802800da60305848100500185607050003e0860903432100500181a0a0b87c4c0b63780c1a07050018c40d080280056603034200a0036580c58038282e1f6
  | 6, 1, 15 => 0x180e100508141a103302800146032b81a0a0009985e0606828008462680c0e0a0002180c0d050004c1d6069007e0a0002d80c0d038292c1761480c1a070511980c0d03828a8ab603370200a000998d60628828001f6018340e0a6d80185e060682800ad6068c8200a0002d8520d050004c136
  | 6, 2, 0 => 0x684014002b02d80c0d050004a1d60308414000f82185e120681c14006178181ab50500180c0d0b040140060181984070500180e5505184100b6178b01a07050018060d038282e9b61780c0e0a0002185e0d291981400603034020a0b87581a07080381400617834cc0a0013d80c0d03a64001d6
  | 6, 2, 1 => 0x180e180500145e06050009e08603034420a1500180c10050002808606884aa0a0002d80c0d008401417603034200a0037d85e0d0382800de6018181a074400180c0d0802800dd60688c200a0b82d80c8503828001f6178181a0a0b89588810051a0100b626835000a0007d81a81050003e0b6
  | 6, 2, 2 => 0x319046310500185e06068280059603035c4100500181a0133028001d61780c1a210500180c8a03828001f603034200a000959c20606a0014006030340e550502580ce0080280014603034023f0500180c3b080280008603034e40a0007d85e0629028000860314414000f82180c190802800086
  | 6, 2, 3 => 0x33900e100500180003068041400517834cc0a0009580ce30881c2000603084200a0b8218c40d0c84014006030340e000fafd80c9403828001f6030f446310505d89a0d2002800136030f4620a0015981a0708220000b603034200a001e1800061104014005050003e260402d85e0d5c02800266
  | 6, 2, 4 => 0x1a07052383e3c6018181a071400180c0d050003e846068cc0e0a0007585e2b0681c140060680420660500180c0d0384110476
  | 7, 0, 0 => 0x358181a0a0007c4ce2f4b8181a0705001c0c0d03828001f74b8000c0d1904014006030340e10053a000e5b0681c200a0002dc5e06738340e0a0038180e0a0007c10e67000181a0a0009826c62069e80e1005001c0c0d0388414000fb8000c0d11828001f603034d4072a828c2e06069c4200a0020dc0c0d03840140072b9340c0d050003e267
  | 7, 0, 1 => 0x31300e10188282ee060681ddc0a0007dc0c0d3d0fc140005b8181a07083b4001f7030340e100505d3ce060681dd81005001c5e0d2201ccc0a0039bc1a0708028000b7030f40e1005001d6e064f8340e100505dc0c3a0684014001338180e23080280008703034a2105102800e2f03084200a00021c5e06750340e0a0038181a6a2204014687
  | 7, 0, 2 => 0x178181a073702800e0303034f40705001c0c7103828001f0438181a07188282e1f7030f40e3105000c2e03030340e0a0b87dc0c0d0c81c200a0038181a7a1f82800837030f42031050004ce00359a8200a0009980c3a0681c200a0039301a5108028000b7018181a07050017ce06618340e1005001c5e0606828001f133800580d03828001f6
  | 7, 0, 3 => 0x3034aa0a0007c4ce060681c200a59801c5e2903034420a00380c0c0d0382800137000181a070512400c0626034200a00165c9a062603488100538187a9f03828001f7030340e550518410e0606bc00e1005001c5e060681c14000fb8181a10050004c3470681c14000b87c16e060681c208f0505dcd6067781c200a0038181a100500156267
  | 7, 0, 4 => 0x30340e553702800e2f03035a82105001c520d0399814000fb8187a0d03a881400703034d40a0007c4ce620681c200a001a1c060d03828001f4db8181a07080280034703034f4071c02800e060681c200a002adc0c0d2204014680438340e0a0007c4c0b7148181a81050003ee000303422070007d80007080282e0805b0340e1051028000b7
  | 7, 0, 5 => 0x181a81050003ec0003034200a0015980c0d3d0c47e0a003819b007080282e087033cc1a07050003eef2018181a0705001c0c640681c14000fb834f410050004c0b7628181a07050003ee0d2001c200a0002dc0c0d0395414000fb81874d81c84014007030340e0a2385c3ee0603bc4200a00021c00060395414610431881a071184014007
  | 7, 0, 6 => 0x31901a720802800e060681c200a003e1c0c0d03954c60a30b8340e0a0018416137178181a070505c3ae0d0802800260584dc0c070802800083db8180ef70802800087030340e0a0004d64e0606910e21005001c0c0d0384014177b38340e10050017c0b7000188810051a010c2f031100e0a00021c5e060681c14007ab8181a070802800f47
  | 7, 0, 7 => 0x30340e55051843ee060681c14fb0007dc0c3d0681c14170fb834200a00098ec0b703035f410050003ee2f518181a0705001c06060681c14003438000c0708028f87b6358181a100505c4ce067c81c200a00021c0c0d2201c140009b8189810050004c087030f41a23050003ee060681c200a30aadc1a07080282e1f05b8bc0c0d03828008b7
  | 7, 0, 8 => 0x30340e0a001503ae2f03034200a0b899c0c0d408411e0a0038340e3f050003e0b7030340e1005001fae2f030340e0a000f1c0c0d0384014007e38005e0606944140060301c200a0031c10e060681c140030875c0c0d050003e260439301a4403840140b7030340e100511d7ce0003034be070500180c0d0802800260eb8a41a070802800137
  | 7, 0, 9 => 0x30340e1005001fce001783414001302d9b00d03828001f05b834f4101f828000b7148180e0a0007c10e0d0384014177a82dc9a0d2084014001a39acd4440384014007030340e10050003ae6f03034a41005001c5e060688c200a0038000c3706828002660681c200a001d816e0606910200a3407dc0c0d0081c14000eb81caa1005000100b7
  | 7, 0, 10 => 0x4b8181a07050003ee0603828001f043adc0ce70681c14000fbc040c0d0384014007178181a070500152e5b030340e0a00075e002f030340e0a003bfc0c0d03828001f7033bc0e100500010e061e834f43f05001c0c7e0681c200a0038181a07050003e367032b81a070802800e2f03034140013095c002b0681c14000fb0000c0a0007c4c086
  | 7, 0, 11 => 0x268bc0c0d2202800e061e9e80e3105001c1a07080282e0b1e38193e070802800087031c4b007050003ee0632034461005001cde060681c14000eb819d40d03828001f70681c46100500016e2f06884200a0002dc5e066c03414001338a41a070819814177030340e5508029eae06069a8200a0b899c5e060681c140012b96c5e060681c14177
  | 7, 0, 12 => 0x134060d0382800c5b03034200a00099c0d020681c200a0038181a0731828001f7030340e0a5980026e2f030f41a2105001c0c9f0384014001b3818c80d0384014177178340e66050003ae6f178181a070505dc0c0d03954cc0a30b9341a103302800267030340e0a0b87d56e06068040e1005001cc40d03840140063bb840c0d0384014007
  | 7, 0, 13 => 0x30340e100541800e0603840140004415c000606a480e0a0fb034e207050003e0b7030346610050004ce0606c100e0a0007dc060603828001f0438181a440819814687000181a070800194c06818340e1005001c0c370681c1400693818740d3d0fc14007033441a070802800e0606828001f4d899c0c3d0684014002b3819340d03828001f7
  | 7, 0, 14 => 0x850bc0c0d0382800e2f06840cc0a00099c00290681c148e0fb0181a0784828001f7030340e108402800e5b030340e1005001c0c0d2884014003db83480070500016137030340f070802800e6f03034200a00099c58060681c14000fb8180e1047828000871d10c1a070802800e060681caab805185c0c0d039b814000fb8187a0d1184014177
  | 7, 0, 15 => 0x30dc1a440382800e06038288e000f821c0d0c0681c200a003834f40705000161370681de2100500016e000681caa0a3082d80c8a0384014000fb8bc0c0d4084014007000bc060d0382800c6f030340e1005001e16060681c200a0038bc1a073302800547001881a07050003ec03031301a0705001c0c0d080282e260438bc1a073302800617
  | 7, 1, 0 => 0x348810051a016c2f069100e0a0002dc5e06069c40e0a0038187a07118c414007030340e0a003d43ee00030401417130219fe060688c200a0038a40c0d08028001470303420a2050004ce061e81c620a001a1db00d03840141705b8186e0d4984014007148180e100505c10e060688c200a000d9c00060688414000fb0181a07050003a987
  | 7, 1, 1 => 0x301c42100500010e06069e80e0a00075c00061184014000433fc0c0d038401417703034e2100500196e060699814000f899cb62f0681ccc0a0038bc0c0705000101d726818200a0009810e290681c208f05239c1a0708028007b05b8181ac003828001f71483502103302800e060681c200a00435c0c0d0384014171b38188807050003e087
  | 7, 1, 2 => 0x378bc1a073302800e0003034200a00051946060681c14000fb9bc0c0d03840145470000c1a6a0382800c2f03034f4070505dc0c0d03841440a003835f20708028000b726034200a0009816e06038401417043adc0c0d8784014001338181a0787040140070303466101f82800e0629834200a00099c0e10050003e0805b80c0c0d0382800467
  | 7, 1, 3 => 0xbc0c0d2902800c060681c14000f8f1c0c0d2001c200a0038181a078984014007000181a51050003ec000303432100500181a070802800c705b818a60d0384014007030340f12050003ee00178181a0a0013d8240d0384014001b38181a070844414007018193e0d0382800e06069600e0a0007dc0d100681c200a0038187a07050003e087
  | 7, 1, 4 => 0x18b007050003ec06069100e10051edc0c0d1184014000fb8181a075c028001f7178180e0a0015010e0606c540e0a0007dc5e4a03034420a003819340d03840141770330c6e0d0382800e060681cc6100505dc5e060382800610438bc0c10050004c08703034200a0b87c4ce000314c200a0009980c0d0382801140fb96c9a0d2084014007
  | 7, 1, 5 => 0x778340e100500016e003103446100500180c0d8c01c200a0038181a07080282e9b78b8181a070802800e6b0339c0e1005001c0c070802a2c000438000c5303840140060003414000f89816c070802800170402dc0c0d03828006109b8181a07081b81417703034200a0009826e290681c14000f82dc1a0705000d00b09b8189851080c414007
  | 7, 1, 6 => 0x1e9881a07050003ee2f148181a0a00099c5e060688414000eb81a340d0384014007158181a07050003ee5b178180e0a00021c580d0384014000fb8181a0705000d01d7001881a07080282ec0003035380a0009980e10050004c0805b8181a070802801197030361e101f82800e2903204200a00021c0c0d03828001f54b818aa10050004c087
  | 7, 1, 7 => 0x30340e100500242e0606c800e1005001c000640840140004347c0c0d0384014007031900e100500010e6f178180e0a00021c0c0d0802800268f3c740c0d03828001f70681c14000f82e38e060681c200a0046dc0c0d03a0014000fb9acd4070802800617268181a44050003ee9f0681c200a0002dc0c0d0384014005db819b00d050003e267
  | 7, 1, 8 => 0x30f446100500010e06068440e100007dc52030681c14000fb96c1a330384014007030340e100500248e2f030340e0a0020dc060d03828001f05b8181a070802a460070303420660505c4ce970681c206605001c0c3d038c4140063b81a440d038401400717834f4073302800e060681c200a24801c0c0d6001c200a0bbbc80c0d0384014007
  | 7, 1, 9 => 0x30340f12080282ee06950340e1005001c0c0d03840140094b8180e5508028c2087030f40e100505c10e0606828001f132a9c9a03030340e0a0038181a070802801287000181a01050003ac5b03034f43f05001c0c0d03828001f73381a4e0d03828001d70000c0c0d038282ec06930340e1005001c1a070823c140005b8181b250384014007
  | 7, 1, 10 => 0x681c14470007c16e2f148181a0705151c0c0d03828001f553800060d03828009b60303488100500068e06069c414000f899c0c4c2201c20310538187a0d0c84014007030350210050003ee2f034b01a0705001c0e101f828000805b8181a07080282e3c7030340e0a0007d58e06069e8663f05001c00060681e56000fb0340e100500016ce7
  | 7, 1, 11 => 0xbc0c0d050004ac06038401400040d9e5e060681c200a0038348807050003e0b703034e207050003ee2f018181a0705001c000d080282e2605b190c40d0384014007148340e100505c16e5b178181a2105001c0c0d03cb814000fb8181a075c04014177031900e630802800e0606c540e100505dcc40d03954200a003cb40c0d0384014007
  | 7, 1, 12 => 0x178340e6605000d0e060681c200a004c1c7a620688c200a0038181a5f0384014007030340e100505d52eff178181a8605001c0d270681c200a0038187a0d43040140070681c42100500016e0603828001f65821cde2f03034420a0038001a2308028000b60303480070500026e2f0681c140005875c0c0d03954146105b9341a10050004c0b7
  | 7, 1, 13 => 0x18181a072a82800e061b834200a00099c0cea0384014000438f41a07050003e0b71e9881a07080282ee0035818a2100500180c0d22040146805b8bc0c0d038e014007034c41a070802800e970301c200a00021c0c0d3d1c4200a0038bc0c7a038280008703034f4070505c3ee000303402100500180ce70384014000438bc0c0d2884014007
  | 7, 1, 14 => 0x304014000f89810e2f031301a070505dc0d330681c14000fb8bc1a10050004c0b7321b01a070802800f1d030340e100505dc5e060681c14470038181a7a038280013703034200a00098f6e060681c200a004c9c0c0d0802800aa3b3b1406060681c14007031301a07050003ae6c0681caa1005001c0c370681c140030b8181a07050003abd7
  | 7, 1, 15 => 0x31901a510802800e060681c200a001edc5e061e8341400133a8c1a070819814007030366a07050003ee06688dc1a0705001c0c0d03954700a0038340e100500016c479a0181a070802800e060681c14002e87dc5e0d03828005405b8180e0a001843e087030f81a10050004ce2f0681c14003082dc560d0384014000fb8181a07050a8001d7
  | 7, 2, 0 => 0x30340f370802800eff03034421005001c520606828001f1338181a0a0007c4c0b72d8bc1a070500016e2906a04200a0002de6c060681c200a00390c1a7a0384014007359a8f4070802800e0d2a84014001302dc5e030681c14000eb8181a072a8c4146170681c20660500078e620681c200a000d9c0c0d4084014001e38180e103702800087
  | 7, 2, 1 => 0x181a070500160c0606828001f1320dc00061e81c620a0bb0000c2108028000860681e76100500016e060681e5c100505dc0c0d03840142a0038bc0c0d3d084140071781a740d0382800e069c8340e1005001c0c0d0384014009c38bc0c0705000d008703035a8070500160e4d018340e1005001c0c0d22040620a3438000c3d118c414006
  | 7, 2, 2 => 0x301c203105000f6e060681c14000fa0dc0c070802800089eb8bc0c3a0681c14007148340e10052383ee062601c20a2051f1c00060681e780a0bb01898070802800eb7030356e07050003ee060681c14003404dc0c0d3881c200a0bb8180e1005001ea0870003502100500016c640681c200a0002dcde2f0681c140005b8181a9203840141f7
  | 7, 2, 3 => 0x31302031050004ce3d0681c200a0b82dd46060384014000438181a07050003eeb703034200a002784ce064d035041005001c9a0d22040cc0a003800060603828000861780c1a070802800e620681c200a0007dc0c0d6a01c14000fb8181a072a84014477030367e070802800e3d0688c200a0002dc0d3e0681c200a0038193e0d0802800267
  | 7, 2, 4 => 0x178181a070500156e030303414000f899c0c3d0681caa0a30b81a580d03828001f70301c200a0002078e6b3501c200a001a1c00062884014000435080c0d03828001f7030340e100500282e062627c0e0a0007dc0c9f0681c200a0038181a070802a8000703034e2410802800e0606884200a0007dc0006038c414001b30340e5508028c20b7
  | 7, 2, 5 => 0x30f40e551882800e0d0384014001b02dc0c0d03840140082b80c1a6a03840140070004014001302016c03030340e0a0007dc0c3d06910200a343818200a0009810a97000340e0a0b82c26c2f030340e8605001c0c0d0823c14001338181a110384120007030340e0a0007e38e2f030340e0a000d1c0c0d18828001f1338181a070802801437
  | 7, 2, 6 => 0x738340e100500016e06068288e000f899c00060681c14170eb0180e100500010a97031907a071882800e2f03034200a0013dc0c0d1904014003db8340e0a0007d960b70301c14000faf810e0d03828001f05875c5e060681c14177b38186e0d3d01c1400700019b039050003ec060681c420a00075c0c0d038411e0a0039881a070802800177
  | 7, 2, 7 => 0x148340e100523878e00268340e0a0004d8c40d0384014001338340e0a0002c26c47030340e38050003ee0603828001f04511c5e4a030340e0a0039340c0d03828001d703034200a0b89816e063d01c14000f821c0c0d038401400673a5c1a0708028000b7178181a520802800e2f069e80e0a0002dc0cef03840620a0038181a5108028001f7
  | 7, 2, 8 => 0x1341a41050003ec6f030340e8f05001c0c4c0681c14170fb834200a0007c4c0b7031301a320802800e06069c4720a0007dc5e060682800260eb8181a070511c001f7031600e10050003ee064f81c14000fa79c00060681c20005fb1340c440802800087030340e0a0007d82e4d178181a070505ddd40d03840140005b819b010050004c087
  | 7, 2, 9 => 0x30340e100505dd6e0d0395414000584dc0c0d4e04014001338181b450384014007000bc1a070500026c2f030340e0a0032dc1a07081b8140005b9bc5e060694814007030340e100505d06e061e83414000f899c0c3d038e414000fb8181a070802800f67000340e100523878c060681caa0a30aadc06060681c14000bb8340e0a001843e0b7
  | 7, 2, 10 => 0x301c14003407c10e061e834e41005001c1a0708028000b6f38bc1a0705000d00b7030340e55050003ae620681c203f05001c0c0d080c414171338187a071882800367a10181a07080282ee060681e8c1005001c0c370681c14003438187a0d03828001f7000181a0705000bcc5c178181a0705001c0c0d03840140074b80c0c0d0382800267
  | 7, 2, 11 => 0x31c40e100500010e0d0384014007a82dc06060681c200a0bb8181b490384014007030340e0a0b87d3ce060681c200a00521c5e06068040e0a0038181a0708028005070351c1a070802800e0006904200a000d185e060681caa0a0bb800240d03840140060003442100500016c064f8340e0a0b87dc0c9a069100e100539ac0c4c03828001f7
  | 7, 2, 12 => 0xa4060d0382800c063d01c200a0b821c00030681c140005b0181a07084ac001f717818980d1082800e00178340e660505d8520d081981400133818740d03828001f7030340e100545800e5b178181a0a00099c0c0d080280026a538187a9f0384014007030340210050003ae000681ccc0a0007585e0d03884cc0a0039100e1005000100b7
  | 7, 2, 13 => 0x30340e100500298ec5030340e1005001c1a0708028000b1e38001a5108028000b6030340e100511c2ee061e81c620a0007dc06060681d000a003800d66a03828001f62d8bc0c0d0382800e030681c200a0026dc06060681c7e0a003818c80d0802800267378bc0c0d050004cea30681c200a0002dc0c0d03840700a0bb8181a0708028014b7
  | 7, 2, 14 => 0x30348871050003ee0d03828001f5f02ddfe060681c14000eb8bc0c4c0694414007a10181a810802800e0003034200a0016580c3d0684014004238187a0d080282e267030340eee050021ae2f03034200a00095c06066c0340e0a003818c80d0384014007031300e10051f0f6e6f178181a0705001c0c0d03828001f1a38181a07050003eab7
  | 7, 2, 15 => 0x178340e553302800e2f030340ea205001c94060681c14000fb8187a071882800177030340f500802800e0d3d01c14000f82dc00060382800080eb0181a4403c48200a7178180e210500010eff178181a070505dc0c0d0384014fb00381a9e0d03840140070681c200a002a416e060681c200a00539c0c0d038401400a6b818a610050004c767
  | 7, 3, 0 => 0x30f40e31050004ce00030340e0a0b84d9fe060684014001338181a070511c3ebe703034200a000986ce0d03828001f0584dc9a0d22040140005b8180e3908028003671781a200d0382800e4d030340e0a0b87dcd6062601c200a0bb818a6070802800767378bc0c0d03828a8ed80684014001302dc002f0301c14170430a40c10050004c087
  | 7, 3, 1 => 0x301c200a0020c10e061d0340e100505dc0c0d03955440a0038181a070802800367378181a072a828c2e2f03034f40a00099c5e060681c14004c3818c807080c414007358181a070505c3ee06080280026043adc5e0d03955700a003818740d1184014007018181a710382800e062601c14000f821c0c0d03d44200a0038487a0d0384014007
  | 7, 3, 2 => 0x32681a10050004ce060681c215305001c0c0d3184014001338181a070500026c47030340e10a902800e00178181a860500180c3e06910200a003c5c5e060681c140072e0181a07050003ee06570340e0a0007dc0c3d11840620a0038bc0c0d038282e1f7031901a075102800e00031300e0a3e07d80c0d03828001f0eb8bc0c0d0382800be7
  | 7, 3, 3 => 0x681c14003407c16e2f031301a4403829c0c0d081b814001338181a07080282e347035501a070802800e060681c200a0baadc5e060681c14008cb81a580708028000870681c14000b82c26e00030340e880007d85e060682800263b38001a0708028006d6031c4b0070802800e060681c200a002c1c0c3d03840620a0bb800d66a0384014176
  | 7, 3, 4 => 0x30f40e311f82800e00178181a210505d80c0d0382800540fb8340e0a0009816137708181a07050003ee2f030340e0a001d9c00061e8440e100030bc0c072a8280008703034200a0026c4ce060681caa0a0b87dc0c3d06a04200a0038193e07050003e0870681c14000f82eaae6b03034f43f05001c0c0d03cf0200a0bb8000c0d10828001d6
  | 7, 3, 5 => 0x268340e66050003ee12030340e1005001c0c07080c414001b38bc0d220681c14007030342207080017ee06038401417041edc5e06069e87e0a0038181a072a8280013703034d4070505c3ee0031034200a0009985e060681c14177ab8181a07081b814007268bc0c0d1082800e060681c14000b875c1a7103840140005b80c0c070802800087
  | 7, 3, 6 => 0x33a80e101882800e0603840144700021c0c0d0384014006f38181ac00802800267030340e10ac82800e0d0384014170584dc0d580681c200a00396c0c0d03828001f7030340f57050003ee067381c203105001cb6060681cdc0a0038180e101c028000871781aac0d1082800e060681c140013075c0c0d0382a0c000fb834f407080282e0b7
  | 7, 3, 7 => 0x681c7e0a0002c26e060681c200a0056dc0c0d0384014170eb8187a10050004c087178340e66050003ee060681c200a0bd69c0c0d351e87e0a003819b03908028001f70000c0c0d050004cc070802800610402dcde060681c14000fb9acd4072a840140071480c0c0d0382800e062601c200a0b821c5e060681c460a0038181a3303828001f7
  | 7, 3, 8 => 0x178340e210500016e06068580e1005001c1a070819814001a38000c370681c14176030340e0a6d8003ee2f03034425505001c0003030340e0a0030181a1608028003c703034200a0009878e4d0681c200a0004dc0006068fc140041b000b6060688414006030340e100500116e0606c48200a00099c0c0d038282e1f043818980d28828001f7
  | 7, 3, 9 => 0xbc1a070505c16c00035700e0a0007d89a0d2084014000fb8a41a10050004c0b7030340ea2050003ee3d0681c200a001b5c0c0d038fc14000eb8005e060680414006808181a07080282ee4d06904206e05001c0c0d5c0401400133800de0606884140061781a4e0d0382800e0606c54200a00099c000d03828000b0eb0181a71050003ecb7
  | 7, 3, 10 => 0x3034200a0009952e4c0681c14000f82dc00064f81c14004f30181a0a0007c4cd37178340e66050002ee0606c3c0e0a0007dc5e0d03840140009b8bc0c0d03bc4140070303580101f82800e0606d780e0a0007de840606944200a0039340c07050003e087030340e1005002bae001783442660500180006038282e1f0430181a0708028003c7
  | 7, 3, 11 => 0x17834f4330382800e060681e241005185c002f03034880a3434d05e060681c140070681c200a0020c16e061d01c200a00021c7a620684014001338181a0708028005e7250340e103302800e0606840140013095c5e066c0340e0a0bb9881a44038401400703034f40a0007c4ce0003034760a0007d80c0d3d0fc1400043819b00d03828001d7
  | 7, 3, 12 => 0x17818980d050004ce06069e80e0a0007dc0cf00384014000438bc0c07050003e0878e8181a10050004ce06069e80e6e05001c0c0d038401400b0b8340f6008028000b7030340e100500152f00030340e1005001c0c0d03828001f69b9341a070819814177030340e0a0012c3ee2f0681ccc0a00099c5e060681c14003db8181a070857c14007
  | 7, 3, 13 => 0x30340e0a0007c26f2c0681c200a0002dc0c0d1981c200a0bb8181a070802801637030362a101f82800e0606828001f131d9c00030681c14000eb00c0c0d038288e00703190980708028f8e06b10340e1005001c0c0d038282e1f4db8181a070802800257178181af90382800e00031e87e0a0002180c0d03828001fa2396c0c0d0384014177
  | 7, 3, 14 => 0x4f8340e0a0007c16e060681c14000faedc0606069100e0a003bfc5e060688414007030340e1005002cae061e834421005001c5e060681c14005eb8bc0c0d0382800c77030340e1005002c8e061b8340e9305001c1a070819814000eb818980d2201c141f7378181a07080282ee06038401400040d1c0c070802800ab0438186e0d0395414007
  | 7, 3, 15 => 0x3034f43f050003ee0606a44220708001c00060681dda000fb0181a1005001a6767030340e0a0bbd43ee060681ecc1005001c52030681c200a003819b0390802800a97018340e100500016e5c0681c206605001c002f0308414000430bc0c0d0382854007030340e0a0007cece060395414000f821c5e0d03840cc0a0bb8bc1a072a828000b7
  | 7, 4, 0 => 0x30340e10510282ee4a0301c200a00021c1a07080e0140005b8000c3d1882800266030365c10050004ce2f033bc1a0705001cf40708028000805b8bc1a07330fc14007850181a070802800e06069e8200a001d9cd66a0384014000fb80c0c3d0681c14007030340e0a248003ee2f0301c14000b821c74620681c200a003bc80c0d03828001f7
  | 7, 4, 1 => 0x178181a21050003ee060681c14000fd55c0c3d0681c700a0038340e100511c000b7030340e660505c3ee2f031301a0705151c9a060384014170438181a0708028016a7030340e1005002d2e06069c4200a00099c0c3d06944200a0038bc0c07050004c087030340e1005002d0e060681ece1095801c0c0d03828001709b8181a070802800ac7
  | 7, 4, 2 => 0x301c200a0032c10e0603840140004075c0c0d3d3007e0a0038f41a10050004c0b7030340e1005002d8e06069c40e1005001ed6060681c200a0038181a3203840140073581898510802800e060681c14178a07dc0c0d03828002609b8180e100500010fc7260340e100505c16e0606c3c0e100505dc5e064f8340e0a0038181a0711828001f7
  | 7, 4, 3 => 0x3034be07050003ee060681e5c1005185c0c640681c200a63bb580c0d080280026703034ee10050004cf4203035421005001c0c3a0681c700a0039bc1a0708198140072e0180e100500010e2f030340e8f05001c0c07050003e081b38bc0c07080282e087030e980070802800e6f03035021005001cd66a0384014000bb96c1a070819814007
  | 7, 4, 4 => 0x181afa050003ec0603954200a0b821cde0d03ae0200a0038bc0c071f82800087268340e0a0007c16e070802800680402dc0d330681c200a00381a340d0384014177000181a070518556c06069e8e20a0007dc000d038282e1f05b0181a07055b4001f7030340e100505c26e6b3501c200a00099c000d050004c0b09b0181a7a330fc14007
  | 7, 4, 5 => 0x300181a070802800e066c0340e0a0b87dc0c0d0802800262b38bc52060681c14177030340e3f0500026e00030340e0a23af9800060682800260eb0181a070802adc007000a41a070500026c0606cd40e1005001c0c0d039551e0a0038a40c0d03828001d7030340ef1050003ee062601c200a3e07dc0c07080280054043b580c0d0384014007
  | 7, 4, 6 => 0x178340e0a0007c16e0d080280026058d1c00060681c14000eb0005e060688c14006b80181a070802800e060681c200a0bc91c0c0d03828001f3db9345e060682800267030340e10440003ee2f030340e0a003d9c00060691014680fb01ade0d0384014007030dc1a07050003ee00178181a0a0b8998740d03840140005b8bc0c0d4304014007
  | 7, 4, 7 => 0x359a80e101f82800e2f0303442100505dc0006570340e0a0030340e10052cc000b73581898440384014e030681c14000584dc520606858200a0038181af903828001f7178181a0705002e2e0606884200a00075cb606038401400043818980d050003e267030340e1005000ace00069e87e0a0002d80c3e0681c14000fb8187a44038c414007
  | 7, 4, 8 => 0x18181a070500196e069c8340e0a0007dc06060681c14000eb8bc0d560681c14007000181a160802800c0d0395414000f82dc0c0d08028002675b934060d03828001f7310340e1005000c2e06b90340e1005001c0c0d0382800c70fb9bc0c0708028000870681c200a0002c68e060684014001320dc0c3d0384014007338340e1005001560b7
  | 7, 4, 9 => 0xba0181a070802800e00032a0200a0009980c07050002e1f0438181a07080288eab7178181a01050003ae2f0681c14000b82dc0c0d22040dc0a0038340e0a0002c26b2703034e2070505c3ef4203034200a00099c0c0d03840140041b8bc0c0d038280050703036e6070802800e061b8340e0a0005dc0c4c2884014000438005e0d10828000b6
  | 7, 4, 10 => 0x1780c1a07050003ee060681c14002307dc0c0d0c84014001b38180e10510280008717819b00d1082800e062627c0e1005001c0c0d0395414470fb8000c390802800a96069100e0a0002c26e2f03034aa0a00099c940d03840140005b819de0d03828001f7030367e07050003ee064f83414000f899c0c0d03dd4200a0038186e0d0382800267
  | 7, 4, 11 => 0x2d8181a210802800e0017834cc0a0009980c0d03dd8200a0bb8193e0d03828001f703034e241050003eee1018181a0705001cde290681c200a47380c0c0d0382800617268340e100505c16e06450340e0a0007dc0c07050003e260438bc1a07050004c0b7018181a10050004ce2f148181a8105001c0c0d050003e9e133818743d038c414007
  | 7, 4, 12 => 0x191407050003ec0d03840140005875c0c0d038282e5d0fb8000c0d0802800256030dc1a07080282ee00178181a810500180c0d080e01400133818980718828001f7030340e10bc02800e2f031901a0705001c0c7a0802800260438181a070802801777018181a070802800e06069100e0a00075c0c0d2d01c14000fb8181a101f82800837
  | 7, 4, 13 => 0x178187a0d1182800e2f06884206605001c060d3501c14000fb8180e100505c3e087178340e100505c16e06ae01c200a0007dc0c0d080288e001338bc0c0d00840140073f8181a070802800eff030350c1005001cd6060681caa0a30b8181a07080282e7b7378181a210802800e061b8340e0a00179c1a070802800cb05b8180e10050017c087
  | 7, 4, 14 => 0x181a710500196c064f81c200a00279c0c0d03840140060b8186e0d038fc14007178181a072a828c2e060681c200a0bde5c5e061e8340e0a0bb818200a00098ec087358181a4408028d0e00030340e0a0043580c0d03840700a0038181a0747828001f7030f41a07050003ae5c0681c200a0002dc00061b835260a0030187c0d0384014177
  | 7, 4, 15 => 0x30340e0a348003ee060384014003b021c1a0708028005405b8bc0c0d2204014687001bc0c0d03828a8c0d03954200a0b82dc0c071f828001f0438181b7a0384014007178340e3f0500016e06228340e1005001c0c4c2201c200a0438181a711c84014007030347610050003ee2f030340e5505151c0007050003e0805b0181a07080288e007
  | 7, 5, 0 => 0x178181a07050006ce06320340e5505185c0c0d0382af8000fb8181a07085ec14007000bc0c0a0009810c000303414170f89980cd81c840700a003819b007050003e087031e8203f0500010e29030340e0a0b87dcd6060384014003db8180e100505dea0870681c14b30002c26e060681c14170f82ddfe2f0303414001338181b152204014007
  | 7, 5, 1 => 0x6b03130200a00099c0c07be840140004380c1a0708028001d7
  | 8, 0, 0 => 0xbc0c0d03828001f703190980d038401400800018740d0384014007031301a072a8401400803034f4c00384014008001ac0c0d03828001f7000000c0d038280013603035f2072a84014008001340c0d03828001f7001ac0c4c0384014007000180e1005000d0087030348807080c414008000005e060382800086000000c0d038282e1f617818980d0384014008003fc5e060681c14007
  | 8, 0, 1 => 0xbc0c0d0382800267001280c0d038401400700034f40708028000b7030340e4108028001f8000bc0c0d0382800177000181a6a03828001f7000005e060688414006030f41a440384014008000181a072a828001f7000181a070802800347000181a070802800ab7000187a07080c41400700000d66a038401400603034f4070819814008030340e1005000d01f8000000c0d3d0fc14006
  | 8, 0, 2 => 0x268bc0c0d0384014008001700c0d0384014007000bc0c0d0384014177030340e1005000c20b8000181a07050003e087030e87a0d0384014008000000c4c03840147c6000181a0708028001d7178181a071084014008001ac0c0d0384014177033601a7a03840140082e0a40c0d03840140080001898070802800087030340e103302800688000340e100500016137001340c0d0384014177
  | 8, 0, 3 => 0x181a07ab84014007030340e101882800618378a40c0d0384014008001341a070819814007358181a072a84014008000bc0cd80681c14007000181a6a0384014177268181a072a84014008000181a072a84014177000340e100500017557000bc0c0d038fc14007000340e1005000d00b7000000c07050003e086000005e0d03828000b6031301a0708028001f8000000c370681c14006
  | 8, 0, 4 => 0x181a07050003e267000000c07080282e086000000d5c0384014006000181a07082881400703034d4072a84014008031901a072a84014008000181a07050002e1f7000181a07080282e08700018980d2884014007000bc1a070819814007001bc0c0d0384014007030340e10050003e9e8178181a072a840140080327c1a0708028001f8000181a07050003e9b70016c0c0d0384014007
  | 8, 0, 5 => 0x30340e550802800088268181a07081b81400803360980d0384014008000bc0c070802800087000181a07080282e1f77f8bc0c0d038401400803034f4070802800838000181a7a0802800267148181a7a0384014008001301a0708028000b703034f40708028000b8000181a10050004cd37000181b0f0384014007030f41a070802800618000181a0733028001f7001340c070802800087
  | 8, 0, 6 => 0xc0d03bb814006030340e1005000d00b8000000c0d03841da006000bc52060681c14007000181a07080282ef57178181a0708028001f803034f407080c414008000181a070802800767000180e550802800087000181a071f828001f7358181a0708028001f800018980d2201c200a7000001a07050003e0b6000181a070802800137000181a10050004c767268181a0708028001f8
  | 8, 0, 7 => 0x30340e101882800688178181a070802800268000181a7103828001f7000181a0705000f81f7178181a070802800178358181a07080280026803034d40708028001f8000181a07080282f147000bc0c0d1084014007030340e5508028001f8000181a070819814177358181a070802800178030340e553184014008000005e06068280026600019b00d03828001f7000181a7a080fc14007
  | 8, 0, 8 => 0xbc0c0d2201c14007000186e0d0384014007358181a07080fc14008030e81a7a038401400803034d407080280026800019b00d03840141778e9340c0d0384014008030340e550819814008030340e10050003e088000181a077884014007000000c0d0395414616000000c0d7d0401400603034d4070802800178001341a0708028000b7000001a07080282e0b6030f41a7a0384014008
  | 8, 0, 9 => 0x30f41a071184014008030340e10050002e088000181a071c828001f7030f41a070802800688000bc0c3d0681c14007178181a07080fc14008000181af9038401400700018980d0802800267000187c0d0384014007000180e10050003e087030340e555c04014008000bc1a0708028000b714818980d0384014008000181a0708028007b726819b00d0384014008000000c0d2204014686
  | 8, 0, 10 => 0x148181a070823c14008000193e0d0384014007000180e10050004c08700019de0d0384014007033601a072a8401400803034d407080fc14008000000c0d050003e266000180e10050002e087030340e10050003e9b8000a40c0d03828001f7000181a07050003e0b7030340e10050004c088034b0980d0384014008a1018980d0384014008000340e5508028000b717819b00d0384014008
  | 8, 0, 11 => 0xa40c0d0384014177000181a07080282e0b7000181a070511c001f7030f4980d0384014008030f41a070802800c78000180e101f82800087000000e1005000100b6030340e1033028001f8030340e10050003e268000181a070823c14007000181a0718828001f70000c0c0d03828001f7030340e101f82800088000181a07080282e5d7030340e10050002e1f8000189807080c414007
  | 8, 0, 12 => 0x30340e10330280026803034f4330384014008000187a0d03828001f7001ac0c0d0802800267030340e101f828001f82d8181a7a0384014008000180e100500010e67000340e10050003e0b7000000c0d1184014006030340e103302800178000bc0c0d03828001d7001340c0d0802800267000181a4403828001f7268a40c0d0384014008000000c0d080282e26600019b0070802800087
  | 8, 0, 13 => 0x16c5e060681c14007000340e10050004c0b7000a40c0d4084014007000000c0d0881c20006000181a550802800267148181a072a84014008030340e5508028000b8000340e10050002e0b7000181a07080c414177000181a07050011c1f7000bc0c0d0382800547000bc0c0d0382800617000bc0c0d0802800267033601a0708028001f8000181a077704014007178a40c0d0384014008
  | 8, 0, 14 => 0x340e101f828000b7000181a10050004c087268187a0d0384014008000181a072a84014617000187a0d0384014177358181a440384014008030340e55080c414008000187a0d1184014007000000c0d408401400600018c80d0384014007001bc5e060681c1400703034e20708028001f8030340e1005000f81f8030340e10330fc14008000a41a070819814007000181a6a0802800267
  | 8, 0, 15 => 0x3034d44403840140080025c0c0d0384014007000bc0c0d3d01c14007000180e100500010eb700019ce0d03840140078e819b00d0384014008030340e3908028001f8003fc0c0d0384014007000181a07050003ecb7178187a0d0384014008000181a070802800367000000c10050004c086003601a0708028000b7000a40c070802800087033601a070802800a98178181a440384014008
  | 8, 1, 0 => 0xc40d0384014006000000c0d6a01c14006030348807080280008800000520d03840148e6000181a07081b814007000000c0d4901c200a6000181b04038401400700019340d0384014007031907a0d0384014008000181a0705000c21f7268181a070802800348000181a10050003e267148181a0708028001f8030f41a072a84014008030340e10050003e0b800019d40d0384014007
  | 8, 1, 1 => 0x6060681c1400603035f27a03840140087f8187a0d0384014008148181a0708028003c8030f41a070802800368000181a103302800267030340e550802800ab80001888070802800087000181a070802800f57030340e10050004c0b8030340e1018828001f8018181a0708028001f8000000c0d1084014006031301a070828814008000bc0c0d0382800687030340e10050002e0b8
  | 8, 1, 2 => 0x30340e101882800268000001a10050004c0b6030340e101f828000b8000a41a0708028000b7178181a0708028001d8000181b15038401400703034880708028001f8030340e101882800178000181a0708028003c7031301a7a0384014008000000c0d2884014006000181a078904014007030340e100511c001f82e1340c0d0384014008000187a0708028000870028c0c0d0384014007
  | 8, 1, 3 => 0xbc0c4c0681c14007004740c0d0384014007000340e1005000171c7030340e10050011c1f8001340c0d2204014007178181a0708028005482d9340c0d038401400800019b00d0802800267000f4c40d0384014007178181a07080280061814819b00d0384014008000181a7a03828001f7000181a070802800a97000181a07050003ebe7030f41a0708028001f8358181a070802800618
  | 8, 1, 4 => 0x34880708028000b7000181a710384014007033601a07080e014008000000c3d038c414006000181a079704014007000181a0705000d01f7378bc0c0d0384014008000000c0d0384256006030f41a070802800268000181a10050004caa703034d40708028006182d8bc0c0d0384014008030340e10188fc14008034b1b00d03840140080303488070819814008030f41a070802800178
  | 8, 1, 5 => 0xc0d03828001d6000bc0c0d0388414007178181a7a0384014008033607a0d0384014008000001a070500016136030340e10050003ecb8000180e1005000c2087358181a7a0384014008000181a0720828001f7030f41a07080fc14008031301a0708028007b8268181a7a0384014008000f41a0708028000b7000181a7a0384014177030340e1005000c2088378181a072a84014008
  | 8, 1, 6 => 0x5080c0d0384014007178181a070802800688000181a070802800eb7000181ad40384014007000181a070802800837a10a40c0d0384014008358181a07080280068803034d47a038401400800018980d03828001f7030e9b00d0384014008001345e060681c1400703034f4072a84014008030340e1005000c21f8000005e060681c14176000a40c0d0802800267000181a10050004c0b7
  | 8, 1, 7 => 0x181a07080288e00703034880708028000b8000181a07080e014007000180e10050001144700018f4070802800087000005e0d039981400603034d4070802800688000000cd81c840140060000c0c0d0384014007000181a07050003e9e703034f4070802800088000bc0c0d0395414007030340e103302800618000193e0d03828001f7000181a1018828002670001a580d0384014007
  | 8, 1, 8 => 0x30340e1005000d008803034f40708028001f8000187a0d0802800267000187a071c84014007030340e10050003ebe8148187a0d038401400826818980d0384014008000340e1005000c20b7000009a0d208401400600018980d0384014177
  | 9, 0, 0 => 0x30340e100500010e06069a80e1005001c0c0d03954200a0038bc0c0d0384014007358181a070802800e4d030340e1005001c00060681c200a0bb0000c0d03828001f6031301a070802800e060681c821005001c0c0d0384014003438005e060681c1400603034f4070802800e060681c200a00185c0c0d0384014004738187a0d0384014007
  | 9, 0, 1 => 0x6069100e1005001c0c0d03840620a0038000c0d0802800266148181a070802800e060681c200a0002dc0c0d038e4200a0038181a0708028007c7033601a070802800e060681c203f05001c000d03840140005b0181a070819814007030340e10050004ce060681c200a0005dc0c0d0384014000fb8000c070802800086
  | 10, 0, 0 => 0xc0d0384014006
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
  | 0, 0 => 0x3f0ff90ffe03fffc000800000000fffdf63a00e03fff7f8f8ffff000201c1c0003ffd3d8e803f0ff90ffe1c0002aa42d080
  | 0, 1 => 0xaa90b5e1f8e3000000707fc00ffff200007e0ffe4bf8870000fffdffffc0003339358e81c73aa92b5e1c0ffc00037fff
  | 0, 2 => 0xffff556f4bdfc0fc3fff7ffff0000556d4bdfff03c000800000000fffdfe3e3fffc000807070000fff4f63a38e33fff7f8f8
  | 0, 3 => 0x1c73000201c1c0fc3fe43f8870000000001c1f8e30000007070000ff90200000fcffe43ff8703f3ff90ffe1f81cffff48707
  | 0, 4 => 0x3f0fffdfe3e3f03c01bc007ffc0f006f001e00003fff480000380ff90fe200003ffe40807f03f0ff90fe2000ffeaa41af7f
  | 0, 5 => 0xfffffffffe3e00fc3fff7ffff03f0006d001fffffc00080700ffff0002000000002aa42d787ffffaa92b42000003339358e8
  | 0, 6 => 0xff8cfffffe3e001cc000007070070000001c1c000001b4007fe3fc0000000000ffffe43ffffe000fffd200038ff000000707
  | 0, 7 => 0x380ff90fe203ffc3fe4bff80ff8cfffffe3e0000155b52f7f03f0ff90ffe03fff3fffffff80000ff90200038e03fff7f880
  | 0, 8 => 0x1c73aa92b5e1c000000000000fc00aa92b42000fc3fe43ff80fffc0002000000fc3fe43ff8003f00000000000fc3fff7fff8
  | 0, 9 => 0xfc0f006f01dfff03c01bc0078ffffff92ffe03f003fffed0800000aa9020003fffffe4bf8801c73000201c1c0003fff7ffff
  | 0, 10 => 0xff8ffffffe3e3f03001bc0078e38cfffdfe3e00002aa42d080fc0cffff201e00fc3fe43f8800000ff90b4200000000000007
  | 0, 11 => 0x1ff3000201c1c01cc00000707ffff000200003fffffe4bff80fffffffffffe07fcc00080000fc00006f000007003fe488000
  | 0, 12 => 0xe3ff006ddffff8e300000000003f0ff90ffe1ffe33fffff8f8e000fffd20003fe30000800000000aa90b4203fffc00080707
  | 0, 13 => 0xfffffffffe3e38e33fe43f8800000fffdfe3e3fe3000080000ffffffff20003f000000800001c73aa92b42000002aa42d080
  | 0, 14 => 0xff8cfffffe3e3803001b400780000eef4f63a00fc3fe43ff80ffff00020001c0e03fe43f8801ff3ff92ffe1c0fc2aa42d780
  | 0, 15 => 0xffff00020001ff003fe4ad08003f3ff90ffe1c0002aa40800003ff00004bdff8ff3fff7fff803f30000dfe1ff03001bc0078
  | 1, 0 => 0x70ff90b5e000fc3fe43f880fc00ff9220003f1fc01bc077f1c0300020001c0002aa42d08003f0aa90b42000fc000000700
  | 1, 1 => 0xe38caa90b420000000000000003f0fffdfffe07003fe4880000000000001c1ff003fffc8000fc00fffff63a00003339358e8
  | 1, 2 => 0xffffaa92b4203fffc00080707fc7f006f01dfff002aa4880000380ff90fe2000003fe42d080e38cfffdfe3e00003ffd3d8e8
  | 1, 3 => 0xfc73ffff21c1c700000080000fc00ffff20003fe3ffffff8f81c73000200003f002aa4ad0800000cce4d63a0000000000000
  | 1, 4 => 0xfc0fffff201e00fc3fe43f88003fcff90fffe00003fff7ffffffffaa92b42038003fff6d08003f0ff90b4203f003fffda878
  | 1, 5 => 0x1c1ff1cc00080707fc0f006f001e071cc000807001c73000201c1ff03c00080000000f0000001fff03ffffc8000
  | 1, 6 => 0x1ff3ff92ffe00000333b758f803f0ff90ffe1c0fc3fff7ffff0000fffdfe3e00002aa42d08003ff0000dfffc700c00080707
  | 1, 7 => 0xffff000b09c5c0000000000000000000001c000fc3fe43ffff1c0000020000001c3fff7fffffc7f000201c1f8e3000000000
  | 1, 8 => 0xaa90b4203fffccc6ca717ffffaa92b5e1c0003fe43f880fffcfffffffe3f003fffc80001c730002000038003fff48000
  | 1, 9 => 0xffff000201c1c0003fff7fff80000fffdfe3fc0ffc00037fff0070000001c03fffc442c271703ffff90ffffc0e03fe43f880
  | 1, 10 => 0xddedde3e3fffc01bc0078fc0f006f01dff8ff3fff7f8f8fc00006f000000002aa42d080ff8cfffffe3e00003fff7fff8
  | 1, 11 => 0xfc000002000000003fff7f8f8fc0f006f00003f033fffc80001c730002000000003fff7f8f8fc0c006f001e3ffc3ffffff80
  | 1, 12 => 0xfc00ffffb42000fc000037f80000000004bdfff003fffc8078ff8cfffffe3e00ffffff7ffffffffff92ffe1ff03ffffc8000
  | 1, 13 => 0xfc00ffffb42038e33fff7f8f80000cce4d63a38e03fff7f880038c0000de3e3fe03fffff8801c70000201c00700eaa4ad087
  | 1, 14 => 0xe3fcfffdfffe3fffd55bd2878e38c556d4a1e071cc00080707fc70ffff21c03fffffffc8707e38cfffdfe3e00ff3fe43fff8
  | 1, 15 => 0xfffffffffe3e0003c01b4007f1c73000201c1c0ff000037ff81c73aa92b5e1c0fc3fe43ff80e3fcfffdfffe001fc0000077f
  | 2, 0 => 0xe38cff90fe20071ceaa488707038c0000de3e38e33fff7f8f8ff8cfffffe203ffc2aa4ad080ffff556f4a1e3fffffffffff8
  | 2, 1 => 0xe3f0fffdffe038e33fff7f8ff1c73000201c1ffe32aa4ad080ffffffffb4203fffffffffff80070ff9021c038e33fff7f880
  | 2, 2 => 0xfffffffffe3e00e32aa43f8f8e3fcff90ffe03f00155bc0000e38cff90fe2038003fff6d080e380fffdfe203ffc3fffff880
  | 2, 3 => 0xffffffffb4203800001b40000ffffffffffe000002aa42d08003ff00004bdfffe33fffda8780000000001c1f8003fff6d080
  | 2, 4 => 0xfc00ffff21c1ffe33fffff8f8e3fcff90ffe03fe3155bd2878000faa90b43fff003fffed0801c73000201c1f8ff2aa42d080
  | 2, 5 => 0xfffffffffe2038e32aa42d080ffffffffb4203ffc3ffffff800000eef4f63a3fe03fe4bf8801fff00024bdfc71cc01bc077f
  | 2, 6 => 0xe38ffffdfe3fffffc0008007f1c73ff9221c1ffffffffff8f8fc73ffffb5e1c71cd55bd2f7ffffcfffffffe07ffc00092f7f
  | 2, 7 => 0x1ff3ff92ffe1ff003fffdaf7f03800000de203fffffffff8f8e38cfffdfe3e3f003fffed080fff3ffffffe1c000155b52f7f
  | 2, 8 => 0xfc73ffff21c1f8e32aa42d080e3f0fffdffe00000000025080000f0000001fffffffffed0800073000001c1c0002abf6d0ff
  | 2, 9 => 0xfc00ffff201fc000001b40078000300000001c000001b4077f1c0f0002001ff803000000000e3fcff90ffe0071fc0008077f
  | 2, 10 => 0xe38cfffdfe3e3ffc3fffff8800000ff90ffe03fe33fffed080e380ff90fe2038002aa42d080e3fffffdfffff8003fff6d080
  | 2, 11 => 0xe38caa90b42007fc3fe4bff800000006d001fff003fffc80001c0300020001f800155b40000e000fffdb4203fe33fe4bf880
  | 2, 12 => 0xe38cfffdfe3e38e33fff7ffff00000000001fc0e3000012878000c0000001e3f002aa4ad08003ff556d4bdff8e33fff7fff8
  | 2, 13 => 0xfc03ffff2001c01ceaa42d7871c00aa92b4200700c01bc007fffffffffffe000ffc00012f7f0000556d4bdfc71cd55bd2f7f
  | 2, 14 => 0x556d4a1e3fe33fffff8f8e380fffdfe203fffc00092f7fe3f0fffdffe03ffc3fe4bff800000aa90b4203fffffffff880
  | 2, 15 => 0xe38cfffdfe3e07002aa488000e38cff90fe2007fcffe4bff87e38c0000000038e33fff6d080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x93f0ff00ffc03ffffc1030040db6affe7c7bba0e03c003e000ffffff47c7d3f6dabff9f1eee93f0ff07ffc3c9256aae2f1b1
  | 0, 1 => 0x2495a5bfbbafb8e33fd1f1f4ffe40ffff010123e0fc01fe00f00000fbf3fefd24ab33931aea38e6a5bfbbaf806fc0003fbfb
  | 0, 2 => 0xdb6a55474393a4fc3fc1fff0e2495a50783839b03c03e000f1000000b8382c3ffffc1031b4bdb6affe4c7bab8e33c3e3e0f0
  | 0, 3 => 0x1c730f0707c3e4fc3c01fe00f00000f0707c3f9e77fd1f1f4f9240ff07010124fcffc1fff0f93f3ff00ffc2f88cfc3e01b0b
  | 0, 4 => 0x93f0f000f8001b03c03fc00ff6c0f00f8003c24903fc1c040493c0ff00f9002493ffc0004fb93f0f000f800094aaaae10a4a
  | 0, 5 => 0xfffff0f8f83c2dfd7fc1fff0e93f0f0bfc02fffffffd031f40fffffa40c45049256befeffbffffffaf8fc7c5b6ffbb931beb
  | 0, 6 => 0xffccf0f8f83c000cc00001b0b10700f0707c3c000002fc00bff3fcf040c01024febfc03ff4ae200f0f800003cff3fd1f1f4f
  | 0, 7 => 0x8380f000f8003ffc3fd03ff00ffccfffff93d00000141c0e0e97f1ff00ffc07fff3fffffff49240ff00010038e03c3e3e000
  | 0, 8 => 0x3cf7afbfbfefc9256a8021101fed0fa40bc402dfd7fee3ffb1fffcf040c0102dfd7fc03ff0193f0f000c00024fc3fee3ffb0
  | 0, 9 => 0x6c0f0fff07ffdb03c03e000f1ffffff40ffd03fb57fffef5b52411aab804407ffffc103e0403cf7af0787c3c000016fceebe
  | 0, 10 => 0xef8ff0f8f83c5b03003fc00f4e79dfaf8fc7c4925682e2e0b0fe4cffff013d24fc3e803f10092d0ff00bd4000000001c000f
  | 0, 11 => 0x9ff3ff07c7c3c00cc3c1c1f0fdb6a504040103ffffffe3fff1fffffff8fffc27fcfc00300006c0500ff002d67903fc1c0404
  | 0, 12 => 0x61bf00f8fefef8e33c103004093f0ff07ffc3bff77fffff5f5e600faf800003ff33c10300402084a0b8b82c3ffffd51f0e4e
  | 0, 13 => 0xfffffaf8fc7c78e33c103e04000000fbf392d3ff77c1030040ffffffffc1113f903c10000003cf7aab8bc6c40242a802f100
  | 0, 14 => 0xef8cf0fff83d1803003e000f06d3beefcc6fae4fc3fc03ff01fffff040c012e4f43fc03f5009ff3ff07ffc3e4fc3fc03ff00
  | 0, 15 => 0xfffff047c013ffb57fd02f50093f2ff00ffc289002aae00000012a00004292bcff3ffe3fff001b30000fec2db03003e000f0
  | 1, 0 => 0x92f0ff00bfc024fc3fc03e400fe40ff4701011b0fc03fc1bff0c0300070003e4b43e802f10093f0fa00fc4024fc3fc031f00
  | 1, 1 => 0xe38cf0f8f83c092568002000093f0ff00ffc02f903fefc0404000005070383bf947fffc1505ff7bffffc7fbd34ef3b931beb
  | 1, 2 => 0xfffff0f8f83c37ded7d1d1f4f6c3f0fff07ffff903fffc040493c0f000f8002db57fee2f5b1fbeefffcffbeb0c23c38300e0
  | 1, 3 => 0xfe73ffff07c3c71003c1c0404fe40ffff05417be3fc3e3e0f01c73000000003fb57ebe2f1b1492acee4c6fac000028001101
  | 1, 4 => 0xfe4fffff013d24fc3fc03f50093f8ff00ffd0010443efcffbffffffa40fc5038a13c3e2e0b093f0ff00fd403f903fffc0404
  | 1, 5 => 0x4110f0707c3ff9cffd1c1f0f6c0f00ff003d071cc3c001f001862050703839b03c01000040000f0000003eff93ffffc0444
  | 1, 6 => 0x9ff3ff00ffc0124ab33f31afa93f0ff00ffc2e4fc3fc1fff0f2495aab8bc6c4000002e0e0b001ae0000fabe8300c3c1c1f0f
  | 1, 7 => 0x2495001b3845410442800110100000f0007c024fc3fc03ff0a1c510f070541441c03efcffbf7c7f0f4707d3f9e77c1030040
  | 1, 8 => 0x2484aab8b82c2cb10c46ce414ffffffffffffc00000000e000fffcfff8fffc3fb57fffe15051c730a0004407c903ffe00400
  | 1, 9 => 0xfffff040c292800003ee0ffb0000000bf382fc16fc2803fbfb10700f0007c024b54440ce51593fbff00ffd2e4f43e803f100
  | 1, 10 => 0x492acce4c6babffffc3e300f06c0f00ff06fffcff3c3e3e0f06c0000ff00010921282e2e0b0ffddfaf8fc7c400003efcffb4
  | 1, 11 => 0x6c0500f8002c400002ae0f1b16c0f00ff003d7f933fffc04443cf7a0008000000003efcf5b56c0d00ff003d7ffc3ffffff04
  | 1, 12 => 0xfec4ffffb92d006c00003fb00000000000282bf903fffc04b4ffeeffffffbfa4febfc1fff4effffff47ffd3ff93ffffc04f5
  | 1, 13 => 0xfed0ffffbd4139e77c3e3e0f06dbfece4c6bab9e43ebe3f100018c0000f83c3ff03ffffe4041c700f0707c10b25eaafef1bf
  | 1, 14 => 0xe3bcf0f8fefc36da941010040c308504040100718c141c0e0ffe70ffff07c13ffffffff1f4fe39cfaf8fc7c24ff3fc03fff0
  | 1, 15 => 0xfffffffff93d0003c02fc00ff1873050707c3c06f00003fbf01cf3af07bfc3edfd7fc03ff00f7fdfff8fffc400fc00001bfb
  | 2, 0 => 0xe79dfa40fc500f1cebefc1f0f019d0000fc7c7cf33ffe3e4f0ffccfffff9113ffc3ebe3f100fffff040c0103fffffffffff4
  | 2, 1 => 0xf3f0fff8ffc038e33c3ffe0ff18620f0707c3fff33ebe3e0f0fffff0f8f83c3ffffffe3fff19270ff0007c038e33c3e3e040
  | 2, 2 => 0xfffffffffd7d49676aae3f1f1f3fcff40ffd036901551c0404e79dfaf8fc7c79a57ebe2f1b1e384f0f8f82c3ffc3c3e3e000
  | 2, 3 => 0xfffffffffd511800003e00000ffffffffffd1000002ae0f1b1013b000046d2ffd23fffd04440000000006c2fcb53ffe2f5b0
  | 2, 4 => 0xfe40ffff07c3fff73fffff5f4f7fdfff8fffc76d21551d0444249faab8bc7effb57c3e2e0b00c33000706c3fcff3ebe3f1f0
  | 2, 5 => 0xfffff0f8f81039e77ebe3f1f1fffffffff93d3ffd7ffffffb56d2aeefcc6babff03c103e000196a05074393871cc3efc1fbf
  | 2, 6 => 0xe38ff0f8f83efffffc10300fb9e73ff0707c3fffffebe3f1f0fef7ffffbfefc6188141c0e0efffdfffffffd475ec3c1d1f4f
  | 2, 7 => 0xbff7ffbfffefff903fffc0e0e01800000f8003efbbc3e3e0f0e38cfaf8fc7c7fb57fffee4b4fff3ffffffc3c00003c1c1f0f
  | 2, 8 => 0xfe62ffff0383b8e73e903f140f7f5fff8ffec402540002f1b1000a00000012bfffffffff5f500220000028289256aafef1bf
  | 2, 9 => 0xfe40ffff012fc000002e000b0000300000002c00003efc1fbf0c0f0007003fd803001000040f3fcfff8fffc071fc3c1c1fff
  | 2, 10 => 0xe78cfaf8f83c3ffc3ffffe40400000f003fc03ff33ffffe4f4e380f040f80038a13c3e2e0b0e3aef0f8fabeb8a43ebe2f100
  | 2, 11 => 0xe38cf040f81027fc3fc1fff04000000070003bfb57fffe0404080200070003b080141000000e280f0f8b8003ff33fd03e440
  | 2, 12 => 0xefaefefcfebeb8e33d7ffeefe00000000002ec042000010040000c0000003c3fb13c3e2e0b0012a05074393b8e33ffe3fff0
  | 2, 13 => 0xfe43ffff0103c92deaae2fbbb3cd5afbfbd6d4300c02fc00bffffffffffffd404bc00010afb000005bf03afc71cc3c1c1f0f
  | 2, 14 => 0x3ef33d7ffe4f4e795faf8fc6c7ffffc1030a4af3f4fff8ffec3ffd7ffe3ffb12495aab8b82c3ffffffffe444
  | 2, 15 => 0xe39df0f8fc7c4f102befc0404e38cf0f8f83c26fcbfc1fff0ec3085040401038e33c3e3e0f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 382 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 382 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 382 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 382 then wireAt i else 0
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
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 1000003 zs)
def CN : Nat → Nat
  | 5 => 42
  | 6 => 1145
  | 7 => 3907
  | 8 => 1041
  | 9 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc7f3587edf98417ed8efba4ec5502c7ec3b4ec8ddd53029dc546c1dcd419aeecc6024cacb0fef37c69812f8b66de038b487daaab2462e79b1c7d7c2b122dd52adc7cec2949abdb18c1450587df3422366d69e8f63a014d05bb9e9785b3d47075a6aea9657a610c34a6a53ec43df1a62437491ef41b3cc314142e6383de2caf53b08a51739f36b6d33de83b8308c9c662756fac126ec724e24bac69708c36e6906ed36d202474759
  | 6, 0 => 0xcfdce640ce130140cb51b660c9cfc290c6917d10c3e43c70bbdfb110b917b730b423c7b0b30250a0b30081d0b19cfbe0b1384960b0d3fb50ab181bc0a2ecd8f09df1eba09d5cbce09d2b372094711bf092a972008b70c2708b142be089a88fc08907b1a08162f0e08067d4c07638f7a075d3866075b81ee0757f18307446b9f072d33d206b88b4e0638c5bb060de05505d40aa905ae02900574148604e694b904d748bf04d5016504d2e26904bbe6f50496168104939353046c475b044a909003db120103a73cdd0335633902f0abea02e41be102d11f4402cd75c602aeea4b0299e6470282d63902464e4b022d6e1f01e8513e013c1f1f00e8f12500413ecf
  | 6, 1 => 0x19a1836e19a041bd1971836c19550f6e1938ff441934161d18dec301189b1fa61881d33317cee13617bd4ca817a983b5176632b9175fd2661742949a167f5045167cee791649efaf15bdb5a515b22017159c7a3a157bedf715704772152e3858150a53e81495b5b1146e822f1457d468142f505013fd2fb913bdca4a137cfbfe1378d8011348771b130d28a912e5bd5c12ce0c701227066212250b411200d47811a36a191114c29110c8326e10a77292109bfef91045f31810444c0e101f16eb0fd984990edebced0ed94c910ed89e030ed6edb60ed412910ec1d1f10e9023d90e6793d00dfd2e7d0ddc7dfb0d7fd46f0d6d11850d400a290d28384f0d0ac506
  | 6, 2 => 0x2822a32728215c892812f28b27b27345274fb3372708eac42686f939265deb6f2657644c264fbb042627cab425d4f7cd25b2b6c125a9e31e259bab1724e5087524ca3eb7246abb1723df692e23da72ab23be60f4234d26f42339bd1423317c9722ef1fa622d49bd9223cb6422225d4fb21ac407a2172ca832170f864212fce13209d3f9420877daf2068610120466c121fe002961fd6d2d91fb727b21f7b5b271f2205e81f0af5da1f078f6b1ea48db91e73eddc1e6ac9721dc251df1db9e11b1db5b2f71db42aba1daff8c81d50b6411cbcc8ad1cb186291c9ebf061c6a8a741c69ae7b1c249aa01c1651b91b6026fa1ac8e8961a490e3019f944ce19b307a1
  | 6, 3 => 0x35d0a874359d2e653563c0c334fd271134456c493436dec43403bd1c332030ae32dfeb5c3298385a329802323275eb9e324e352e3242ecd43227e91a3209d3f231e43ac6312a36d3310d6e293109031b30cc1abb309d0d9e309353ce2fee66a12fe28c422fd7f8552f53aa522f3849de2f17d01b2ede0bd42ed0f4862eb5ed542eabb71e2e985a2b2e19cbb92dc198ff2d23c8a42c678b8d2c15fcf72bdc92502b93a1a12b6f86dc2b60bda42b5aa06b2b2e7bd92b18437a2aa2ac672a169c7b2a13841f29e844d829d66b6129d3ed47298496c229555d0d2901ef6e28f7c19328f2136b28c6636828ba921928a14efd28966c4f284ae5c0284991fb282d707e
  | 6, 4 => 0x42fe0aa542bc92cc4256e79f423b2b3d41fb6def41f13e1141daf4f741986e5741789e02409b4086406a781a401601f83fd546953f880f533f79cee33f4a47c43f2ab8223ede31f23edc61bd3e44f7f03dfab1c83df918053dc9be053dacb4ec3d2b4ce83cfebaaf3cec1fbc3cbb3c693cb318ff3c9cca3f3c8cc5143c7fead03c6822373c60d3673c0882113ba02f803b65c5763b613b273b530d203b4db8f43b2cad5a3b15eec93b038ff33af2e9133aec972f3aa19f833a89dedd3a389c063a1bf8733953832a39429e0e3910e61f38f2aa15383d03f73825b5a73812b3c8380ad25f3793c83f378ff550377c2d26375eeb7f3735ce57370bea193628615e
  | 6, 5 => 0x4fa35dfb4f2057fb4f2021d34ea247ad4e9822644e6801ce4e2dd73f4d4f31744d252d3f4cdb13d04cc164f64cab48ab4c3b67f54c1470b34b665c204b5f59084b5914274a87efeb4a7b34264a5146fc4a3f10bc4a0f8f0749fad5d649a6cd21497a4a2448d5ab8b488c171f488b3ee2487a141b4846332c482be43a47f4d63b47f444bd4787f847477aa2b5472acc084722fb9146f6fdff469ebc1c4681bb09467ba416467003be465c0ce846434fd045de52d745bc8d85458a0f0f4532692b44eef21d44bf1bac44bdd48a445a79c144404b20443a92e6440cc43c440c655d4405a49443e9933443910a65433ae0e9432ff053430b7abc430b449442fe636e
  | 6, 6 => 0x6339649d62f8235f62a1c84e617711be6170693560f898fe6094e3dd5f8cc7f05f8b33cf5f86830f5f6d22075e8e53bd5e47d4305e1f7ef35d92aea65d6ce3095cb85beb5cb4b1df5c9e21995bde1d8d5b20a69e5a258a4859aa3da5595bf19a590f59db58d8d1d15890a1b2586a9f7b583b77b3580d65b757cf28435778ad845774b6d0575d5f3b57344c96571329a156de6aeb56aaf5d7569644aa5630a3d7561eacf9561a3f5755f915455562347f5500c1295480069e54293c9c5423823d53ffebd3539cd5865348932b5334878452e96ab4529425e3521777e651e537db514e3ed65129101a50f84c6c50eda54350a6144d5091c78a5089445a4fe3305c
  | 6, 7 => 0x7283ecce7273e7a37259b7a2720c7091720b99a171fe298a71e3ab97719a7aa171749cd271409b39713b986d712e75f07088c2127051e78e700d3f086fe880db6fcc1c526f9b5f6b6f842e5e6f0faf366f04ae7b6f004cd86efaa50f6eefe9386ee0b82e6ed8f3116ec3550b6eba5eb56e2c4afb6e1290706deac6c66db550dd6d6133c66d433e446d34f15e6d0235a36cec19586cae6cc66c5246e36c1b72b16bad3a476bababd86b236f5269f0ca78698bd0f7694c143369167c3868f8aaa2681363fe67fb80cd67b3839d6798abf067866c0366c44dd2665f0a646654e07c6610f44965bb01416583d2b965605ac864c49985647f7cba63dd2c15634b6b5b
  | 6, 8 => 0x7eb842517e9fb8207e907c707e8fdfd57e8cc7797df888d67dd476287d9841497d75a8a47d74f4f17d5845b97d4a8f217d43eb207d17f6007c85f6de7c2f9a247bf015fc7bcc607e7bbf636e7ba2a7c97b7948de7b386ba17b37e6067b198bba7b065b2e7ab13db87a276daf79f8b73079e8bcbd79c704a3791d2a5e78b70ef1789bf8a27886a660785afc03783ba89c780bd97377cd9bff77c2178677b2d24177aabff17759c98476fc373f76981c577678536f765fd1477649966675fc63d375ea3bbe75922ace7560f1727560563d75598a86752607e6750bace875010c8374fcf0e174182d1573c9c670739b4942736a853b72e6902072a25ef8728f41cf
  | 6, 9 => 0x8ea451be8e7d46178e4552e28e229a428e0cac7c8e0852478dd174668d7445dc8cace0828c7390ea8c660fa48c5075398babae038b82c4b08b42ae858b0a9b348afb0b2b89e9536789a2ce258984e4c4894fbc688904734b88aeeafe88ae3e3a8870ced6886c15aa8833cb79882baa8b87dcacc687d2447c8797f423877749ce86bcd8c886a5a3cb865d7e20858246758545d1468504b7db8502c11a849b839f843b94a583e68b118349df1782dd001d82d6416382c6745982a4e5ca82a298f38243045282416595820cb85f81b93edb8160ae5c81467b978143ff2480a9a78a809f3ae28000c4827fd894857fd3e3c57f6de7717f579d307f3479cf7f32b1a8
  | 6, 10 => 0x9e006bbd9de13f3e9d97690f9d914bd69d393d569c9b156f9c2e0de09c1aabf99bb5f0e79b78b6b39b51ec2a9b3a4c2e9b2b96c19b17ff769af387769aaa84a99a95065a9a7214d7997ddf539970d69298ca98b1985a49719847830f9833c79b97c08b429715839497120df596d7676c96b8be179680d6d19600592495dec2d8956f2e749554ff6194c3c83d932760cd931fe6009315db5592f6f76d92d1b60792b9684492b8041a92a0ea2c929ddd7c928483749279650e9273f52292725b5f9262cc9d921d207891c601f8918dfbef916adc619158b1539001d2ee8fd806c38fc8fd8f8f8d46918f6824938f4c75f48f0d32f88f0322378eee1c1f8ead22e5
  | 6, 11 => 0xabe6253fabd66099ab794d5dab295580aadef03daa05a9a1a9896e93a93ddb13a9306afca9042a8da8fb9ef0a8f8d615a8ef0ee7a8b9f759a896a23aa871c137a85f0cc9a85dc382a7e3aa67a7e06e72a7cace26a6fa08d4a6cda0dda6b2764ba6a0b4eea66ce533a60be370a5fc5624a5c78230a5a9458ea559ce12a50ab0f1a4f8fa37a4e76f67a47f2165a4260b86a3fc6d38a3e9e81ca38954bfa3311b06a32caaa6a32a60d3a2ee7c7ea2cf2a96a2c212d1a283f6a9a283d4ffa26828a5a22e56cda1de1ec3a1364e8fa11ef786a1120b48a0e3ca7ca0df5bb0a0c1d3d3a064335c9ff975519fe419569fd708419f74fe659f2ab8949f154ef89e14d28b
  | 6, 12 => 0xb96f4a4eb8d56787b8c0616fb8179832b7f46711b7e29083b7c06f74b7a3b9b6b76d4b36b729890eb713f750b6d5db28b67f25d2b67467d2b641c954b5ec2bbdb57e8be6b57df353b552b852b52dc6a3b4d4a804b4ca82bbb4994de8b483fb16b46f6d6ab45d2a7eb3a2151bb39a2d96b2deae29b2c96563b2a7ef2fb1e4878eb1dd1f02b18c6fabb09fd4cbb077e91bb042a39bb02fc370b02af46eb018d770af7fbfc0af7f3bf0af548bc5af4187e5af24c783af0ba6b4aee79589aeddb51caed7f391aeab7042ae9312edadf2fc02adc6e5a5adc1a692adafbeeead6b3d3cad29947ead1c2467ad0ac935aca218c9ac944214ac47d7d4ac0d21a9abef25cf
  | 6, 13 => 0xc8fa12acc8f913e6c8d772e7c89e942fc87c8232c849ef2cc7d2b10dc7a2c98cc7a2306bc61a6178c5ec5a1dc5bd9426c580f5b6c57815d0c548eda9c5284014c4fd4f86c4e5e323c4d53eaec49aabeac47cd82ac47a3487c46bca08c449cdeec425c4eac39c5879c3822875c352366bc328d48fc32215d5c2b5895bc2940311c238f67ac211bc8ec192d092c1655cb2c111961bc0f57bfcc0c90f99c0ae2b27c0819b48c07207bdc0515b3cc0504217c04cb875c03cc6bbc02a604abf694ac0bf59b1c3bedfc43ebdb2f702bdad5c08bda71727bd8fbf92bd078476bc510d50bc463a72bc3511edbc03519dbb70d935bb339645bb1de44ebada0db4b9de4624
  | 6, 14 => 0xd75a5cacd70e96ead6b5387fd64c5e58d60d61bfd5809cddd5418914d533651fd532ad2fd529f395d50b5368d4f88934d4b435ecd3e78e4cd3d9a3bad37f404ad36a2df5d2e8bfdcd2e0cd1dd2ce4d3cd1d19d5fd1aef4b5d17f014cd178735fd147abb4d0f7d507d08d2951d0785524d072fa3ed06bc51bd034de16cffddeb1cfcd2076cf9e481dcf57180ecf518504cf237e82ced3e39ace444f67ce40f0cace0e914ace079be5ce021f44cdcb0c47cdc01a4ecd6c3a89ccedd057ccab376fcc9c3070cc960a57cc942933cc888911cc8740d3cc61d99acc464b90cc157ac4cbaa3789cb1b328ecaeb7299cadb27b9c9a8bc13c992a1f4c98785d6c91c61b5
  | 6, 15 => 0xe63aeb34e62b6aace5d6c5eae5a54e7ee5813387e57f44b7e5312cefe526b3d0e50d52c8e4bd7339e493a70ee45c7cf3e45545d4e44841aae42ae92de41ee6a5e3418f9ee33af4e4e30d13cae2b3fd17e2b0768fe2a34b34e2991d93e2975784e259159ae1c3c9e5e1b82bf8e0e63ca0e0a82078e042cb13e02b1787dfc1370bdfb6ab76df9f271bdf481cd1df3f12eddea3e84dde8d5c5ade28196add69de85dd2e9796dd1e79d1dd088092dc88bd26dc2ef235dc01c559dbd7b383db5eb4fbdb58683ddacceb07da7b8e16da0e258bd9a24820d96c5648d932c066d8ed2ad2d8ddec04d8d6e4ded8b64d25d8160beed8129799d8018b27d77a5495d75de267
  | 6, 16 => 0xf2ac7c89f29c5b92f265f440f24ece15f2065ee4f1c003cbf1750edcf1425701f076c8e0f075aec3f0528bfff016e4eaf0037b61f002f537eff1fa0defd52e7cefcb9432ef95ed17ef566cddeed720beeeb37ab7ee852014ee4c85b9ee0c45caee009300edd73e65edab741aed1632d4ecfb19dfecf45b25ecc9e3f9ecbcfdb7ec5d01a9ec30f580eb5c033beb592440eb4dbe4deb3bad04eb2950ffeb1b76b3eb0b23d1ead518c5ead3f2f2ead2b3e9eacc6f08e99ce4fae938c250e9335710e915a555e90f6074e900cd3fe8c2386ee89d9a65e84f291ee84e6638e8307f71e80a8a27e7e02dcee7a0a427e78cc1f6e773923ae7597dc7e71f1d3ce6b83385
  | 6, 17 => 0xffd5c526ffb51f32ff213d34fee1353bfeaab4c9fe757a20fe4c4d2cfdf7446dfda74498fd685241fd531c85fd524285fd4d8883fd4aa800fd26aae9fcb33728fc6f67f7fc17164bfc130005fb485b27fb25869ffa6a76e4fa65dc9df9a75a3df97236f4f93ac1b0f93a8b88f930b2bff9100eaff9093864f8e44e79f8c26b80f8bd16caf812adcdf8014cdaf79b2d59f77e1e9af75ca1bcf758d3e5f73f96f4f6fd1859f6dc9e8bf6d082fef645eccff5e15758f495f91df48a1354f43b8595f3e60208f3a6a633f3a14563f396b68bf37d2702f378c852f3548074f2df40d9f2cc57fc
  | 7, 0 => 0x40201b803ffc62103dbf45b03d30cdc03ccc69703c6cafb03c2e94203a44c36038c83d90375167a035ea72a03598d3e033b016d03398273032ee77603046bcb02fedb6702f2171002eeac4f02e5144402a02b560297dd02028d7fe7028b734b02871d4f028571c10278fe4402669c5e0264319d0244db9c0237e289022f20ca022ae010022ad7e0022780df021b54c501eb0f1e01b519c701b4661001abdb6e019d90a6018f86ce017e3d36016e6ba1015b33b501511ff9013027b701180f2601126cc300eda72200e87db600daf8f000b358a700a7e545009ef09300850ab70073a6ea00725b410066af55005c1ef800462b68003c59400025285d000d6174
  | 7, 1 => 0x7e57c6a07d9a74207d3e7dc07d06d6e07c668da07ba5817078714170745ba630718acba06fb733606ddffc106d7978a06b192b306abf3b4069979ad069670260695c2d1068ce9a4067f5423066d4dd20653813606520e3a064c61470649742906239bf4061ada350617a70d06175f7206032c7a05e63bef05dad49305d8bf5705d40aa905c2c9b605bebe8205b72c5005a9c58805a12bfb0598ce470587dfd7057639c4056def2105623e9d0549cfda051b6ffa0519a7a30512890604fe647804f10e0d04c8b8d004b8df7304b200d904a67cef04a2887a0491a092048a7b4904851d63045cdda40458f7be04572b0d0434f89304214031041f852204128928
  | 7, 2 => 0xc835cb50c5dafb40c55c0050c360ec50c352ad50c319ff90c2ce1d90c2b01560c2693fa0c0ace360c0824ce0bf2ee4d0bdc68c60ba495230b8e3bd40b81b0990b4bb99a0b3d70130b30250a0b2eb7570b25a32f0b21762a0b0f5a520b0466250b006faa0ad8d2bf0abf19940a885a260a6330950a6090d00a562c3b0a3a99b70a2da7620a2d097a0a28650509efadae09d2b37209b48c5a09ae89cb098fad67097cd86c097050d8092013a409013afc08fa529f08ef869608e2c15c08dff9df08ddb12c08dc7c7b08dbf66208b0da38089b543b0899dcbe08756925085d89430857763f083c9e25083b7bbc083ae3f80821ca5f0819e50f0819a31207fd50bf
  | 7, 3 => 0x1089fdd71082363410812174107e8477105a95d3105a2ecf102e98951029fd32101e8e851005fe010fffb2fd0fd984990fd255030fd0113e0fcb1d740fa0b4e60f96e8510f8f23080f87f9b40f79c0830f5d88ad0f5c96ea0f4f58080f2a317f0f0589290ef8f9200ee5fdec0ee1a9790ec5d2410ec245a40ec17ddb0ebb28ed0eb99ae00e9d3b270e92fc860e77fb720e4ed8b90e4a42ea0e470fc20e41e5cd0e3dc39c0e3768370e1722a90dfd31770df79dcd0dbd7f980daa3f170d9e9ef70d6e5ce70d6db9180d6d11850d6d0fc20d44a1220d39a4c90d2ab2d10d1c5c270d12e8400cfe1a590cfd5af50cef07920cecf4670ce7d0fb0cd76b2b0c9cfc29
  | 7, 4 => 0x14bfc8c214a115d2149637b5148e612114891691147a9d641473cb86147314ea146ba58e145b70d3144be1ce144a0b7314464f3e1440bb2c14226e951421e15d13edd49713e6330813dee89613d5350113cf3d2a13b0cffb13b048af138b0b7a137f24af1379219c1369e6bc135b20631357a6a31349eea41348a91e132dc7be12a6cce1129ee869129b8283127bdd44127035f31260916412585942124ff088123cfacb11ed907311e8e7e811db9d1911a9390311a36a19119a090d1191f01d1172e977116b6eaa1152e453114123f5113f3cb11123093f110d9edb11092e0111066fc810f6720d10ea2a0610e6535d10e4e49910a2a7b610919241108b2438
  | 7, 5 => 0x192d26ab190add4a18f60d5318e928e118e64e5b18c9954118b7ea3118b7306b18b06da218aaec3518a206c718975c07188ce574185d0d7e1856464418429d74183ff810182a597f17fa567917d2d85017b991e517b75d73178956fe175c565e175abc68174c2c581734b97317327ff5171f85f81715d9a616eb239f16cf221216b9d32916aca33516a5bc5f169a56c71695b400168aa1d4168a3f6f16896db3167b6291166be5831663e9551652c794164bff821639d67e162e40e11608085115de48a415caff8e15ca007815a986b5158dbb7b15822cee1577fe28156e348e15690c1f154c37dc1536549c1516600d150ec2aa150343e514f41e6a14c38a0f
  | 7, 6 => 0x1da6ef341da5711c1d9d65981d9823f71d6554501d6278941d5775a11d530ffc1d1d38911d0b20141d0364521cfbc68b1cdaa60c1cd5774a1cbf714f1ca27f801c84e5271c8315721c47ce271c444fe31c3d8c5a1c283ddd1c27a9991bff2e441be92f8d1bc487ab1bbe8b3e1bb6dc0d1b9303141b7e33361b6d93771b68a0f51b39a5031b2fe4401b2137f91b15da0a1b1368fe1b06387c1ad83a871acc83231ab339851aa5fff61aa58c941a8e1b351a8a71081a816d6b1a61f3671a5e7d251a3236d91a3086bf1a2a75d41a258fe919c8f67619c43f5d19baaffc19ac6a8c198699851985d4d8197887501967234f195acf9b19508aa0194c6e8a193ff7ee
  | 7, 7 => 0x216a04a22166ec462158c68b2140ef16212f27ed21289ec921217e71210cbb2120e1f84e20de5b0f20cf5da920aafdfe20a1f10d209df369209d3f94206dbbff2065f90a205d3b1d205cbdf8205b2c7d205a50c12058f374203b5a2d2038dafe2029dae9201c6ad22013f7481ff6cfae1fd7bd591fd4e8f81fd032151fcd45991fbfc7921f949af51f92d1c81f81d7391f7be8a81f7a36b11f5e02d51f4ee5121f098e7f1f0435e01ed1c3911ecde4e61ec77fc51eb18d201ea323cc1e73eddc1e55d3ed1e2290eb1e17af971e08bc1f1dec4c1d1deb71991de19bf01de052241ddbf8b31dda962b1dc421431dbd1c4f1dba94aa1db90d3c1db847581dae04a1
  | 7, 8 => 0x25d60e9825bd323e25add76b25979d9e2580b782255e7bcb253d2c412517ff2824e06d3724d27e1924bf0a8924abcc2124a1c2b324a0fc36246efac4246ea0e7245c077d2459756a2448776324460d57243134fd24256c17241578992413dd89240f33b82402d5812400c3922400757423e6692b23d96bee23c376c423c2653923b5361423b1a27d23a1a038239a5deb238af79523886223237d9557237ca80a2361e4f02360458c23473939233009db23192d7822e6ac3e22e2374c22d4c73522d2abdf22b3fd14229f7f13229650be227b87002279d2bf226f96e72254340a2247f5e2222e0da822294b9c2219c88121c21e0021b48b06219c0462219a7eaa
  | 7, 9 => 0x2a5e5d992a4542e92a2ee33b2a2df25e2a245ed12a1016182a072e262a02e5f82a01aaa429f52f6329e0246229c4d607298639fa2965411d2944581b2937a2ed29218d52291e87602913744c28dc24e828cc44c128bc8b9b28a41d8f288dc168287e39be287e06992870370628311ce1281cc7bc281a77ef2803c9a527c7e4c427c1683127b105e627a6908427a0ef7f279af1f52791d412278f4a6927888f4b27538f1e27502b27274fb3372741bf9a273a97912712da9126da4a5a26b2473b26aa1d25269c8d9e2699c1fd2699736d2697ed692687e3d1267b7b2d2665bb2a26451b6f26403909263173fb26270c9c262403e42619c71325fa8b7625d7d5ff
  | 7, 10 => 0x2ec9a7ea2ec8fb942e9877192e8e2c452e81e0202e64601a2e5eb9fd2e5c2d9f2e3e02242dfc2fba2df6655e2df494572df267c12df1ca722dc5eb562da10ad02da0e3fc2d81be072d70502d2d6b837e2d5a60a52d40bd452d2c46482d1697c92d1506012cfb673c2ceb5f312cb21cd32c9f13472c9e63792c812f9b2c797ad32c73f4b02c7270a62c6d52d92c63da642c5e431c2c5c23702c54be432c43d34c2c28d4872c2587382c18839d2c1023f22c0941f22bfb47982bd5adf22bc22ab32bc165582bac828a2b9cbed42b8c8a472b87b7e02b86ab602b48ca822b43488e2b3696212b3046b52b2d2b132b121c012b02c87b2afb56f02a80367c2a64d668
  | 7, 11 => 0x3305828b3302252332e78b8c32c9337332bcadf132ae04ce32adf21a32826e463281c657327cabc23247e781323ed5a53228fdcf32258692320dc10c31f1902b31ebe86231dd470431d217f331d1fb8131ac9cb5319e8ec5319b8a77315af78e3158b075314912be312adc81312a36d331293573310744a43102e6323101e62530e9cdca30d3cf8930c6078930ae44dc309b6680309005fd308accb2307898bc30737dac306e52a9306228dc305d54a2304f93cf304ad190304ac34d3033796a301b239c30129650300471bd2fd7f8552fd7b8fe2fd0c8bf2fcd65642f8124892f4ce4e72f4659d62f30afdf2f04ba652f03fce52efbf99a2ef40b3a2ee471a8
  | 7, 12 => 0x3741b5a33733b74737157c6e371057ab370bea1936fade9836faa3d636d7a02536cd95ce36bda81636bc899e36ab16f1369213f7368b47e1366bfccc3668c21936625d113642cf9d363bfdcc362a74d53611eadf360404223602d9ee35d9275d35c9734a35a5f93c3590f999358dd70f358cfe6c356ca84a355274ae3546b0f9354469e035436eb0353d64fc352e818b3506e4b634ffda5534d76d8934aa014e34a4802434871feb3441b186342174ef341605ae3414ac6833ed367a33e934fc33e0298a33a7a599339f3670338bb35b3377c2bf33779558336545d233561a5f3348626033215f16332030ae331b7b14331a3d1c3315932233113eb6330b842c
  | 7, 13 => 0x3b96337a3b87870d3b6da3573b6728543b2b436d3b1af2463b07b9423b009a3b3ae65d413ab4b7dc3aa0a4913a900da83a74ed063a6067233a5e8bce3a5366c43a47448e3a4609813a2d59283a2ac0483a24aa1a3a0bfe5a39c76a3239bc61df39a9d87439a7f3fc3933af11392fcdfd392f979e391d5090390394db38d7d57738b7b45a389dde2b38919e57388dd831388d58c638874de53880bbec386269293854ba0038419a99383e2d96383c7b40383b272638236562381b22b5381750df381651b43800f2c437fa629237d5d8ca37d5595737d2f0ca37c7ccd337c282eb37bbd522379b889f3799c9ca377aa12b377350a23767bf0d376449123763eca2
  | 7, 14 => 0x3fdeb2863fb9f92f3fa045cd3f930d233f76927c3f6f3bfc3f6d256a3f676ae03f56723a3f33ece43f1c352c3f126c4a3ef0c7403edfc1c63eddad0b3ed0fbd93ecdbc803ecd23f23ec9ff3d3ec8be073ea334a33e9ff3e53e8c501a3e72b1d13e6877383e60a6713e5c52233e54954e3e4190b83e4000333e2959693e22cbef3e229e4b3e0a7d053dfd70c53dfb65573df818c53df224433dbb47d23da7cbbb3d9591df3d88c68e3d442c253d3653853d2a10ae3d23e1a83d2023213d0993d03ce9fa833cd245dd3c8adde03c6ab5ea3c4920a63c47e6d73c2b13033c27a1333c1bf11f3c0c3d583c0558583bfecd413bfec2b53bd2d90b3bb221353ba31a39
  | 7, 15 => 0x4433aa1a44091cd043fc083743f46fa543e5d0d043e4dce743bb403e43b4e350438d6fbc4373c8be436905d343685037435fcfa5435b19b9434be035433cd803433bc8b94329086e43277ceb4320c758431ab5dd4315ed81430e72b443039ace42fe0aa542e043eb42da3fb142d8d7d842b270d042a5fd3442a31a4a429e351d42955698428ab5b942877ae742714d94425f2ac44257b44c4240db33423b27d64237b70c4236cdd44230b15b42196e9541f7d54641cbf2d741b93f004198f26641986e57416052ce41541f5c4150c3174142c63b4125757c4122d47840dbbbfe40d08fa340bc44c3409d8ea5409bfd2a407b1433406a781a4034da113fe6b3ad
  | 7, 16 => 0x47a6f9a947a5044047953f924794e5b9478b528c478ae7ae47829047476031e8475409a247474923473799a047269a544722fb91471883e646ea1cd946e8493f46d8be1646b96417469835b94691b69f4689ca4546684403465e481c465dd38d4645cc1f46438f2b463b765a46256270462408a14611a9ae460d9ca54608bb7945eee5d845cdb3f145b7ac424590688e456518164564f9a445502ba94549954d4544ab3c4532a8e8452ac1f54513ca4c450b60f144ff9d1044e3bdb744e03e4e44df378844d0f1d544acea7a44a9683344a0ec9444894810446d14a344611d7344609c2d445f5018445bffbb445a79c1445649464450046544411a31443d8ae0
  | 7, 17 => 0x4bbb46544ba3be234b90a9444b84193b4b781be04b770bf74b6bf4594b6743674b6212294b5ac0d24b4399284b30ff684b2eba714b2bd0604b285b424b2812be4b1aeb2b4b0ec4a94b043d514b02397e4ae193014ad88e374ac4a6904aa904ed4aa76ad44aa3620b4a9f2e464a87881b4a73d0f14a6d6b524a6d2f4d4a5918424a43b6a54a40014f4a223b7649fc9cc249f1e2aa49cd301a49b247e6499508ce496eee08494c87bf4936fb4349281c44490e26d748f04eba48d1ef0c48ae5d4748761d9f48716d11484ee3d74846332c482b184d4825a16e481fbc4e4818315748161c62480fd78147f444bd47d816e747ce41d147bfdbed47bb452547b81061
  | 7, 18 => 0x4f93a3cd4f8f778e4f6d19024f59f97e4f44cd924f0e09294f089c8d4f06fd5f4f036c444f020bc44ef6f3434ed94bcb4ec2b0cd4ec230984eb74dc54ea607234e946a6d4e7408034e6eecc44e6ea55b4e5f01624e5924bd4e4968914e3213024e2e8a344e2bbaba4e05b19f4df4d91a4de0d0164ddbe6554dda53ab4dd2686b4dc7833f4db0d4674d8e30d04d63f87f4d5019044d241f5d4d1f6c444d1a4f624d197e894ce3a7e64ccb4d134cc164f64cc105bd4cb51d4d4cb024034ca5291d4c96fd504c7e794e4c75046e4c72686c4c68960e4c6024044c50f49f4c4113744c40ffbb4c31ed644c27d17a4c0383374bf839eb4bef00ef4be12e0d4bcc445b
  | 7, 19 => 0x54296b56541477195413d08053f2cf3853efdeae53eaf9ec53e6830b53d9737653d1747753bbd6e853b8936c538cb84d5387d51b537f48365376a2805369d4e45356dc1253520f635342f5d053266d20531975085318b0d853162f4252c94a1652c5053652ac65d65286a7ae525c31f65244edb1524372a85242af555228d43f5227718b5221bed251efcdd751d5d2d951cc898151c42b9451ba682751b6357651b3bcee51a0c14f519bc83b51933dd551769629515046e85142b6d2513448865113b6f85100d81050df277e50bd0427509e254f507a00435073eea75036a5d5501997584ff6a1fd4feced3a4fe971dd4fe2267b4fc200d44fc15fff4f9fa338
  | 7, 20 => 0x57d7c7ae57d3cd1357c1478657a88fba579f0127579ea3ef5798f5b7579147c25756116d57344c9657297b55572197ed5706f7b256dc861b56d68ed856d613e156bb8c3c569edf6e5692e73f569290b25680373f567a155356796a725674a4365654b911565452375639d0dd5633091a56178bcc5616d400560c76735603c3b355fd9ae555f671ba55e183b655cdcf1955afda8f55a41e0155a3919f559fbcd8558781a6554c07d2553f26c1552bef73551805385509a4d65500c12954fe4e1154f0cdab54ecea4454ea88ca54e6560b54e0c8a854db647454c3da1e54862d0054828233545df86b545b106b5458ea69545781c5543ce251543caefb54337550
  | 7, 21 => 0x5c0772015bf468535be117225bde1d8d5bd70f735bb688295bafff2f5baf00195ba454cd5ba44edc5b6f1e045b6466ef5b1422c45b0b5c275b062cfe5aff0df75abdf96e5aaf6ef15aae789e5aa1dc3a5a9fe9205a9af4d95a85d0505a57b2e65a4367735a40727c5a37cd095a012c3959ef7d1e59eeac1e59db531c59d6b70d59ae90e559aa3da559a1d85959721a24595e213d5942c944593d294a593222cd59125ffa590736b058f9c69958dd9b9b58dd983f58cc9a3858c71ddf58c1030958af5a7158a339d65893a7fe58907d42588bcc825883b82e587c05cb586eb75b585bee0258511442584aee335841c37158400e55583223b45812d4b657fbd6f4
  | 7, 22 => 0x609fdb1e609360d0607e6387607d5c416076998d60560de76034a26160281a45602380a0601b90dc600f18ae5ffef9ed5ff125745fbd4aa55fbc9cb25fb7f5ce5fadf6175f99ad715f87e7855f85afc65f84f7045f7108105f388b565f22ba605ecf6f955ecc9d2e5ec347775eb215335e8e53bd5e80d0e05e7ef6055e71258d5e702ca55e5246255e4f78d75e4eccd85e3fcaa65e33af055e27cd255e0fa3a25e08f0c15e07b0ff5dfa40e85df9d9135de8e5db5dce580b5db47fa65dabcd865da08dde5d8649ad5d5a70955d28f7d15d285faf5d189f145ce249a15cd5855a5cbe2ecc5cba1b305cb421b35c95478d5c8209255c6a203c5c55a2c95c0d65a2
  | 7, 23 => 0x66227c5d6608edde6600f74a65eff94365cc27ad65bf1ae46589304c657539fc65636d60655e7c6765248e646516361e650caf1e65042d7764e0ae6464d0687164b309b964a7dbef6464d46164559dca6452889c6444d9e16421f9aa64045c0363fad21963f5b3fd63f2e36163ed221163e2f32c63a2b99363a00ec4639f944b63723c7a6358db726352e4c2634b6b5b634a486263320dee6325c87a63101bec62e2124a62bebefb62b8d1c26293ca54626a6f4f6240780762303cb26217e2516207a29461f6490261c635b5615b958561589c746150ad3e61487b6c611ededb611de51c610ddff160ed404460d219f960cf035f60be03f760a9e83760a62533
  | 7, 24 => 0x6af29c036af0773c6ae46e336ab77dba6a9190f86a874fd56a766a736a6405f66a5f58696a578bfe6a53d8c06a53a0886a45ff586a42b6226a2b09cd69ff26ee69fd7d4469eee69569bee43069b3840869a78be569a26f03699458a769700cfa696d61c4693d3cee690c4fb66901ef8968fbbdfd68dd81a868cdb71368c165fd68aff11b689243686843d32168298c09680ec24b67d6103f67d17ef567c5fc7267a7d66467a4af046794da4f678e80de678b4db6678a59bf677f7e4b677064b8673dd51a67233b39670d5947670c1aaa670c1a5866e1b70466cc9692667ec5e8667d6d6d667246e6665c0fd4665612d166554fbb664988f4663f9937663a6787
  | 7, 25 => 0x6f2235ec6f0fd7ff6ec1376d6e8bf0156e7f73b86e72e3af6e71c1026e6ddc136e545d4d6e4b11d46e42f7886e3bdc8f6e22c39a6e17dcc16e080ed56e0648336db722376da667d26d91f2d16d8b90256d6b16f76d6abd4f6d5b200f6d2a7b336d23c3316d22a9686d18adc96d12b2de6d11f74e6d0235a36cf0f4b06ce535506cd0a8be6cc420a46cbf49fb6cbec5766cb5f6c46ca82fd76ca39cd96c85067f6c7ec19e6c785d1b6c780cce6c6f32596c5bbb586c497fa06c40bb496c083b386bfe78cd6bfc17016bee20406be1f86c6bd5fea26bd179f16bacc5066b8f1d006b8a50866b8936416b7573746b4f06d56b2308676b04926d6b00871f6af912b2
  | 7, 26 => 0x73c797e473ae8fb773a9b78e7397fe4c738a0aff737256617347b91a733c8c2b73194b0c73186c61730b142472ebace072c98be872c45c6a72b8e21972b5bd0c72a1824a7259957e72511a6a7248ee287243aa53722747fb7220328e721244397207c1ef71fe298a71f48d9b71f392cc71d8d8dc71bfa2437193b3f77192213d7185f40e717509e5716fd06a716d14a17162d277715e1fcb714ebaa47132d00170faf09270c48c3d70ba8e8f70842636708027f6706d3cba706315a47051e78e702d2690702c74b47015d47b701307246fe073e56fdcd8446fcc1c526fcaeaf96fc8e57a6fc4c5626fc1c6256fae8cc16f7c1ed46f65cb5a6f612cdf6f47ce0c
  | 7, 27 => 0x7892f1bb788d20e3785d8799785515ea7813a145780dfd7077d97fb177d0287b77b4adb877a24c8977719d087758dc01770deff17704e5e876fdd24976ecd3e276e194e676cc204876ae3bb276a9fb4576a49b8476a1a2cf769ea5847673d9c77662470376585c797652773a76161c6d7600233d75f0f25575e6b60375e4624c75df4c3775cbf3ae75bf315175a45c8f75a291bd75993282756f5f0b7560563d7557495c752b597775185e437516ccc874ee2e5674ed894474df3c6474c0cfb874a10eaf748ca523748a3808747445fd74742665746a3c03746247c6745e10e57450ef88744b233c7430af5b742bf2db742320b474182d157415fbf573e3dc9c
  | 7, 28 => 0x7ce758b57cd3f9167ccf6bce7cbee91a7cbc9fc67cb677ac7c93bb497c807ce17c7ac5407c741c8f7c6acb837c60a1387c5d5bca7c41281e7c233dd87c037f277bff0b6a7bfd5fe57bf88b677bf514147bf2cd427be249907bc249377bafeeb17b9e4d777b94447e7b8cad777b68b4f37b538db47b366fce7b2a4a217b2747c37b215b757b1919e97afbd9547ad376297abbcea67aa5793f7aa04ff67a8aa4f47a6d1b007a4e16487a3bcf177a2105e07a008c1d79e2a90679dc322079d274fe79c71e7b79bb99e679b5021379587b9979572cd87949bcc1790d6ae578f7665378e9001678d4511478cd75ec78cad40378be75cc78a94eb8789fd840789cbeaf
  | 7, 29 => 0x805c76db805a51cf8059102b804c5aa38046e98680430789803cd562803c0fc9802ad934802533c98016ca758005cda17ffd55187fe61f367fe1767f7fdbcf677fd609037fd268037fc47fb97fbe68c67fbb106e7fb3b13a7f8e61347f8a06e27f892ac07f7c14957f7258457f546e5e7f3479cf7f239f717f1f214d7f19fde47f1917c57f18aeb27f057d277eea4a887ee503647edbea267ebe417c7ebbd1767eaad6a87e8cc7797e7936b37e6f5d317e6ea0617e6b098c7e529efe7e2521d37e238e727dfced737de435627dbfefbc7dbed04e7dbcc6c27da6fe7c7d9f58247d8eb6b57d86fbc97d75a8a47d66a5927d51e64f7d3231e77d06a9bd7ceaf628
  | 7, 30 => 0x840de2cd840d5f388404120d83fce39383ef7ca683e064f883cea40983ca7c1a83c1c26e83bf9d3083bdf8d683b886c183b1ba6f83a19f028381d56c8378e95d836cbc2e834abb408349df17833d806b8335c4a9832b10e98322e2f7831e6b1383186d5082fd898382e19f2b82de982882dc824982da497e82d74c9082c1dbc282b7d00582b7457e82b067ed82a64c4a8299d2e28265440082542d6c82487341822690f981f6e80281c8142881ab8bad81a05658819885df81676fa38160ae5c8147b63f8146221d812fa48b811f7aaf811e6398811a24fb811612b2811017e280ebb40080e599dc80e56ef180e1d98080ccf98280cbc43d80c561378099d801
  | 7, 31 => 0x88135d288806cd1f87fa127587df678b87dcd4e787d7267687d2447c87cf518b87ccdf0187bdc56e87b6d5dd87a77152879bccd5877fac1d875f2e22875c0ce78749606f871fbf3887125c2386f8b45086ce1ef986cb20d886b58f448694c4d18691f624868db83e868cb1188655fce586484021863d68018630c9f08621fc83861697d985e8313985e2a16d85cd1c1385bd867085a954c385a745778591cbce8581456985666b73854d7fcb8544fe2485439ec2852ca150851a5edd8518f4ed851546e18514a9da850b341a8502ffe184f1b78584e6681484d1534784c5da8e84b4421184a3b08484a336d484a323a58480bdee8450fc588426d1c7841ed7e9
  | 7, 32 => 0x8bd0db288bcfedad8bad8cc18ba56b9d8ba4df798ba199078b9b32c18b95a88d8b8838768b73e7308b5c2ddb8b4d6e548b49570e8af9e0a38af6bbe78aba2c808aa029168a94acb58a8e67d48a85cb618a489eb78a343b838a0a24048a02514489f01e6889e33fb089dcd79f89d5295489bd57ec89a4b36d8999698b8995698f897d8e7d896cfed4895f0d408958c85f8957d02e894d1fbe894c851189447cf7893ec096891a42988914962889066f038900634588fd51d188fa31b988dbf56488d8c4f288cd939888c8994f88afea8c88a6994d889f0c288897aaeb889503cf888f4908888793b8887a56398873edaf88606b0a885e1e4388508f9c8833630a
  | 7, 33 => 0x8f7e52208f65711b8f5fa09b8f4561108f3271f68f0723fd8f04df418f0194ab8ed958eb8ec044658ea37ee88e9bd77f8e8fd4b88e8be2818e80ed668e802aa08e7cad3c8e7933f28e6b93ba8e3009248e2b003d8e244ec88e2137568e1599e68e0682918de9a22b8dd8f0db8dd1f33d8dc57d648dbaefa28d853d788d7dce828d6947e88d624c058d4619d58d17d50f8d1721858d105a4b8d076af98cfa52098ce4d9ea8cdfe1da8cd82ba08cc3ded28cbc930f8cb8dd7b8cb4f6df8cb46a808c9aebba8c9949928c894c468c8368dd8c818bf68c73a5ec8c724dcc8c629f458c6137e28c4607438c2c2f648c2c07628c0908428bfb7e1f8bec93fc8beb55ff
  | 7, 34 => 0x928a28be927de337926be1a39268ff8292628bba925e44659258e7a1924afca1924776329234637992310c4d9221eb859215f85b91f77eac91ebaf5d91df81f391d74c9891c6c4bb91c4592191b0e21c91b00efd91a8558f91815088917c316a917bedc69175a8e5916987ed915c93879158b153912aa63f9111ecf3910f20729105c45491039db290e93cf290e717f490e6308690e0ac4f90ce9ec890c5a86190b296d390a82a969082b87b907e9bb290795aaf906d45619063d1f49056bf289050e587904e58b0904c5d22903ceb57900edd67900a9ec69000a69d8ff4c1ad8fedba878fdb4c008fd33c9a8fcd231c8fb7c48e8f9b29e68f8d46918f862044
  | 7, 35 => 0x96c61b5796c33a0096b79d1f969b6ec69655e262964895939632fc049631c30296201ce4961f6e03961da7f7960c66c79602c64495ef661195dbf80595b4af3d95b1bb6395b02fb8956683d49564e8ab952e59f1952b79de9516d1ff9515408494f1450994daa1e694d4f65d94c8772394b8c53694b6b38394a443d0949a1429949578599472e8b29458481c9440d6d89428c5b5940d73599400bcb693ea076293e0fba293bf6cb193adcbf9939d85ff938167b59379d5f6936ad47893689b969365b3d29348f82093365b53931094a89300441092fba07e92f2dd6892de7b0592d5c91392cb7a1c92c858fc92c4f0f892a70b41929c4b01929a9ff4928ba65c
  | 7, 36 => 0x9ab6131e9ab4e0199aa0a3eb9a9a33259a6b569b9a44e6639a1f96d19a19941f9a1345ab9a08319d99fe628f99fc6a9399f5d2c099ee7faf99da05f099a95ef799a51f11999f5e02998ec95e99726d0c994c5c9c98ea1f6598d0928d98cf8ca098c947bf98b6216b98a7c27498a6b1ce98872b0b987f90c2987916a29870839b986c77a598693da89859969c985549a698402163983eb6c59834e83e982f73d2982426839823f082980b8f5597fe904b97ef870a97ebca6797e7619897cda34f97c17a9497bd0c1697afa47597a0c0459794f826976527a9976243a39761daab975c9609975b95ca9757b79297417b96973546899734b18b96cec7eb96cd5bdd
  | 7, 37 => 0x9f40d0259f1871a09ef686a89ef528f09eea14b19ecd97fe9ec23ae29ebe726e9eba80ad9e8e95179e819c1c9e5260c29e4f2a8d9e15b6669e02983c9dfa2d2a9df203b09decb8da9de028d19dd13af89dbf4f529db44e509da308f09d96a9699d95dc819d71ebdf9d6d8e929d63c96c9d323c729d1832e59d045f129d01b6ab9ceb905c9ce12fcc9cdf288c9cdd59749ccc7b109cc4744e9cbac1ab9cb6521c9ca8e2059c9eea169c98d20b9c8dcb9b9c538ad49c4602dc9c3a87889c35e4c19c2bdace9c0fa9ed9c0c32889bfcc0739bfbd3a19bf6ff239be893af9bda073f9bc9c8fc9bc8222d9bc70d6d9b60e1e29b5d7b5f9b2a27e89b1fcf319acd35e2
  | 7, 38 => 0xa2d580c4a2d2aa06a2c587a2a2b643c1a2ad9988a2aa1c24a29ab1e7a28ce2fda27a472ea24308cea2396024a237b8afa22feb6ca22d741aa2016fd1a1cba9fea1c0cf5fa19fe14fa19e1ee8a198baeda18262d4a17d0541a16f5cfba16bc44ea169b98ea1672a9aa151d109a1498f86a13a1999a1294b45a11dee6ba0e64c63a0d01799a0ca37f9a0b3da36a0b03354a0b02db9a0aefadea0aef168a0a6e5d3a0a46629a08612f3a083d836a0776875a076e69fa06ed89ea067b586a06349bea03e25c5a02aa1c9a02794a4a018182a9ff4cf0d9fd68b769fd44d1a9fbc810e9fbc48a09fb9867e9fb0e8959f7cea259f74d70d9f5ac9349f51dcee9f4c9b4d
  | 7, 39 => 0xa6f58703a6ea20e5a6bae401a6ba0801a6b37f70a6a63e66a68c2bfaa67d86e8a66ce533a6660099a661d261a659d4c7a652c231a64b5616a6481916a623721aa6150b95a60dc28ca5f9f96fa5ebead4a5e68165a5d5c477a5c59858a5bff0d2a5a19c53a5a09076a58de344a5682fd5a55e633ba55545f9a526d36ea51768a9a50ab0f1a509a7d6a4ef256da4a51228a4a2ecf6a48eb27aa473535ea4729546a46aef94a4663402a45900fea4552c46a454fea2a4446144a44385a7a40f9b7ea3e26fafa3d73d17a3d2d16da3c10e5da3b39e46a368bb6ba361a76ea3593dfda33bf427a32ff4d9a31d52f6a31c5adaa310fab2a2f1b175a2edb34da2d5ce1c
  | 7, 40 => 0xaaf0a8e8aaeea965aad9ad73aad34cebaad32c17aac2681caabdf950aabb9675aab95a48aab75aadaa86a5afaa835fe9aa650533aa5f31eaaa4d9d05aa471273aa3db88baa3548beaa342b65aa0c3084aa00c500a9a62915a98d55bea9773f94a9753048a9687ce4a95faeb1a95566d5a9306afca91d0c8ca8fbc58da8ef159ba8e769faa8e50ba1a8c6f30ea8b12c14a8ab7ef9a8ab4049a89f390ca88a6f2aa87a6be5a8622525a85f0cc9a8542dd5a8515afba84330f7a840e5b1a835c0e0a831d6c6a8055d48a7f992c5a7f3f862a7dd3d04a7cb52bda7cad120a7af02cca7aec913a78ba73aa789ba0da765857fa747a543a73d9c15a72ff864a72f1b86
  | 7, 41 => 0xaed22343aed0e38eaece4e1caec3bfadaec1be13aebfbf74aebeb821aebe7fa8ae95694eae8949a5ae81e2a1ae81442eae6bd0eaae5d78a4ae5b2fc7ae38646bae0ef580addc3cb7add95a00add76497adbe9f2fadafd6b7ad974013ad888eb6ad883a83ad6f3795ad5fb47aad29947ead24d484ad239dcead1c7d30ad1c2467ad178e4dad13d4faad0df7adacd28f0facc8b775acc50af8acc48ce7acc42bfaacbb06cbac9f7709ac6c8812ac372e78ac29b141ac229a13ac21d314ac156d32ac0d21a9ac07da8cabfe8c6babf898a2abf7d021abe7779aabdb8addab89b44cab61788cab5fad8cab495fe9ab489365ab21c2c4ab1ad4f1ab188ee1ab161e0e
  | 7, 42 => 0xb23d1bd2b2384f59b234bda6b21bec76b2142571b1eb7658b1ddf5afb1d1c880b1c5136bb1bb4d05b1b67992b1b1acdbb1aa589ab1a90170b18b32c2b14c383fb1307bc1b127e8a1b11060afb1031e37b0e8fb43b0dcd3b6b0dcd364b0d26241b0c6a37bb0c4f22ab0c17448b0ac9ee0b0a34d30b09fd4cbb09b87b1b099bdd8b08e757eb07fdb42b0704e66b067f670b064fe71b06353a9b02fc370b02b0b65b02abe4fb013c996b01097ffb0077627aff00445afe6e82fafbd1f5fafa2aebaaf8bbb2aaf7fe86eaf777a32af72d31baf6ce166af548bc5af4d30a3af46616daf45afeeaf3b066daf044f63aef93d60aeeaab5baee6ef2aaee0bd9eaed6c6d3
  | 7, 43 => 0xb76d34aab74f2debb749f525b74389c2b73e32bfb717c4aab7136381b6f50fffb6e3e77ab6cde97eb6c41c3cb6c342dfb6b2272ab686afd0b673170cb65f2d36b63036beb5f5dd86b5ec2bbdb5cdc36fb582866eb57e8be6b55e1826b5560211b50d3979b4dd6947b4c77e7bb4c16f1db4c13048b4c08e3cb4b315c9b4b1471eb49a0e12b47ed21fb473ea08b4647359b4594ffeb45810b1b455c2f0b43d5ad0b42feab9b4273971b405500eb3ef0400b3e5fc0ab3d4fafab3a6205bb399837eb398792ab3839e09b37a0a35b36f36fcb3680c33b35f0873b34114bdb328fcf1b2fa9166b2f4beb4b2d2a895b2bbd1eeb2bb1ba5b2ae3ab4b27373cbb25a31d1
  | 7, 44 => 0xbb3b244bbb2ed8d7bb2e07d0bb1de44ebb16b4b8bb02114abaec5381bae14d15bad6282abacb737abaab998eba88853bba7cf159ba77654cba6dd968ba5c4cf0ba488d29ba3b5ba8ba2a5da1ba16a55fba06a559b9eea2e3b9ea3557b9c84f69b9bfcdc2b9b19940b9ad9150b9ad4b75b99dd1beb9855600b9830800b93e71bdb931e5ebb93101a6b92b3997b926c116b8e89321b8d56787b8bed246b8bbff0fb8b63c26b8ac05b8b8ab55b8b8aa1478b8a4aceeb88c177bb88ab407b86ef757b869a364b85b3496b855b646b8502cc4b81cdc83b8068de8b7e895cdb7d8c7e1b7b4c547b7b1afe0b7a20f69b7a1d600b79db295b79b9d43b786ace5b77b56a7
  | 7, 45 => 0xbf9ec203bf91fcd0bf835297bf5250afbf4a0935bf1af8b4becf65c4bec69cddbec37e7bbeafd096be9c0658be8e4e59be8de401be77d32abe5e0f4ebe30fe2abe2d8987bdfed5fabdebce77bdeb2c96bde85135bdd9f0aabdd6ad2ebdc4a723bd82d5bdbd810c4bbd7640ccbd758a18bd44bb7ebd14d8e2bd073e8abcea92b3bce2d9f8bcb5ad2fbc945b81bc91b9a5bc819cbdbc7e24a5bc66ef82bc4a2129bc463a72bc44a0afbc38dcfebc2e9b57bc246b44bc19814fbc190613bc1546afbc115de8bc08f2dabc03519dbbd5f1f6bbd31adcbbccb71fbbaebf8cbba991e8bb994c84bb905b4fbb8fbda9bb5e4fcabb5e49bdbb5a466dbb4a5db6bb467997
  | 7, 46 => 0xc2f77cdac2ec2709c2d4d0bac28f2ed8c281bec1c281869ac2740a75c257ee07c24ebe90c21381c7c1fa69dbc1f48217c1f114cdc1f102eac1ef612cc1d46369c1b48e7dc1b1e8c5c1adf9eec1a8490ac1a34b96c194ac71c192d092c18242e7c17b78fdc1749118c168919ec14e12a9c1388d55c133ad19c11cc566c10f5f43c10e602dc10986fec109348ac10848d4c0fcb5b8c0fc5b94c0fbf03ec0e0d8f5c0de5671c0dab8d3c0d63e63c0d4ce56c0c90f99c0b29443c0b24df2c08eefdac086b3e7c07d355dc07bc9c6c0755a5bc03d6de7c03cc6bbc03341bec02adb0ec0260860c01d5982c0104a86bfeb2ee8bfe92dd9bfd4ff32bfaabf5cbfa47a7b
  | 7, 47 => 0xc76e83a5c7504573c743b616c728004ec71b2dbdc704a2ffc70237c8c7006363c6f9e5f1c6f4501dc6e75b74c6d79fc9c6d70a69c6d63d5dc6c841a2c6b92d9ec6b2244ec6b0c3dec6af3317c695fe83c6927135c6829db2c66dd0f5c6440f1ac6419459c63d5884c6315a44c61eea4ec6128215c6005330c5b45216c5a6531cc5874c1bc5555789c5538a2dc53adcf8c529fe4fc52758adc5166a2bc5116e2cc4f21481c4eac08fc4ea44c6c4e814ffc4cc9260c4c8f699c4a385e4c49030a6c48ed7bec46d9004c46b2ddec45d6497c459b73fc3eda520c3d73c5ec3731ed6c3608e1ac3601b2ac3460ae0c32002f0c31a2909c314a9f8c306b21fc2fafa3e
  | 7, 48 => 0xcc453f00cc1866accba6c5cacba28611cb8e82f7cb706438cb5ee674cb5ba59ecb56eebbcb51c617cb3cb917cb21cfcbcb1fcdfdcafb9095caf9ac30caf033bbcaed1d21cae50410cae15587cadffd58cac0ab5bca9aec82ca79edcaca5da5a6ca489d0dca1d13afca125880c9d5bc6ac9ba526ec9aae1b2c9a49cd1c994a066c98d9afac8fd0eabc8ed8957c8ec10f6c8eab6f0c8e54f44c8e37f5dc8ae8308c8a9f2b5c89ccfa6c865edf2c852a191c84f7fc9c8462df5c83d98b5c839b02dc830c9f0c81dbb0fc81831d6c814f69dc80ba1cdc7f80681c7e7166ec7e60d27c7d0b172c7c213fbc7c13711c7bf2d42c7a96fa9c7a2258ac780a010c76fec33
  | 7, 49 => 0xd056d344d054d2a5d052781dd04a74fad047dc13d03b5af9d029320bd027b8dcd021a31fd016ddcecffcf14dcff582a5cfde2d16cfd71f76cfb4ea6bcf99c780cf87321acf81b432cf6e674acf6a0422cf699dddcf5b76b8cf2ac8e0cf278b49cf1e4444cf186fd5cf0f1ec9cef41f9dceee8233cee25172cedbed26ceccc1d8cebc2c68cea40c17ce773a31ce70a25ece5bec60ce55f025ce236fccce1d0d64ce1862abcdf85cc9cdb00842cda6cd9bcda2c50fcda08527cd86ae3fcd7be1e1cd68e46acd64ff81cd5ca1eecd2b834dcd217d36cd1e5f9fcd160209ccfa4a0accedd057ccdede5fccaa8410cc91dbb5cc8562d5cc7ae1c6cc5c5a27cc4a4b6b
  | 7, 50 => 0xd3ad9db3d3a5e260d39f5047d39c4f63d39c2b9ed38a4a2fd377781dd3773cd5d365a847d347b52bd342e559d32d69c5d305c7e6d2f62763d2eed890d2eaf039d2e18abdd2c9b7a9d2b9af4ad2b21d22d2aabd72d2a192b0d2993f38d25af86fd24b747dd23008d2d22e3538d212992dd208b600d2085ef9d207f709d201a303d1e93b11d1deed71d1de21b2d1dce080d1d324a3d1b6c5b2d1adb86dd1a2f900d18e7e7ad1897b24d181672cd17b5c15d14ff79ad12de1a5d1143887d107817bd1077428d106f1c0d0f9f2e2d0f8086bd0f686ecd0e580fdd0e31c17d0e16f9fd0b55726d0b368b6d0b0b45fd072fa3ed065e344d05e714ad05d6a24d05b258d
  | 7, 51 => 0xd8d122f7d8cfb183d88a8b37d85d3f4dd859a852d84ec422d8018b27d7e2e016d7d40d9bd7b85465d7add915d79c2651d7982294d78ffe98d78a3b0bd77db67fd75cc893d728dc06d726f36dd71b61d2d7163866d70510fad6da5928d6cc8688d6caf005d6c1b69bd6ba4005d6b3e7b9d6b2884dd68d4c1bd6779cccd674a66ad63c81b8d616c04fd5d5e635d5c67f50d5a26115d596d2bed58d49c9d554cdaad5418914d529f395d510b5c5d50ab0ddd4fea7d4d4ec714fd4bbe499d4b8f563d4a54406d4851ae1d457ff1dd452f8aad44a5d76d449238fd43b1f04d435f714d40ed61cd40ecd18d4006f60d3e8aab8d3e2fb72d3d8b89ad3cd6f2fd3cd3c27
  | 7, 52 => 0xddc20f4eddb8415add73fdd4dd635e21dd623998dd54b5dfdd4caedddd3e030bdd35efe0dd292de6dd243018dd197fdedcdc5b9cdcd49e96dccf8cb2dcbf1e18dca20690dc801079dc739cdddc734e89dc16c2a3dc088f43dc01c559dbe0c1a9dbc9268edbb03affdb9d5b1bdb999280db8d9255db8b2e63db78e14cdb6ca6f7db637e6bdb5f8351db578565db21bf05daf70f41daf3300fdaf09dc2dab835f9daaa0d4ada88bc5eda834fdfda6b2e4eda5115b9da3647e9da18906eda17e2ccda1150e0d9c6c325d9be417ed9a24820d99ac651d95c60dfd93ac513d9340220d9285461d91e669ad91c66ffd90a05a5d8f70cd3d8e0a01fd8ddec04d8d68af3
  | 7, 53 => 0xe1f4a98ee1f2b972e1ee236be1e5382ce1e17512e1dd772ae1c0014ce1b918a2e1b5f254e195d10ce174ec52e15cbff9e158f235e157096fe1502ff0e14f30dae13f79fae13220d5e12d4f15e11a5101e0ff0504e0facf50e0f364f0e0d7f499e0b39e94e0810f14e05e2a2fe05dab3ce05d3952e0443a0ae032d63de016ab79dfef8e7bdfe8265bdfd2cbe4dfaa931cdfa0643ddf681555df5db8dfdf52debcdf483b86df4421a8df196c70df0c5beedefd97b0decf1f06decceee3dec5a67fde92d38cde855b19de5e9cd1de5c830ade5c1b3bde4e6caede3cae1ede328fc3de2bfd43de2b016ade28196ade0288d2ddf251cfddd6bc79ddd1fc27ddd10273
  | 7, 54 => 0xe6252838e6056046e5f6b094e5f39cffe5f1a6b3e5e723c9e5e6778fe5e062f9e5c84b06e5c4c580e5bb8b17e57696d9e571c1b2e563cae1e4e688bbe4a60a0fe4a5dab0e48f0a63e4780ec6e47650abe4733651e45527c4e4401eb8e43b0afbe435826be4211166e416d0f2e40da0f8e3efa998e3d1b87be3cf4fb9e3c4cc07e3c48f05e3c07f8ce3b83127e385fa4ee34cdd28e346041ce342401ce33c8db1e319b90ce3158babe30525dbe2f96dfae2f5f096e2e98c4be2e6a088e2bb5ce8e2b55fe4e2a2ebfbe2a1b79ae2a1a7c8e28a40ade27915c5e2545274e2396ecde238e3bce235df7ee231d397e2317988e2222272e221c922e21bffdae1fb8fee
  | 7, 55 => 0xea2a0f20ea297312ea155b8ee9f961ade9f73482e9eae718e9dd9122e9d1cafce9c441a6e9c242c4e9bf44d5e9b71186e9a74482e997a16ce9931422e96db91ee95bb665e950ffe7e94edcbae94ac208e92a7c86e91b04cce9083322e8e8ea4be8d880d6e8d3fbcfe8ac40a6e8aa7fc6e8918802e8905076e88ce67fe8590283e83c8e3be83c4504e827bc8fe816a592e816a298e80916a5e7fa02f2e7d35148e7cae636e7af7646e7a330b2e7a1f404e76204e2e75bd7e2e75271d1e750c3efe74746a7e7447a63e7296a62e6e71e32e6dab409e6b31ef7e6ae01ece6adb5d2e6ada6d3e6858648e66dc160e6675ac6e64c18f7e644f9f0e6400815e63d60de
  | 7, 56 => 0xee907e9aee8c8905ee82eff3ee7c0b8aee75adedee6f161aee5a64fdee5a1b30ee57fa0aee392d76ee1564eeee1032aeee0fcbaeee0986cdeddb8b55edd9b64dedd6a083edb2f023ed6362bfed5dce4aed37748ded32607aed247bbbed1faf0ced088725ecfb19dfecdcf246eccb8e4beccad7eeecc788e4ec9ca9a5ec9adbffec755780ec65f118ec64e372ec545cdaec3d2dbeec2ae6d5ec14ef58ec104efeebec112cebd989e4ebbd6d80ebb69fa1eb85df52eb803f3eeb571211eb567721eb548837eb4dbe4deb4d4423eb4acbcdeb37a202eb218d33eae3500beae156a1eae0a57deab31e45eaab065cea99603eea8fdc8eea849342ea7a909dea7155e4
  | 7, 57 => 0xf234c03af2315e5ef21ef25ff209ac01f1f6a3fef1ca4bd1f1c57a6ef1b60de5f1a16cbcf19656d9f16a2fa6f1686856f1675fb3f13d0ffbf1361fe8f11213a6f10f2b1ff0da4266f0c1c358f0b82bb8f0b3cae2f0b29f6ef0a95959f0a433faf083c278f082adb8f0753b54f070d554f057ae7bf0534a99f047f0b2f03e9f09f02258baf01cf0dbf00f9dd4f00f7e28efedc7e8efdf3a63efc0308cefb89d4befb2fbacefa3afcdef9f57afef8c23e3ef79fe9aef6b998def5f14f1ef44cd6aef38cf5aef2fe681ef24af82ef246fdaef0d9285eeee9580eee5a4e1eed01c90eeca0b42eec40ff3eeb9c07eeeb82873eea956fbeea68227ee9ed7b0ee96c37b
  | 7, 58 => 0xf6d300c2f6cafa44f6b57717f6b0fc09f6997081f68bce75f6642105f65f427ff64bca9df6289dbbf620285af61bafaef611f6e7f60fbdf0f60f5197f6060938f5f98e3cf5e26ac4f5bc21c1f5b5d4acf5a88b62f59f415bf59d77f7f59ae6c0f584135df57c9fc2f560c847f557a31af5415c41f53c64cef5385c8cf5370b35f5219738f4fa8067f4d6e3c3f4bf6271f4b7691ff4b34dbdf4a64a95f48fed65f48b9917f47e348cf42884eef423d55ef421b0e4f40e0cd4f404e471f3faf211f3ee4b26f3ddb378f3b80d82f3a678f4f39ecd89f39923d6f38802d6f3853051f36f7802f33850eff32bc0e6f278679af270d97ff261849ff2596c2bf2517ccc
  | 7, 59 => 0xfc337005fc1c0cd7fc19eb1bfc08aee5fc05a016fbeabbd1fbdefd44fbb02560fba5da89fba053fefb9dd9a6fb6f1fbbfb4ab8affb4834b9fb274926fac1f39cfabb7b5efa9124ebfa8dba05fa8aa873fa5fd0b9fa443936f9fb775bf9f5b9eef9eb7dc2f9eaf6f1f9dcb857f9b943a8f9b3c80cf9872fbbf97b95c0f9473db9f9244fadf91b6819f8d2f2bcf8c3fd19f8ba1f21f8b84e95f8b2fae9f8b0438ef88ebb96f88e71b8f8872aa2f85bb309f855edcdf83c594cf832e117f81d1880f806af16f801259cf800f6f0f7f92512f7f4d772f7e988d2f7e8bc09f7e18d9bf7deb01ff7a90469f7a4e098f7969650f74f9eaef71208fef710012bf6e7814c
  | 7, 60 => 0xffc24ae0ffad4f0affa4cd63ff96aaa1ff920441ff895d0fff3d6dcbff305467ff1ab572ff0953a3ff02f2e4feeac38cfee8fafdfead63acfe9f6d7efe99b856fe9172d3fe90d461fe8667a8fe757a20fe71171cfe5a8ef7fe446382fe33227cfe2f3c96fe241d2ffe1df0adfe0a4863fe05fb94fdec6777fddf2910fdceaa2ffdcb56e5fdc3575cfdc0830afda3cd63fd9f8177fd8ef14efd890b08fd835096fd82b236fd7fe303fd6d33f4fd66e094fd661e87fd3d6fa5fd11cdc9fd1128f4fcfeb7c4fcf80229fce77921fcdd0c0afcdc051afcd31475fcd12208fcbaf5defc9ebf41fc9bfcf9fc94a69dfc86716bfc7af5eafc7045fcfc6b8488fc64b4d7
  | 7, 61 => 0xffd86ffcffd6753cffd1be59
  | 8, 0 => 0xf2c21390ec4e3590eb8ce0b0eaa8def0e6f364f0d2b6d5f0d0bcd0f0cd76b2b0ccbb34a0cc835e60c6122900b1fa5300b0466250acd14a00ab8c1990ab47d0c0a9ff33e0a8682e50a76f77f0a1b2f5909c074d0099997f408ebb1c0089e5611082eedda082ec85a0820b1fe07fe429307c71ef907baa29c079005a10787f53e076b9df5076984ea072ece3306fb733606ea94d20697c630065255c9061ada3505babcd8055de4cd050e399904eb14c404b12887047c529a045c266a03a7202003990875039086ce038b837e02eeac4f02db0ed302cf878b02ba284d025cd0870232b861022beda2016e6ba1013143860101f1f200aa4bb90093fbeb0066af55
  | 8, 1 => 0x1f88973d1f45f88c1ecf60e01ebeac0d1e89ae6f1e762a731e6170631e52c7bc1e151ad01d9823f71d6150f01d0dc38c1ca951811c8d9c291c2bb17b1c040c071b7d41671b4d3f551b0674a31a8610321a816d6b1a258fe91908cf1f18eefd5018dfd7d518c7225318aaec35189f9fb9185ece551847f33d18415b6a182f2deb17ff4bcf176dc61a1735a80f16e3d3db16d3935a1533ba4b15131b18150ec2aa14e01fcb14b69fc9147d4bac147474a8146ba58e1455233413fbb86213a53d6b136531fa12b5b6bc122c844c11e8eae211e4b93411e47d9c1147ecda1132dff510f09dc510e583f8107fec2310333ffc10124d650ff3de390fae88920fa16756
  | 8, 2 => 0x3117ffb330e024163083d80330833624305fae1b302e58b22ff5e1442fafa8e02f8e8f4d2f73714b2f3483ed2ee7105b2eb006fc2e6398882e42e6322df1ca722d9138982d33f9752d0d46bd2d0a40cb2cb759942cacef0c2c3f529e2c3b72f42c0a27d92bfa44df2bf4ef9d2bda88122b2d79052b0e83a82a7b9d122a2e7ee62a2e64482a2246d82986f63b297d23b629092b6b28f9a02128cee89328c867cf288b4b632817c88727a0ef7f2732f2a4269fb67f25d2ef0025ce4ee525add76b2592e8422559cd312515433d2448920123909292230a1e75222df8592215779e21c55bf621a4c6a72168dba0214e8c0c20938af6208dd8be2083415920635ecf
  | 8, 3 => 0x41b5516f41ab531841672d16411bed5741181946405975404034da113f54bd343f38e3843ee7f0a23e60a6713dd5d5d53d9591df3d8e844e3d541e1e3d1aee6e3d0909fb3cfb59403cf1cf703c9e07e53c88bab03c7912313c71d06c3c4e22943c2235d83bdcb0373bc112c23ba9610e3b1014283b0135d93adfe42b3a547b843a2aa19239b9740939b8e48e3979907a388d7388386ffe9837f559d337c9c3fb37341bcb3727e7be36fcf821367e2d8c366fe84f3668652d35d5172535489a2a353c0c7f353b2792352a2743347bbf683392d31f33436081333a6565326d998b3247f56c323885a73235086e3229bb8f31babfa6318c9d67316f6e0031461a10
  | 8, 4 => 0x510537f450b2e07b506a32b9505e21d74f52fcd24e92dc5a4e9130f54e740afd4e7341864e5924bd4e2bbaba4ded082e4dd2bac44dceb5854d9e35834d73fffa4d5aa7734d0962354cb10b1a4c84a8664c68960e4bfb90ec4bec0dd14bdbdedc4b97dca04b770bf74b6e49b24ab951ba4a01d25f49ea2e4849a72e4849a27765498cddff48be5f6648a7cd4948097d0047f781f847e02910478cc9ec475409a2473799a047242b2046b295b0469e2a3b4691b69f466943b9465dff8146572a774609b0a345bb74dd456958aa453fd8c7448962ae446e740b4425aaaf4425a29c43fa394d43a45cc64398d153438f8170435cf6d64358ded542c1b1d9428efe9d
  | 8, 5 => 0x5d1aa7b05cb83a9f5c8ef3415c7785ed5c1ffd945bbf867e5b9905c75b96f8ba5b6fb8c25b4f34d05aed17a95ab09c6d5a8553de5a6b63795a624b4d5a5e76ae5a3d661c5a1ea5f459ec566d59d6b70d59a30e0f596e25185967a131595888665903bea358e0a96458d6423558b6b6f858297c2e57a7e989579ddafa57558e4f5742957d573dc8ce56d8680856b75c3e5657a5ce562e68c0561ca42055db874255a9cceb559bd678557a1d6b556af7f055360c5055222a2554ff706354e57e97549d42cf5459f7e253e25b6853d52b4852f0ccb052776397525a5ec651f6229451f16b0a51d5d2d951bf642851b779945182bcc0516f2ac751692fb45136fe93
  | 8, 6 => 0x6ccf6a996cb26bb96ca0d72b6c84b6206c4220756bf77f8e6bf5ffd26bbda42a6bb0e3bb6b8a0c046b6b37b66b69641c6b41219c6b3e00636b0314376a38e8966859732868581990681a276d6811789567fe6b8d67de9ccc67b8992067a8b2e9678b4db6677bd41a6707e96a66dbd92066b9846366a48b2d6561cb0a646252f86432ac736413d3b063fddfdd63fad2196358f8d96346a56263101bec62f1635a62bebefb62972abd62645202623b324261b53a8e615360ba60fd3b1f60d1580f609fdb1e607d5c41603e421c5fdc9bbc5f9bb89a5f9ab9845f3eed9a5f3622025ee842765eb04ac75ea9b2d95e5a5d9e5df04c6d5dde7a765dd0ddaa5d49daa8
  | 8, 7 => 0x7afb30307a97eedd7a5ce0897a53ab2779ebdca879942a16796e05217949fdb37917ed78791712e27907f02478fcbddf78d942af77fa2e8177c71e6a77974a1f778435dd775d16b176a17677766bfb757644adbc75d970d3755b89d5754a03a07521ca98751e896c7500ffc174fed94174dea68b74c30bd37474266573b39f127388183c7382700772ace9057296cfd07259957e7203962c71f2019e71d28de971a66edb717749907176150570ecac9b70c7e10670bc622970ab0366706a7b09701cf62b7015d47b6fcd5ef96f1a31866ef8b9a66eb4dbaa6eb272ec6ea337256e3f59f36e2022446deae0596db722376daa9d9b6d9e86056d591b2f6d1c516d
  | 8, 8 => 0x88485bfb87fc56a687fa127587f969cd87db361187766dfb875c7131872939d686af6d4786a2fee986676df9860e11c385d609e585c9ebd585420d498527401084d8724e846e6adc846ad76e83ffa38083df29bd83c1c26e835e11b08304681d82fd898382d603f3825e11d2821253a581f8872181d80f63817a7020816367b681442d79813d9fba813c9c5981327b9880dc6fe980ca20f280ab684780a859318024707a7fe919507fe3fef07f7a16fb7f546e5e7f1f868a7ed093617ebf2f947e0b9a187ded13067d68a89f7cf7e8ac7ceaf6287ce1451c7cd795147ca2dc937c7eab267c6f50277c2945ad7bf9b6db7bec75477bd049db7bae35bc7b5d5673
  | 8, 9 => 0x9734b18b9715f80b96be7f7a9675e229962178ce95e76ab6956162509559afdf94fa4fe794f2c3df94d4f65d949e503e944278939429d14e93c8e8e993894ce8933fa714933170ce92f7f38492e6c5f892db3fb992c354ad9244fcf891fbd15991f21f2191c4aa4691be052b91a6a90d913ebca490604b638ffdc2928ff4c1ad8f9e6cfd8f9601818f4d25cb8f35b2b08e7a213f8e3e17e68e0dc23d8dc2da5e8da911578d5d918f8d4481ca8cf552d48cca7e958ca592208c737fd38c4386c88bea27a18be0b38a8bc88e528bb8986c8b6c703c8b3a584b8afc93f58aa148af8a786a838a59bb0289790a52896cfed4893a999188a1b4e58879300c8873edaf
  | 8, 10 => 0xa6660099a652c231a6136d6ea525d304a52541ada51f168ea4729546a4166dd1a33fa120a3352547a31a4d9aa2c40f37a25f6633a2272630a1e5e695a1b6e9d2a140e4c9a12ea253a113b3fda0ed7313a0c242fba05bb48e9ffe9ec49fe78d0c9fd4a8919f9b3c079f0bfbd39ef686a89ed85f909eb181b49e4877dd9e40400b9e3f26d19e0b503c9dc5bf5b9d76da419d2f2cc09d278b3c9d2056ae9d0e3bc09cfd7a789c94bc229c8c09a49c32e4659c2bdace9c0fa9ed9bf98d4b9bf277de9baf65979b62afc39b474f359b20fff49af766289a279d929a14dea999d4fac3991a135c98c4a86e9885f154987edd2a986a027798147f20976f412f97457747
  | 8, 11 => 0xb59f567bb5462c80b538d07eb351a39eb31c75bfb2f008ceb2e6fa18b2d2a895b2cc7709b2c6616eb2ae3ab4b294f320b26cfd99b2618e58b234bda6b20dfb53b1f5493fb1c31e02b1a04c49b1917528b108369bb0f4c0c9af7dae82af6606f1aee6ef2aaebf0656ae2341a8ae12d086adec450ead91e280ad79c6ebad362381ad1e29afad1063e5ac90fad9ac898aceac7acadcac656233abb70c28ab8ee0b2ab757b7bab07e8e5aaca7a0eaac75e20aabdf950a9fc5ab6a9d812f1a991ac02a98d55bea96a2274a890cb93a881054fa87a6be5a840b80da7f78d4da7c2fbaca727ad92a7167c76a70cbe18a7081445a6d1fcf0a6ce54d5a6a53011a66eabf9
  | 8, 12 => 0xc696104dc67d9e7dc5dade93c5ce18f1c52446c0c50b6418c50964ebc4d36ed5c48b1e0fc44c7708c39ed563c39033e6c346d39ec2e4561dc2a1d1f0c29b8d0fc27a07c4c1730595c14bd24ac14197e7c1417107c125c85bc08e773bc086b080c0514c3bbfc1ab61bf6b07b4beec8e33bee9174fbee785d4beb87532be8f1cf9bdee6d33bd50a77dbc80e4ffbc46ee01bc444cb9bc3980b0bbd44f38bba991e8bb868077bb35860dbb24246aba50e102ba44b8efba2f7d93ba03cf20b9ad9150b96c4a99b931e5ebb91cf89eb884d6f6b8502cc4b812f2dcb7f37ca6b7890a8bb700d2a3b6f5c38eb6e966d5b686afd0b67b7658b645eb3cb5bed94cb5a232fd
  | 8, 13 => 0xd7a9a9e7d7855a6cd755e435d731fe7fd6eec280d6dc05ecd6aeffcbd69676ddd68d4c1bd62807fed5f41864d56d2097d566e6acd4a2c0a5d449238fd41957c3d3d30a50d3a0fd88d2ce0addd2b0e20ed2453f67d22cdd31d2041c16d1e41634d19d980dd18e7e7ad171f5cad1509890d0cd98aed0ac72aed0a2edf1d0998ab2d04c9cf6d01bf624cfe750e5cfe46598cf8e3f7ccee9adf9cedbed26cec95c87cdccf3f0cd9c9155cd90563ccd398535cd0e3977cce0f101cc9528e9cc20cb57cc138f5bcb8c978ecb3f2cf9cb3bfedeca9c7d49ca61fb61ca1d13afc9dccc86c98f21d2c8eab6f0c88f3f4fc853ae6dc818e633c7916cc1c752dc9ec7006363
  | 8, 14 => 0xeb3c7d5aeb0ad2a5eaeeebd2ea479fabea102889e9f84db0e99680b0e98930bce9784f08e9317c5ce8f8fe7ee88a3dc0e7bd71e6e7057277e6f418d4e65f8d3ce6557e46e6532843e62198e9e5e062f9e5bf2ef5e58e05efe4e58491e4a5b683e483bb1ce370170ee2bad871e2a929a4e2413ca7e1ee423de1c61fb0e1864986e183165ee0f9ff72e0027c0edfc645b2dfa49711df2b68abdf1f6cb6dedee97ade6f094addf97ec1dda1126ddd9eb97add0ed021dcfed4a5dccc598adc9d17cadc77dcd8dc70d9aadc4561bddbff3759dbb03affdba40dd0dae2c09ddae2a5ffdaa39f4bda85ff2ada0e4098da0210d3d9f1bf8ed9d16a30d8105caed80db934
  | 8, 15 => 0xfb2ed2c7fb14a8b5fac139c4fa94420cf9fb775bf9b50ac6f9a8d23af96bd302f8e4240cf89f0728f8921239f82e31b0f81de6cef758f38ff74ad286f7338794f6e84759f65f4c12f60a5262f5a464abf5658a6bf4db4cdff4bf6271f4a3e523f42feaf6f376e221f33846a4f32488c5f30d6975f2bfcea7f2b5c4adf2b164faf27c3805f26ea95ef224e6e1f1f54038f1d8930bf1a5eeacf172e479f120939cf112f692f0fafdacf0533a38f0401645efa7ec47ef579724ef508a3ceecfaee0eeae9e4eee9ed7b0ee2bfc8fee11b441edfa156bedf40bceed7b2118ecf4294becbe6c59ec619020ebf3e50cebc455dfebc3dba2ebb69fa1eba6a8b9eb4dbe4d
  | 8, 16 => 0xffda6a15ffc2b8deff51aabaff0527dffea2cd51fe99ab4bfe7661defe32ea61fdb8b21efd9f8177fd3fa9eafcaf20ecfc4ccb7cfbf60d31fbe4de7dfb4a6e9cfb45fd53
  | 9, 0 => 0xf7629b8ceef68c10eb4dbe4ddb956352dada7bebd5895178c9b9d25cb0754439972b607f8649cb3d7a30672770706f8b6106611b5e4e04b8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x60000000028414006c828031800001a155003000001c0b20a6000000806048c0000c420203180001943140a30000310a2a186000002854048c00000000005083000000000a102ec9880b18a801d930016305000000000000002f6504059054000000000014206000000002840400000000708080000000061030000000004203d9100161050000000000000010000000000006000000001c2060000000000013b28002c80a007650805909400ec9080b10a8009946416415000000000046080f64c8058c9400
  | 1 => 0x42060000000324408008c8280318000099058c1300000000019020c004140a048c000000000030810000000006104000000021a20400620c5018c000086a180518000000001051040030a860146000021484048c00000000001082801050280e300000040301460000001150288140082a9060980000000008c1050032a8400c6000000000000004000000009081001154300630000282a020a6000062515018c00000000007083000d825406300000000018a206000180e048c00004a928031800000000012104
  | 2 => 0x102400246000004816414c00000002803100001190180e300003108280c6000006945430c00002088009180000812000e3000022a8080c6000046416414c00008c18a03180000000000c101001800b1826000040500018c00002088007180001884140e300000000011820c0000000018404000101c091800018132006300000000001c204000014432080000caa0003180000000000e1040022a0100c600000000032440c008aa12031800000000109102002324a00c6000052016414c000000000010830010515012300
  | 3 => 0x1b22a01460000620c5048c0000ca20a051800000202812300003106281c600000080a038c00000000007082800003000620000000000000000026416414c0000808a80918000099050063000000000000010000000021440c006ca0003180001154500630000230628046000016514028c00008a2906298000000000061050000c0502460000000000304140003014071800018850505300003106080c6000026416314c00000501c091800001a52105300003288081460000000c8018800000000064080801883040e300
  | 4 => 0x232030146000006854048c00004c82c80980000c4058c53000020a820046000041016414c000042908071800010805909300002320b18a6000062105048c0000629880118000188314c4300000040301c6000000094048814008002c809800010545406300002128400c6000000816414c000000000268818010915012300000042a0246000000016320800004ca0003180000594500230000310808246000006945420c00000000003083801884040e3000020a0101c6000043548304c00000502c829800000040006200
  | 5 => 0x1024000c6000041402028c00000a828031800004005841300003028a80c60000354d4018c00000018a6410000119254063000032803024600004350c008c000040a0a40180000c1300063000031082a086000041402048c000000000010820014152105300001b28a014600006150c008c00004202c4298000149521053000000000122204004350c018c00008c18a0518000188414023000032862824600006214d414c0000ca18205180000000000c106001926400c600000000023440c008c82a031800018830412300
  | 6 => 0x82804400000010d0088000000100031000000015480200000000021220a0000002048800000022803100000004300620000000a2192400000000000001c000002807100000000080a200000000b20a4000000085038800000028a86100000000180e20000000828244000000148414800000018a091000000041504200000002080c4000000054048800000020a4090000000000c8105001900b1926000041548404c00000000028882001054100a3000018a62014600000000030041800caa180318000105520c5300
  | 7 => 0x628144000000144404800000001c09100000004140a20000000030244000000040048800000012a03100000004140e20000000a418240000000020188000000212841000000030402200000008a9084000000041100800000028082900000005350520000000428244000000101008800000012a8010000000324122000000080a0040000000150188000000208031000000031406200000008081c400000010900880000002908090000000520c5200000000501c40000000060288000000108071000000035480200
  | 8 => 0x84a0840000000840188000000000090830000035500200000006a90a4000000094048800000020a421000000043406200000004002440000000c1310800000008201100000003500620000000848144000000054038800000010203100000000080e2000000086a184000000109018800000021a60900000002000e200000008a90240000000c130080000000aa801000000000100100000006281c40000000852108000000282641000000051508200000006200440000000410388000000192031000000020480200
  | 9 => 0x4a9884000000145320800000000086882800003040e20000000a2182400000010903880000001080910000000324c8200000002a0144000000101410800000022a209000000032402200000004a00c4000000115018800000022a42900000004041220000000001902080000055300800000002c84900000000584120000000050244000000081038800000020a201000000041002200000006298840000000c5008800000020a8490000000414c9200000008a18a40000001052008000000218011000000041406200
  | 10 => 0x84824400000010102880000001aa4210000000000c0105000004082440000001414308000000080031000000041501200000002a004400000000002841000001280710000000504c4200000008a88040000000000484140000188031000000030481200000004a88240000000c9038800000022a62900000004500a2000000000190200000000030440800001a801100000004248120000000829824000000014048800000010a05100000003240a20000000208244000000104028800000018209100000003500a200
  | 11 => 0xb18a4000000085018800000022a60900000003544120000000a0a0a40000001494148000000000600800000025504200000000010220400000c4028800000008007100000003544020000000868144000000000404408000020a42900000004548020000000a0a0840000001140088000000218051000000000108104000008080c400000010801880000000008408280000414c5200000002081440000000c102880000002928610000000058c1200000000b20240000000c10188000000000010810000035406200
  | 12 => 0xc410000000002022000000000410400000000042080000000001210000000001002000000000304400000000082880000000000a100000000019220000000004344000000000408800000000109100000000021820000000003144000000000010800000000085100000000008020000000000384000000000840800000000006100000000008220000000d5204800000002c429000000041441200000000b192400000008500880000002888490000000454c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x702c220e030401e10078241c0604838140d06014080b018281208038180a04018080200
  | 5, 1 => 0x260b0684804070781c1a0c
  | 6, 0 => 0x12038460e0b07c440f108781c200607c3c080e870021b0d02428070c86002170b054280e
  | 6, 1 => 0x1b0d42834078cc6401188201e30060bc1a14170b4462c158244a0c150a4500f138980e25
  | 6, 2 => 0x4038281e218382a0c211044640030fc282a078f8163d1e0e0763a040580c39040e03e37
  | 6, 3 => 0x26930284b1288c94491c0b88a48070208e110a050161415118821f1a8d08a440a0201e38
  | 6, 4 => 0x2d0343c1f2c960ae0b0c8603e5604154542a2a104a607070340e52289409e0c079109c0c
  | 6, 5 => 0xf8501663048a0462d310042861158047e07300380e152997c1c222f0b89e082e970b62a
  | 6, 6 => 0x395012381c01cd454058507a69038e8d067060782a6632818c81f060cc280e0f82c1201
  | 6, 7 => 0x68a8967022958161f171bcdc140705062060a024880c089b4d80e2782028152b054d62a
  | 6, 8 => 0x2c824ec081f1d4e8732b1107c5523804283e0f8a4700f290783e1105918b815269c8e24c
  | 6, 9 => 0xf8209c0c258381c083d82c12702f9e882090f03810790f16cf0253b9c81a151502c0215
  | 6, 10 => 0x892cfe6804910ce1f079d8cc2915120c8543f12c021f0718cfa1511854501611104887c
  | 6, 11 => 0x71bcdc38418341e233686c10231281cfe0e35910180c118907601412041c290f8709e80
  | 6, 12 => 0x2393410871c07c1c0c05a18c229049f4460142a104a541c0801c0b0a07c5c080f9382a06
  | 6, 13 => 0x2a1d8287e45878fa071c1f01a112087cbe0f45114e0441c965122a03a20ec370a8041e1f
  | 6, 14 => 0x488388890060c4122a0723c3e8a088d0d62a46024828b148f8968e060801e8d46208702a
  | 6, 15 => 0x4a940880600825165a3c8e02a0c4a024ea01048043e2a2582c80140424c708a038785292
  | 6, 16 => 0x1c020169a0081cb8993283816541c80530974b03910110a8c41a01048246e870708d0c0e
  | 6, 17 => 0x1003828a003a2c405004a7cfe2a3e02c94480681cae2504a7846604e951389b038241611
  | 6, 18 => 0x1482052072a0243e8c42894108e078e49ea5118ed48142b28cfea21c2841c6504030fc1f
  | 6, 19 => 0x60341a5a2591010382083114140a9011606272447038040242a23008a91e09030208c38
  | 6, 20 => 0x909340c0a87cd898538a914234b8505496070d01a0e5321c684404818700d258a42a6a
  | 6, 21 => 0x93c0c65088304023458300c381528156aa520343e1e549e4ae1e4f03950010726c3c06
  | 6, 22 => 0x8a0c16ad062b0123e1506c520d0700418380f910289f2093c1015030a8961506294546a
  | 6, 23 => 0x702168911c12ca82504850a8b3060384606262c8ecb145ac01aaf2f0255c011483c0c56
  | 6, 24 => 0x2105412081c2584614060f812a7110a4543e5b0456aa6040381c1f54a1918063a0b00c08
  | 6, 25 => 0xaa801c0d278241208118f96e010588c1008048555238060c028010491052a806159480c
  | 6, 26 => 0x4950ac071289412ad1c2b0ac310702046b15cae0540e4f994180d12078540e088202a54
  | 6, 27 => 0x522f0181a5dae8a01607944900c5987c1093042c8e21507094ec1e0a0a9604d2f0341cae
  | 6, 28 => 0x702c4656242fd7c0c0487d32160a8380cbd088e01078408e09e7531ad5121f07080b074
  | 6, 29 => 0x11a74181f07030127206818d2016114010011a030f2c1040209e323908d38545b831801f
  | 6, 30 => 0x3611082230f8340c0f068e11608220589c0c3c8804011048e0188d048258616188248296
  | 6, 31 => 0x60f888175e0041e1a071209606118382c38070e01c1507a38fa0963314105e22079880e
  | 6, 32 => 0x70817e153b820f6152b89c4a235f08cf4bd072043e1f3a8845425060380e1e4483c3846
  | 6, 33 => 0x1508c1a3c071042c152a0d81809220540e0c0a8518214578bc8c1f1902c5c415b92c96c0
  | 6, 34 => 0x5834882a63920283f3607c181e119c4020757a788611232687696060213ac7220d04a44
  | 6, 35 => 0x1d271f58c0f151dc1062038181e8446825880c64124684b4c0d00c23
  | 7, 0 => 0xfb48540f6702454d1680245406678199c0908820540666821980c6584594070f81d9208
  | 7, 1 => 0x70b803edf6f375b879059103edb6d0201cd906b6022290a83dae066b0a9aad46987c520d
  | 7, 2 => 0x6502062f0033bddced0a045d82a75ba9d23e04025d0140439c3e0e730f9cae471b7c10e2
  | 7, 3 => 0x18911cc06153f5f8fb12818101f7d3e5f02a7bbd9ea2a15019e8111482100f3790d054f1
  | 7, 4 => 0x3102c702a150a819016540096090301822fc0f3fc0cb91511012117dbf81644030219408
  | 7, 5 => 0x6f348704f150203c2a6a41c4b0614c1608771540c11027985470066f3443e2a0f87c7023
  | 7, 6 => 0x150203e1f758a83eca75401c8fc85050120c04c2410d0150219f080334de077048a81208
  | 7, 7 => 0x8788054f71181a1cd1699221a2a860a80d0b118240c060a82470ca7c3d81ed7150a870df
  | 7, 8 => 0x7e8262ccf04c5462da8a42194df0a33a27120302222068809440060fc0070d968835c61f
  | 7, 9 => 0x34546e2a8d82410790487c220e6f820102a04c6811190f87c18110fb40111808b8e2e1f
  | 7, 10 => 0x2203dd4fc06825ec1472c7c220e048941ecc8f4423a2a08b42384b04b383e1f04095c409
  | 7, 11 => 0x93c2e1e1e93018160172c10100965494542a6a3d9f9069248c3e460f87c232290c81c80f
  | 7, 12 => 0x15020552f971dc232d033c4892c95822540803390ee080f07e3e0915018032920b385528
  | 7, 13 => 0x6e844ef33148a8101f0412068cb97c3854086d02422069907ddad9958d01208988466008
  | 7, 14 => 0xf0a822090fb600c4103021da77880466a08030220a0804321ead00f8a81d348e8959c38
  | 7, 15 => 0x7b84614090307c3e15758182214660202229888a888df1887dca1f91c103ee504cac521f
  | 7, 16 => 0x687d9c1e20bf413380407e56ce0fca647041538de60771910461f0fcddde080fcd9f710
  | 7, 17 => 0x1502c0c2c1007c130a0fce82211654c1f4f8730a488d10302488f67e0aa0d39243e412cc
  | 7, 18 => 0x584620110f8a48cde8e0e012fc0f8e1a10908cf678256787e762a0882054380f9dc1208
  | 7, 19 => 0x118783c0881d04762aa03427f0a69cfc021f6a0a4ee0e9f3a40c09990a8121f0305200e2
  | 7, 20 => 0x718549e25a4bbdca1f85d203f47668a9ef46048d0a80ea281a88df9912e86e422508162a
  | 7, 21 => 0x708181206118241208710a8622a03022940671c15fafb12845c4311892068d10f87c3e09
  | 7, 22 => 0x8e018554d064ac0c776c4686919043c83e2a738b040080645e994b3bb403e4167bd85407
  | 7, 23 => 0xa782054117dd3a042a8487cbb047c01a200b653dc10080f8203e239bc583e098a845cc08
  | 7, 24 => 0x9b8203e0ca983ea477a8bda480e8f1dc623804486941f6fbecee0895b383e1124045f950
  | 7, 25 => 0x82d5c1a2a0302428d0038a81207033900f560447e620daaae423546d0243e25118a59c23
  | 7, 26 => 0xfc39e50971b6412fc15430230871332621f768d2030606c24621f524b822066ed600d38
  | 7, 27 => 0xae1dc10089ac9e202a0a472642a04d6e641115038235a033ac1c2a0fd660e150f3f02808
  | 7, 28 => 0x88538120e7bbdd9c082e87822e5660201220943f4542a0f8c410091548c710480018220e
  | 7, 29 => 0x307e641f04bd8894a0335a92ce048203e483b8185406240243e31035006206ae8d01e1f
  | 7, 30 => 0x88e0100965044107815150220f244dd94da0401abc2a0402012ce2407c28f675025aaef
  | 7, 31 => 0x487cee79768803e2393c41f22503414120996852b31c048180d3b0fbb41c08958342209
  | 7, 32 => 0x244aa6e06031202357748ee7006049dc69230fd7c0d3a908519ef2990a9c81f0a3881008
  | 7, 33 => 0xabb68101112819c4086782412ca0492db42a7d87e8211a04fc3e2a938a810eb2587ec038
  | 7, 34 => 0x7024120976b71e41171921da080884606f60f818160607c8ebf0404d1454068010410f7
  | 7, 35 => 0x2207df0f618820895600920295114b381161043cc9609034c8461e08844195e00825e4e1
  | 7, 36 => 0x1508e2e113b84600c9958a9ccd30fb441110b1bf02b2b6a026c406040226823154243e29
  | 7, 37 => 0xa80180c2a7d81854cf04b28ef37060443e2a03328100d048243e4167469c6079bd920020
  | 7, 38 => 0x67c31ff1c9bae59431b40a81809814e82a1fb387c3e1f8f4c8114f98598120d0f83acadb
  | 7, 39 => 0xa387c1211ac07da63b7bd5ded6904020100971b881c622a08054099bd0c10e73b8468a48
  | 7, 40 => 0xf018520c938a9be09060200c38068a812071550df806950dc0c1f80c1a122a1c0220a34
  | 7, 41 => 0x150343f6b048a811481502088fb75da80cfb04b4c9e11728aa24ca048243e3467bf41829
  | 7, 42 => 0x2081847287104422cd0348e096c8d4646e060fb88548095d84120c6fd19d2388b87c0c2a
  | 7, 43 => 0x150c42a0815031a825a4824460610355b4083c844404804c9dc006670181f401487c1206
  | 7, 44 => 0x881ada1f035800e2a765a45415033c8122a7229054770887c62110f87c3e4b0882410ce
  | 7, 45 => 0x30e1e8090684422790707c3e1f7ccb1a0090a392667704d84d42c1007cf11f088e00c0b
  | 7, 46 => 0x6d0a8222a99018130911c21c62a0349c10076f8802332150a8236e18804541f100a83f52
  | 7, 47 => 0x14b4c0e23adbb43e01100a8700f1a5c458067bd7ee14107bf80c09030304a09b7d443e25
  | 7, 48 => 0x9a0464e079505412df048a9f6081a331a80bb902413126402422779c0241c1f6e35810f2
  | 7, 49 => 0x30459513040a80d64224e6e8fc7533063736dc241a6a80325f0e495b443f10680443e1e
  | 7, 50 => 0x6a025c54f71c1db411b34a0680604595f8090885218117734028cf0349c96da08d541006
  | 7, 51 => 0xf8a9c82a8e831a60d089120d68ba9e423130307c54d40f3d622090a0267406243ec2a1f
  | 7, 52 => 0x6fd0eec38040aabf7365584220c2401ad42a033f229550f044120669b9410627202496fb
  | 7, 53 => 0xa5845f6090407c22d5040184011088a84b730fbf6461f820822e110a825d0441503c7006
  | 7, 54 => 0x220240d1c1529252116738897100abf2b6060f8a8543876d882309058aad62a6c0243c44
  | 7, 55 => 0xb3b683e09a93f2ef030fdd5c680705b1941415019e2230452e0c380fbec1e1faf3e012f6
  | 7, 56 => 0x150205567b04c840db0887e6e08040300cdb00ca44778040223c2a08b2810e3153e270f6
  | 7, 57 => 0x58222cce715e4522a088464e4b27cac3e4172b8c5408a5b4db40c04b9594097e9dc1c06
  | 7, 58 => 0x153fc2a0d698aa0c11b70a8122a1507c101f043dc3ef508cdadcdf1b87c1211b6912f409
  | 7, 59 => 0x18cbef84b65022c623a88aaf62a1a0261e2a04cc8124b7dd5c10090f87e8409048aa980f
  | 7, 60 => 0x8cac3e0687cb40cf60308c2215728c40d3208975b40d2087c0c1f0407dca067f4f2fa0e
  | 7, 61 => 0x18839a6f2a20321e0904bf4281f650d0880866044107911bc418060452c3ed311ccad82a
  | 7, 62 => 0x782468088e8a823731287c717e1505012e16701c54540f8180c1f15338120e0301dc80e
  | 7, 63 => 0x7c3d812caab368100e718a812110487c3ece0abc81c2a75416ac1f118a8f33b163c81926
  | 7, 64 => 0x3c8203ed404bd5a61e0f82054416d539f62a058aa343867839e82a9c82412067cbba4310
  | 7, 65 => 0x153ec0c110f8201323820a410067234d941f0a02626da0887e140f14c446ed01287810eb
  | 7, 66 => 0x8820ef69af8a80c2a0f8a810d3240e0e52b25921d508713b1ca09aa9201808048222ea4
  | 7, 67 => 0x878205209a187c114d99839f2ce04851bf20744e1a60822601f40e15039c70abfdcc0c44
  | 7, 68 => 0x307c137184c180c0906c907c20b538aeb76088243f74a5ce01209048a812081f55c0ccc
  | 7, 69 => 0x6a1c8122aae8203f0d1a05054f00fca4222a043d81d6dbc8543e06153f08808048449753
  | 7, 70 => 0x481a0609258181932400203ed105844230a259e5e2077c1203e09b48183e1fa04b60b20
  | 7, 71 => 0x67055d62568906b4d00a0aaf43104b3c3f2704565eaeb7101852da750241209b2b2812e4
  | 7, 72 => 0x2a021af8171bda1f277b8341209034140d3e0f826f4fa08c8c121f08d9e08f7898441006
  | 7, 73 => 0x758260c09674d8f2090f0a83f5906026da7308922f582033401629958a99f0572822c80f
  | 7, 74 => 0x45f03e060587c5523825ec3e1f1a046400e71bf43e0b958a81a159a8d054141503854ca
  | 7, 75 => 0x481e0a2a04d841c090348a5e770f8262079993e1ec2a150fb061f6f8c5cb04048441262
  | 7, 76 => 0x65506240f03351c809043382ace258d198111c3ec9608088a854ce12cc81209154e2c014
  | 7, 77 => 0x4c29e42a6fc9810090487c820c1182012110f87d9406033f4551da9046af5a71b284a06
  | 7, 78 => 0x990200c79a59e41206048243e09719dcee1f1c07c116904844541503ae419427b8a81e09
  | 7, 79 => 0x407c5506ac044100804826c209089ddea3803b4c23703b90664d171019f22a030201139
  | 7, 80 => 0x7dcf0122a73912c61f08bdc12d00882012086d0a83c1187cadbe140402013540407c3efc
  | 7, 81 => 0x20920136d7e93db378150a80c0c04c42fe077a818231c03b8df61f06020ee0e04bddd848
  | 7, 82 => 0x88054541f895d23806103383e086adb2600e03414161108805a54d998183e2a12bf2a644
  | 7, 83 => 0x75905f17b7b0a82a1f04824100d0a03c0c798288c3f2b0a0d2a74070dc41008030465609
  | 7, 84 => 0x4d5812df0482c1209078182a4104563061f1f3444011048240d190607eed27aeb51c45d
  | 7, 85 => 0x15566f3236804410cfab821c4ca0a019a20920df8520b809dd91231a410124b04825d22a
  | 7, 86 => 0x836020a44a336a7d69150a4121f040204148858203e0e2a07da0770a825b42aad0441344
  | 7, 87 => 0x155a00c01758a846110f0aaf310154af08067d87c100815024114708e043e0608b081041
  | 7, 88 => 0x4c1013327d8261e417c42810779c3403e070883c3e440713cf21104046e20607c188342
  | 7, 89 => 0x48202a089107edc11030201e2aa6021941f0401c460804044124869332923e100221923
  | 7, 90 => 0xf838700e88424542a08b38131c6502097798e0e054fc0404454086887c0c0c0f8a86909
  | 7, 91 => 0x8bd43ed31c12dba77b798810fc030aa541f6842664cf04d5dec1105b38220e08b680c08
  | 7, 92 => 0x4045002a0338c1207048dc0d2704910542a0f8e03e297b8219c1f14b6c3f6f350205542
  | 7, 93 => 0x83906732315006e0086608c3e770f88c3f5b7c88c54080f81a642a7e8240c06959207cdf
  | 7, 94 => 0xfe080c7708d8e680c15045eee3104a01b1b150241008a9551e41fbe0a812110f9e496f8
  | 7, 95 => 0x881e6f0411507888d17b5ae122a0302470ec0359896d60707d9a3488328121f088183ec9
  | 7, 96 => 0x85594401404c5282069807c10fb1a0381211155a9f0097b038280800d82241f030183ee2
  | 7, 97 => 0xc18185425651dcbae20a0aa34d3153289e09100183e060492ed8da04d544723088aa561e
  | 7, 98 => 0x1548eea0f03894100c6a3f2fd2706832724484846081515025b4d60337dda2a03344ee06
  | 7, 99 => 0xfb3a1f3c0a9840f6ba44947c2a7904440098f07c22771510468088e879a02a0351298cf
  | 7, 100 => 0x9c5428e1f033299c0b040aa56110434c54111c600f077abc1817467c0a854d30f820f21f
  | 7, 101 => 0x43425e11b90e00cdb928303e0620b303edf030a9f606a11e455106b37c54fb87d7a3808
  | 7, 102 => 0x30181333155881e14048180c088ecdc3e480a1200d79030442b27070a8543e1548c122a
  | 7, 103 => 0x8cedf64812e14137e8ebf03e0707ba0540e154262808155301211673683ecb0781a0044
  | 7, 104 => 0xfd61baee089e40c0e038a81a0c040a8542a89081de09041e04704118a854146855812f5
  | 7, 105 => 0x188201d867e81b020620880f04122410117d93b68176f710a994db08db9a81f040e02a09
  | 7, 106 => 0xfd8198cab933810087904452083bb89dacc61020695b153f5f2ce7d87c0d76c2018124f
  | 7, 107 => 0x95830226203608540608cc812f820c51ec1515080221104cac281f048243c0f1508f081f
  | 7, 108 => 0x483cef22048aa1310068a852cf66c70962a8007c1c2a04020184b040941809a30264008
  | 7, 109 => 0x25b5d940804c44d52b0f344120d06d3a56f5b534ed0061c3b9941f150a9981f6c3f01338
  | 7, 110 => 0xf82dcacf651501d103c87cf208959100c25680a812da68dd43e73148aa65636f821b41f
  | 7, 111 => 0x833e868087a87c54777a392940b048202a230f87e481122119e41f1507c3e06750e1dad0
  | 7, 112 => 0x8007e7aff0301869826d81a4c11038a854f2151de1ee50f8aae1150407dfa290fc482209
  | 7, 113 => 0xaf54ada797d01c553a04389ac0e154ae922a0f879fa23188aa20f69b34d9c110407ca92e
  | 7, 114 => 0x303194ce92b4c1006bc0223006040e01c2a1281816067d87c1611b3031a6df040268c1f
  | 7, 115 => 0x7208ec4099787ab82a058183e441507c10c924020112b678a8687924045e152870200c11
  | 7, 116 => 0x794370a06103f1da1118b94ef09030382220040a83d0e035b00c0811be1ec0f7b5d9b510
  | 7, 117 => 0x8c02028078907c901f0f8e03eca8e87c221f8304608091c60632380410594077c024121f
  | 7, 118 => 0x15044540908820ee3e800a81c208c07d9921030aa36e204b7c121f150203e071187ea206
  | 7, 119 => 0x8e42ab6118338d9c15bbdac54e7834ca04060304641761502c0c31c36180d5706818197d
  | 7, 120 => 0x7a9dc82097c018131d0f820684b915eda02a850241208048445584040fa4b1012d8054fe
  | 7, 121 => 0xfd5a8b7f9c11022eb8b3441a063b87c700d0401b0a2a710aa5acb0f0aa642a96026282a
  | 7, 122 => 0xa9c64b
  | 8, 0 => 0xfe3c1006150471a08c80ab1987c787f1d8d036302211c5e2b1388c387c0c060f820ee08
  | 8, 1 => 0xc51dcef8bca8a854093be381209036502392c9820220684024138fc96471588088a82390
  | 8, 2 => 0xcb8271406c78440c08ca62f159204e1f16090465e1195a5e2b200604e481396c68200c08
  | 8, 3 => 0x36201009031dc3f8cc3827202a156231b891552c3f95040233008c4024120608e2c1395
  | 8, 4 => 0xfe332996030243e08c6e2c2398c56340c060fe641395150200c09030203f8ac7e483f87
  | 8, 5 => 0xc407f162ac563012080fe30ee77c402720080fe6b1a0804e3f298a04e5c2206cae2b3587
  | 8, 6 => 0x1564c5408cce231b97cc62b2a090881b33890301b2b98a58a80c2a04e403f881562b2408
  | 8, 7 => 0xc68a82379c4e6c0c770362023970363ef397ca9dc119a0fe2b2795c687c5594c38a80c06
  | 8, 8 => 0xcd8200d8acc847200804e26f39808e27358d04653299bc40441206bce580d8c0f8ab2c11
  | 8, 9 => 0xcc07f2b98030232d953b82412093be341209c504454060fe301193cc02311920307f2809
  | 8, 10 => 0xc56231e06049def38e0364c118804e3cef4bcb61f2c2a04e685408c50181199ca0231797
  | 8, 11 => 0xca07f1198cd8ab301fbc818221fc487f2809c4c201206cb8473611156632a1fc61de9609
  | 8, 12 => 0xc88472406cd64c0d890301b298fc9e285590030243f79c6820122a156342206150233388
  | 8, 13 => 0xf84721941501af396cce6f1a11c704730081501b381fcb0232a090402696060fe2b382a
  | 8, 14 => 0xca8272193150472191046343e09a5e371196c78472591156233390ca818ee061561f3011
  | 8, 15 => 0x8e281389cde570e06846203e09cae343e11ce047258eca648ef9b0fe481391036600d8e
  | 8, 16 => 0xce63f2206cc0185477046285587048183f870f82410080352ef39ac3e702395c7c232877
  | 8, 17 => 0x8e641388c98a81011036631590c707c2211c68181208040273477048472997c7844559b
  | 8, 18 => 0xc8e382206c807c134b046731b950404714080fe4c0d8a04c2322060887c5408c901a9606
  | 8, 19 => 0x8e44558dbce6b2b8f84650122ace667102aca07c0c2ac3847361f04e2b3192c68a83e09
  | 8, 20 => 0xce0471e06040a80d8d04844101fc50a80d97c70470e771562c1388c40443e06c7047162a
  | 8, 21 => 0x4847298ac98440c080881b1b9ac6824239acc8aa102aca0203f98c50181209049dc2209
  | 8, 22 => 0x4e671d9404047319b04e632b8c04018558bc407c221f08e2b239a15046979a036505409
  | 8, 23 => 0xc60243f8bcce73198dc40242208156640c08846603e11cc64f23790f9dc3e2a036282388
  | 8, 24 => 0xf8240c2a0301822080fde73406036533811048241395040ab179cc98ab2194c6e4cef88
  | 8, 25 => 0x36671d94cc01b199b036600d9acb8241394ca9dc5579c88ab2f79a5e57161104e34542a
  | 8, 26 => 0xc5e603e1f04664118c0881b30060f8ab134b030aa10113be4c1389048245406c68441211
  | 8, 27 => 0xca07f2c08ca423379a0366337980fde422110302727970452f1b95ca022961fce0ab3609
  | 8, 28 => 0xf82310060481b1c0604024221fbc87c0d9c1565c1189046571809036472c1fca0181211
  | 8, 29 => 0x46531c09cd8271798cb0202397ca8a85411c88201198c4d2c3e098401b119c0fe700c2a
  | 8, 30 => 0xcde3f1198c4c200c0808e3a118e0fe20121fc48182209a5824542a0fe440d8c030472277
  | 8, 31 => 0x4e683f8b030240d97c3e57241fc8664221fc6c233908c80200d98c6e532c080f81b2c09
  | 8, 32 => 0x1fc8e5b2a1f156732e11150203f950fe23242a
  | 9, 0 => 0xee773b9dcee773b9dcee773b9dcee77
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 1000003 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_15 roots_15 6 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 3 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 5 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 6 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 7 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 8 => checkCutEntry dom_60 roots_60 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 1000003 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 1000003 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 1000003 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 51 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_576 : ∀ i, 576 ≤ i → i < 583 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 576 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 583 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576))))))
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
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1299 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 1296 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1299 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960))))) (range_split (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))) (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296)))))))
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
private theorem z8_384 : ∀ i, 384 ≤ i → i < 394 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 384 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 394 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176)))) (range_split (range_split (range_split z8_192 (range_split z8_208 z8_224)) (range_split z8_240 (range_split z8_256 z8_272))) (range_split (range_split z8_288 (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (18441940230361525934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [10, 0]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129459__k11_aux

theorem PEqualNP.Outside.V_meta_129459__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441940230361525934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441940230361525934 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129459__k11_aux.upper, PEqualNP.Outside.V_meta_129459__k11_aux.lower⟩
