import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101444__k11_aux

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

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffff8888000000008888000000000000ffff8888000000008888000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff888800000000cc88000000000000ffff888800000000cc88000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff000f000f000cc00000000000000fffff000f000f000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff888f000f000cc88000000000000fffff888f000f000cc88000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_115
def pairsG : List (Nat × Nat) := [(19, 51), (35, 51), (35, 99), (48, 112), (49, 51), (49, 113), (50, 51), (50, 114), (67, 99), (80, 112), (81, 113), (82, 114), (83, 115), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114)]
def r1sG : List Nat := [19, 35, 35, 48, 49, 49, 50, 50, 67, 80, 81, 82, 83, 96, 97, 97, 98, 98]
def r2sG : List Nat := [51, 51, 99, 112, 51, 113, 51, 114, 99, 112, 113, 114, 115, 112, 99, 113, 99, 114]
def mpG : Nat := 0x3ffff
def pool6G : List Nat := [106863674995568]
def xsM : List Nat := roots_115.map (· &&& dom_115)
def goalM : Nat := goal_115 &&& dom_115
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x353c489
  | 5, 0 => 0x3e6b0387
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000c000c000c000c000ca000a000a000a000a000a000a000af000f00000000000f000f00000000f0000000f0000000f0000000f000080008000800080008000800080008f000f000f000f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 116 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc671cd537f83f81ef90441fff00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd675dd577ffffebefb5455fffac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 18 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 18 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_115 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_115 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_115 == dom_115) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_115 goalM u ys) : RunD dom_115 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
  scr dom_115 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_115 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_115 roots_115 goal_115 6 := by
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

theorem low_115 : Lower dom_115 roots_115 goal_115 6 := S_115.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 51), (26, 58), (27, 59), (35, 51), (35, 99), (42, 58), (43, 59), (43, 107), (48, 112), (49, 51), (49, 113), (50, 51), (50, 58), (50, 114), (56, 58), (56, 120), (57, 59), (57, 121), (67, 99), (75, 107), (80, 112), (81, 113), (82, 114), (83, 115), (88, 120), (89, 121), (90, 122), (91, 123), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114), (104, 120), (105, 107), (105, 121), (106, 107), (106, 122)]
def r1sG : List Nat := [19, 26, 27, 35, 35, 42, 43, 43, 48, 49, 49, 50, 50, 50, 56, 56, 57, 57, 67, 75, 80, 81, 82, 83, 88, 89, 90, 91, 96, 97, 97, 98, 98, 104, 105, 105, 106, 106]
def r2sG : List Nat := [51, 58, 59, 51, 99, 58, 59, 107, 112, 51, 113, 51, 58, 114, 58, 120, 59, 121, 99, 107, 112, 113, 114, 115, 120, 121, 122, 123, 112, 99, 113, 99, 114, 120, 107, 121, 107, 122]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [115694261973872, 116733758369891, 116794813804602, 55162049870387, 115634364182627, 106863809739376]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 5
  | 6 => 12
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xbac27e5c69a223af65210bc34587ea6a28a165e4
  | 6, 0 => 0xd717d1f4cd1a0691bfe114ee7dacd9be6119fd63569c0c2d3536a42f2da938d5249a57842020335520193f9800801e3f
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a000000000a0a0a0a00000000f0f0f0f0f0f0f0f0000000000000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00c0c0c0c000000000c0c0c0c00000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000
  | 0, 1 => 0x505050505050505050505050505050500000000f0f0f0f000000000f0f0f0ff0f0f0f0f0f0f0f0f000f000f000f00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a3030303030303030303030303030303f0f0f0f000000000f0f0f0f00000000c080c080c080c080c080c080c080c08f0f0000000000000f0f000000000000
  | 0, 2 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f8080808080808080808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa22425540c412aa067081503398aa4188205
  | 6, 0, 0 => 0x928833859433862565106781594419de5652067095883385c56511a709594461c256510620959441856565106708194419cc56
  | 7, 0, 0 => 0x14419c256
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc63330e3fcc600306d8fffff0000000ff3ff07f83c2f039b1800038f831aabc1b77ff0000000
  | 0, 1 => 0xce5543e48800ffc0007ffffff039be6fafc6ff39cccf1c03ff003fff8c0323003fc00003ff00
  | 0, 2 => 0x3ffffffc03003e00088c00dd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b335ebfdceaaf0eddfffffa9642b5ff3ff6ff83c2f439b5accd7aff73aabc3b77ffffea590
  | 0, 1 => 0x8c5543c488000000000ffffffd7dbeefafdeff294cca1403fffffffffd2b2356bfeb5ff3ff6f
  | 0, 2 => 0x15a6f52803002414a88d0add
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 5 => 1
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe89c3895
  | 6, 0 => 0xc4577be37663a0f660d528e8599af9dd41e4e9c0
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40100
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 12 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_123 goal_123 := by
    have h0 : isConstB dom_123 goal_123 = false := by decide +kernel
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

end S_123

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 76), (14, 78), (26, 58), (28, 92), (30, 62), (30, 94), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 76), (70, 78), (72, 76), (74, 78), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 112), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 14, 26, 28, 30, 30, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 72, 74, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 98, 100, 100, 102, 102, 104, 104, 106, 106]
def r2sG : List Nat := [76, 78, 58, 92, 62, 94, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 76, 78, 76, 78, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 112, 114, 108, 116, 110, 118, 108, 120, 110, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [94790435359856, 94687758807116, 59503927118906]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xeda70b8b
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155555554000000015555555400000002aaa80002aaa80002aaa80002aaa800055550000000000005555000000000000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc000fffc0003ff0ffc3c000000ffc00f03c0cf03ff0f03c3ce3bbccb32a0db76ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeab0fffd4aafff0ffd7caaeab0ffd54f53d4ff4bff5f17cfce3bbccb32a5db76ffffffab6ab
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 76), (13, 77), (14, 78), (15, 79), (19, 51), (23, 55), (26, 58), (27, 59), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 51), (35, 99), (39, 55), (39, 103), (42, 58), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 51), (49, 113), (50, 51), (50, 58), (50, 114), (52, 116), (53, 55), (53, 117), (54, 55), (54, 62), (54, 118), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (67, 99), (68, 76), (69, 77), (70, 78), (71, 79), (71, 103), (72, 76), (73, 77), (74, 78), (75, 79), (75, 107), (80, 112), (81, 113), (82, 114), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 112), (97, 99), (97, 113), (98, 99), (98, 114), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (102, 103), (102, 110), (102, 118), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121), (106, 107), (106, 110), (106, 122)]
def r1sG : List Nat := [12, 13, 14, 15, 19, 23, 26, 27, 28, 29, 30, 30, 31, 31, 35, 35, 39, 39, 42, 43, 43, 44, 45, 46, 46, 47, 47, 48, 49, 49, 50, 50, 50, 52, 53, 53, 54, 54, 54, 56, 56, 57, 57, 60, 60, 61, 61, 67, 68, 69, 70, 71, 71, 72, 73, 74, 75, 75, 80, 81, 82, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 98, 100, 100, 101, 101, 101, 102, 102, 102, 104, 104, 105, 105, 105, 106, 106, 106]
def r2sG : List Nat := [76, 77, 78, 79, 51, 55, 58, 59, 92, 93, 62, 94, 63, 95, 51, 99, 55, 103, 58, 59, 107, 108, 109, 62, 110, 63, 111, 112, 51, 113, 51, 58, 114, 116, 55, 117, 55, 62, 118, 58, 120, 59, 121, 62, 124, 63, 125, 99, 76, 77, 78, 79, 103, 76, 77, 78, 79, 107, 112, 113, 114, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 93, 121, 94, 122, 95, 123, 112, 99, 113, 99, 114, 108, 116, 103, 109, 117, 103, 110, 118, 108, 120, 107, 109, 121, 107, 110, 122]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [59577210135347, 111253564649571, 95791565665356, 59637321911354, 95920030757744, 111278968484720, 55162049870387, 112352958836835, 116811993673786, 59508234865722, 95859898535011, 116781862636602, 94790453375856, 67273774687027, 115694329345904, 93721007633264, 58443321012275, 94687758807116, 111313459569520]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 8
  | 5 => 74
  | 6 => 703
  | 7 => 2209
  | 8 => 1085
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb8ec574ebdab97db6319d4da1d7d1889327acf48eefd8a9791812671e0f31e6
  | 5, 0 => 0xe320afffde161bcadc1accc0d9de477fd19cc40bcc2e0928cc20ccb4c8e6224ac7471bddc3da270bb011e3c2a8cdf85da8b71ca3a895c7e6a5cf0fcea1b078989d9a67999a34b17893c94f248d4a09fb8cd8a92e89f09c59850f588883894dec8384a8288224939b80e256e37e563e037c7b88ad7a6e3fd476a3b93463c618915ff1a48b5f58105d5ed65df55ae2e95b5867d23256c9509851231acb4fe96c564e211b05467d344a451d82a842264b7c3f5a975d3f0475e63b8a9647372a696b3544a7563242a7903047a6d92ac327b2241c0a2f237c23e821f54d1021bebb2918f6ed6e189ddd1517db07ab16436de214517cbe10074a6d0146b8e601200c23
  | 5, 1 => 0xfbfc9436fa69934bf656bce9f614afcaef37f981eacc3577ea2a63cde87e0a21e7311832e4c495bf
  | 6, 0 => 0x186b6ef717f6bf5a171c77fe170f3b8a1703465e1693dcc815e735e715cf6dc51492722a14820ea51427eafa13d97b2813d4912013907ecd135084a8132ea30212b6efe1129ce1bf11bb65ea117be1b211287d6710fff88010be1b8910a28a22106262681056daf70fbd46c90fb85a2a0f42895c0f251e090ef751700ec7d4cc0d37ac4d0cded3b10c9783150c52cb8b0b59771e0ae0a36a0a4bc71e0a01897f093fc5d8093d9a56090e0cd1090b47460906655208e830740863b3ff0807c6fe07bdea2907a0ed1c07953ec80697ad360643f13e06300c4f05ac4ebf057615420408838103eb20ac03d0530a03bb96be038c6f5b03335f02031df0d201c6b552
  | 6, 1 => 0x30d6b87e30bc59a830b49d6b30a1e4873070e59f2fda68312fb5ca202fb304952f654a5b2ebb746f2e8bacbc2e7686892db2f07e2dadbf232d7d67b82ce0bf192c80fd972c5aabf92c14dabd2c1040b22b041f82298e7dc429161fc2290463c228fc4ff828bd47262768944c274de056270efaa7270c012126c7359c260e564c25f16da8259a5fb624d6085024d2b39224cdd3102427693923e31e45237f60912373b23d2281a701223dbad522085b5621e4b55221b7d7222076cb2c2068533c201287651f8dc9211f8088f31e8592431d9769901d1b50391ce2054b1cd8297d1cbd896a1c99fdad1b9b70011b3c48b11ae076081abbacd71992c8d1190809db
  | 6, 2 => 0x46fb06d3465a3d974657780c46226c144606c09b45d4af0945598133452f661244e2d73744bbc995446445b8444bb3ad441de2d4432f1956432d5dd7432c53cb43226b0442fa222a426ba356425e2fe142433cb342066b3e415b078141031ea040b47bc5406b1781404ea823402d846c3f7eeaf13e2e2daa3d83c0b43d0a36703ce944f43ce5c9033cba86bc3bf6fcb13bb708c23b6307fc3b2368913b231f653ae6a9483a5d7cd83a4d151a3a2668573940ea14390de30337cdf68437aecd143779e3763701c3713642447c363ec8283608b4f33518d2a334463d9934304be83402cf6d338e100632abe6ee325f98c73255b5ea321f870832098b6931478d4f
  | 6, 3 => 0x5ed8959f5e549e705e4e5a3f5e2696f05e0cd01e5e0bb81d5dc960a05ca5c0405be8072e5bd75ba05b3ca4655b326e695af62c1c5a6a36825a09fda659d24ee759c6aa78594b42c0594311d45912eafc57fef4f057708d6a576eb7f85701dc0656b4dafe565018f255a41e6f551143fb54ac333253b5d43d53900614538d4089538c1e495229a5f05220b7f1521d3b9d5191480d502a1252500ebf5d4f9bfc504f4bbe074f1c6cde4eb53d3e4eb07bbf4ea92aca4e571a5c4e34295f4e00c0084d8792484c8057fc4c6338094c3527bc4c08c7484b425d264b3297254b2f63c84b2065504b0ba1494a99e7e44a7284a54919a34048f60224487d0113481b5104
  | 6, 4 => 0x734d2b6d733c6a9872c38ca8724a9691717429c7716e919b7123489970fd9cb470ed799f70afc7e0707ff9b07009635a6ff056206fd65b5a6fd01d646f1c74b16ec2e2466e7844a06e6a92be6df3d0876cf1472a6ce681716ce116876cb3fe086cafef8a6cad29ff6c7a76186bacb5c36b0a494f6afe7a0b6a8eef34697d8d0d69248b96689163da685b92646815c158680481a367c2c15466ea14be665eb8fe662d0749661891cf659e7264650847f8645e3a13645c6d79645b748864247f2363f9c47963edc52363e55c44638281676376ddbb635430f562dc3fd362d97a4862cc3c0c62c9768162b6ddff61a7d8d26134a24360771a2e5fb609095edf3e5a
  | 6, 5 => 0x8b18f4428b06e87f8aea55958a4bcbbe8a49063389b5add989553ce1890e09fe88f80cb988c28bc688b6654187ca9f35878170d5867234da864154808502ff0b84de777b846c4b5e83f434cd8371525d833ef38c82c5c2258296a7be82525e9b824d18b4817ce5d9813d088c809370fc8077a94580592cc980416cb37ff2ceba7f6d84eb7f49363b7f26211b7e732f3a7d4621b07d0bd1087d07ac8f7cf9464d7c933a247c70f80c7bc7fb7d7b3615af7b0aef867acb99c279ea2b9279b3603d7919cc0f789afcba77f07995776e2b1b7710e1de76e082727692f8b275ca4dff756cfc1e755359287530b9d17529b63574fc5d4b743815e5743178927363b905
  | 6, 6 => 0xa16a81489fe340929f39a85e9f1d67019ed963219ea422b19ea1fe3c9e30d2109df3cf5a9d9a77029ce55d5a9cda64e29c144f2c9afc982e9ae519939ad4e3c09aa412959a9a336a9a75ad7699d2d1fb999457d69959ea049936ed7799124f6699101dcf98ea447d98e62004985cf2159817f9b596e962fb96c5216b96bb005796967e15963d445f960cc25096014ff695e83262958b28f39567b9b8954ddb399529cc2b9464c08e942ee7779385e66b9258d53e925432219209030191a07a389131cc9d90d4ed81900eb7098f7d43e18f1ade0d8e7705c18e6fc3008e10f7bc8dba5b838d01bc0e8cdb9e198bdb09aa8bb06ac38bae90d98b8231fd8b72df23
  | 6, 7 => 0xba7d9b82ba26dc2bb96108cfb8c7f13db8ae3536b82e5d0fb7bdabbab77ca022b779da97b72ed7b6b6c38d08b67d0312b53d67bbb49ee26cb441992fb40e045ab3f66d2ab3c1ef72b3a25d56b2e1de90b2874d3fb1dfc36bb1c4ddb4b1c02771b1462378b03b4890b02ed4f9b00d5aecaf898254af7b4de2af28800aaec95895ae87d134ae850ba9ae51363bae184edbada28e45ac523652ac148e1aabed2a7eabd9196dabc35153abadcd7cabad4854ab8f0718ab83590aab5bb756aaf2d4cdaaea2934aa557936a9ef6b31a91f7129a80dcde5a7fb9da1a7c4bb3ea6f767b7a5e60416a5d41dbca5c898c3a4538656a4295ec4a38fca96a26647dea1b7bf6e
  | 6, 8 => 0xcd368852cd2496edcd130271cce242e2ccb591dfcc20070ccb67f5c9caa7cc0ac9ffb2e0c9d39f74c9031381c8fe803dc8f0d408c8e6224ac8a41a0dc7a1c4c8c78f0766c789a822c7831c36c76cbd0ec725e5e6c6dc21fdc6d95c72c63c0ad2c5ea8d36c5e180bdc5c6f6b0c5321ca5c52d6282c4fde49ec4ee040fc4eb3e84c49bdeb7c48ef3afc405e489c3ad4fadc39a09f8c31623a8c289b0abc255ca56c2552dc2c11ed75ac10ed4aec0f7b7efc0b342e6c0b1e496c0aaa79dc0a665edc067cfb8c04cbb64c001035dc000c8c3bffe0338bf72dcdabf5b3aeebf00a3b5beaa879bbe88a894be15b4bcbdf8c20abd535233bd48f4bdbc3dda70ba96ea2c
  | 6, 9 => 0xe6f91584e6b7a908e69a245be61802a3e525e5d9e4c495bfe33da136e2a7ddfce27d698ae250dad2e20defede1c3e00ae0a272b6e06d6724e0614b12e05bdf81dfb8eed8df4548b4dec3d910debf334cde069cccddea8c1ddd5f1ebfdcd62b64dcae7a8cdc242db4dba71bd7db51504fdaef2e67daef20b9da60bcd9d9b8a395d8c11deed84b7e77d7c71804d7be0999d7ba627cd769cec7d72c8ab5d6f8c8c6d65c0ef7d6054fa0d5a8caf8d5a4245ed551d55fd472979bd3840690d3451be1d2a3837ad28379a8d26e784fd25a837cd1de4458d1b006ccd1ad4141d16d663ed0e39390d0d970c8d075d267d0463213cffdc75ecfa062e7ce7316fece65c0b4
  | 6, 10 => 0xff5dd53cff549a67fefd2283fed3f6a6fe865171fe6b0c14fe3f0381fe347d9cfe01ce7bfdec6362fcea51cdfce26bb1fc9352b2fb639f45fa9a7e07fa69934bf9b00804f97cee42f8f95973f7a9b1d3f776b4bff7721133f67a4650f5d78a13f582b914f54a09f2f4eb3a27f490ecd5f43ec16ef41d65d5f3d9e6b5f3bf2cbef3a85104f3a58b79f3988693f392e1d2f30afe2af28b81e8f23df0aaf1a45c7cf0c0442ff0ac5b88ef4fd990eedd5183ee84bc7aee6d53a9ee503de1ede80623ed8e7a41ed34fd12ec816324ebe7cef6eb874429eac25e7cea5198dae914fbc7e8c0b657e8940554e888d66fe884951fe741d6c5e71cd097e704dad0
  | 7, 0 => 0x846faa1083a291e081c9ca107b3f6a507a4a2fe07778738076ca8b5076b652007689f950750d027072f7f9a071e47420702ce9706e6a5af069ee0590696427a0693111506795472065e0f1505b64db105adbcb605a2884c0587632c0575e322056c0a5805382aab052a474c051f44d705154b0104d04f7504c4662904c3773004999e0503ec7ec803dbec1603b66013039d8bc8039d893d039ca40c037b898703652a72031df0d2031ccbe502f6ee5302dd727602af43b60285c8da026b0ef802364a0802309e34021f215801d9bbc601c1d4af01b4c169019b0ddb0195f83c016e3773014b17eb00f2d12000dc2c9a00d8376400bd3370008f734a008cadbf
  | 7, 1 => 0xe6fa2b50e41ea2f0e393a150e18e35e0e150fb00e11a5d50e0758090dfabeab0d903e330d65691d0d5176070d4eb07c0d4662230d44392c0cff68d80ccb350e0c7697f70c52c6710c1b80000c18ba750c0222b40bfe21200bfd43840be626c50bd97f010ba477470b9faaee0b6f40850b54e87e0b3b2a3a0b39e2650b37ca880aef37990a91bd830a8910280a6e173a0a61ec200a614bb00a5779500a54bc5a0a43a2c80a35e04f0a0e188609e8b8d709d4292b099bbbfc0998f671098f4acd098bc15f09886791097a66210979dcf509717e6809380fd4090bc326090857150904239208ff05a508ec05ad08d7ea3a08b33f4708b20ca8089a90f10891d3ec
  | 7, 2 => 0x14bc4ede14a271321424bc58140d271013f1825713ecef1313df42de13db80c413cca60e13b644a213a9910b1385109f137d159a1364e40d13271eb91320877212dfbd1b12b4c04012a578e812a4a4ad1292f929128de270128db8d2127d7552126bfc261269369b125300e01234443f1217d21812101224120d0f3e11ed677b11ec4a0911eb65c011dcad8f11ca90d311c9b8bc11c27ca311b9d10a11b5688e11b3987b119b4df51198a37810e7383810d8fc0c10c37a9c10c2f50510820ec21056daf71012983e0fef18ff0fec53740fdc72e50fc78a690fbdee220fbd46c90f6354fd0f3775340f16690c0ef2a0f10ea52b100e9bbe830e9753610e946314
  | 7, 3 => 0x1c0c404f1be5f7b81be0f1111bd202661bbca6341b591b101b3766741aefe2661ae84c021ae187861ad7126d1abab8251aad67fe1a9197481a8ed1bd1a8af6b41a68ad2019edad7f198d37cb1956f51519542f8a19352012188ddd571874ded0184dc4d1182d10ee1815cb4e1815c0da181305c317f6394e17f3691517e67a6017d0b1b817bf34b417ac946717a400b517a0c91f179f56e0175808f0174f4b2a1706d02816d9da4616aee9a816ac241d169dd27e166030cc165ad6cc16592a2a1656649f16550e64165248d9163d2d1716338ce7160187df15e1007b15cdc5e315c963171599006b1581e15915104eee150d896314ea93a514e9bf2214c20e4a
  | 7, 4 => 0x22fcbab722ee679722e8322522c9928a2290d0282281b2db227eed50227764612271615e226dbbd3225b03282203a0be21bc6efc2180fbc1214d4358214a7dcd211720f520f6840120f3be7620d44a1520b904b820ae554020a9d5a320a7991220a5e1bc208cfc252081c225207ba2a32078117a204309c0204044352037593c200418631fe44d121f384a711ed15e401ec9a6f71ebb6f221ea7bdea1ea2837a1e1783081e14bd7d1df8bd821d8d76151d71e87e1d4bb7dd1d48f2521d3c2d0e1d2d173c1d1043301cf51ab41cd9d5571cd19f961caf01861cadccc41c9e75a21c9b82401c8e841f1c8dd8af1c71e4881c5e9a9f1c5b2ca51c463f541c1b4f21
  | 7, 5 => 0x29bbf25329ada222297b7321296a5fe5295b6156293ffe74293cc1c1292fe97c292d2ea628fc4ff828e9d3af28e7344628d8faf328ba906128a985ec2891e9e2285ea28a284d8d95283efa692822d25f27f01d0327c75fc527c49a3a27b71d74279faeed279ef905279ce962278b7ca527893e312763609f275e4254275d7ab72757fe68274327e32738bc4927240e7a26bde4b6267a268c264284b0263fbf2526332fcf2608a2b82604191425fb628a25d0e70c25c807b9259602d12558506a253a3e04252e773f24b2ba8124a7126b249ed5922460f1862429b7552413e44d24115f1d23dea53123dd783523daaaca23d66c0123af8cc4238fa2e92307a13a
  | 7, 6 => 0x31478d4f3122f443310737b930f8a76830c1874830be6335307f41a0305d900f300a2b2a2fda68312fd2bb572fce003c2fb5ca202f9746aa2f43b5982f40f00d2f3605002f2ce4cc2efc0c8a2ec3067e2ebe91b42ebb746f2ea2529b2e7c4d192e2c100c2df7d7e62de8c92b2dcef4e22dcd83092dcabd7e2dc2dfc42d964cd22d920e5c2d7716ed2d6bd8602d4537f32d420f332d0125432cfc5ec32ce0bf192cc7021e2cc663a72cb24ee02c5170532c4f33532c0bc31d2bffecee2bc41b672b895bc02b6be6042b6264c42b5e9b852b527f732b4fb9e82b4a4e572aaf75172a9d14172a994cca2a7cf7832a6230c02a4e6ff529fb7a3429e3487529c6c2d4
  | 7, 7 => 0x3976a0a939732b50395d73d2395bc27f393eacb738b4604b387faea2387ce91738474df53844886a38236be837ffac03373cf8c836c2c61036b585e236a54b32368bdb73367e9fd2366f70bd3652973f364a8554363d7a62360e644d35fff72035d2ac5935a12336356e70cb356bab40354007b0352a871634fde58b34ee810e34d3c21a347febe2347ab70e34628ba7345e3bb7345b762c3422af8e341697003406302833b1eab833af252d33929853338539b53382742a337f3c943315346132958d943287521c32865e7f328181fc327dfa053269850132607e9c3254bfcc3233e70f3230459b320b3f6d3207558931d5f72f31d1db6931bf4deb31aefee3
  | 7, 8 => 0x416b7ab14128b858411d361940d7e2fa40cb0ceb4084be1e4073ed75407127ea406ff8b6406732c94062af31403878c840383abf40082aca3ffd49f73fd7371e3fa462ac3f61959f3f4384b93f3a145e3ef6ebe23ec2225c3e8150a83e5784fc3e4b1ee13e43a00d3e39769d3e0f9d723e02b9c43dfc328b3df1af803dab0aa53da1925e3d9ae2713d8a41553d6d90453d459d153cca105d3cabcc2d3c799cf33c766e513c7351063c58ab683c2e3a943c26095c3bc2c0873bbfd1513b8dcaae3b7c20d93b56b80b3af7f12a3a754cef3a6e72be3a6dfa2b3a268ca03a12801f39f3234e39cae2fd39c3ebeb39c157c739ab11f43994500d39900e2339886664
  | 7, 9 => 0x48dd97c348dad23848d1af4748a6f85548a074f0485aadf0484b38dc48471d16483e998a481ce81547f4ffc147db862e47d8c0a347d0da874784e9054735225e471e84a946f04e6046dec34a46da2e1f46a7880d4654d3a64650a6f64634331745f9c48845ea104045c7f0564563981445553f8844f1bd3d44be2f5544b8afa144af7c0c44acb68144a83e89449e76da4464c03a446036eb445e0ad843e7c84943ce907843c02be14361a93f4354493743442cca433bee2c43031a04429820a9428ebcaa428bfec14286ca784281e14a427c61e9426c37d54265239542608009425f5adc42514836424d1e514246cc51422a4e4241e127b141bf51b541af5a81
  | 7, 10 => 0x4f2eb7bd4f2366ae4f0206ba4ef9b7e24eec50ff4edfaee24e67cd534e663a524e6507c84e0ac3704e04f6154dd8066a4d745a754d599d444d5727714d2bcbe84d0167b84cafc42b4c9c418e4c999c884c940c4e4c83a5fa4c5066e54c4da15a4c2c9c364c09980f4be2eb4c4bd606374bb1fb6c4ba183034b6418664b4f885c4b4903c74b22290d4ae130d44abd17144ab7752c4ab3b23d4a99e7e44a5d0efc4a4e73654a4c44124a43093d4a1511f04a07da0049dd75b749a7decd4991c11b497b7dc2497785d24974c047496638ed495d7fa1495c407549597aea494dc8ea494d1160494a500e493c1125493037e2492d7257491384b748f03d5148eba986
  | 7, 11 => 0x570aca4e56cf2e8f56b5173b56b3e7e0563cbfc755e8acb955cf124055b2637e55acf95955a41e6f55807d1f55699f645566d9d9553cfb7f553a35f45506e367548b000454357bce543448ec5430fa395428944e53fc7ba753d69f4a53b74a9a53a4399353404fd4533f520a533d8a495302960f52f635d452ee70db52e892b352ac9c5752ab4345529a49d8529265b7528684325283bea75246ebc552351872522ec75651f3d5ae51bceae651b27c0b51920652516870d55135259f5132601451234980512140b0511e7b2550ee461350eb3dd0508cb812506eadc55033f4515025c54b500991ba4ff417044fd24aa64fce385c4f9d39db4f794c924f3dc68f
  | 7, 12 => 0x5ddd22a35d8b50955d448e255d41aa925d414e7f5c6f06355c5f392f5c5260ea5c2887bf5c19b1c85c16ec3d5bf9ce315bf685265bf12ce15bdbbd6c5bc1c96e5bb8ca865bb5aa935baf4fea5bac8a5f5b8875b95b6d81d35b5bdba75b50d13e5b4549cd5b3671705b326e695b2f385c5b21f82e5b1887d35b0e71645aae7b2a5aabb59f5aa9b1995aa98e8b5a85d80d5a6289a85a3f1ea55a25d2055a1bef285a04736659ee10e759c7dc1a59b96e7759b9092d5991bd9f5973576b593432a1590ccd4e58936914587bc3b75852ae155834936258261b235810bbf357efe95c5790f3945785f1eb578368f4577cac465749e0a757497ff557365bbb57105f87
  | 7, 13 => 0x66a1bb9d669ef6126694eb3d669225b26689ded7662d7d12662ab78766028f3c65f834e665a3f96a658652426577486764f452d764e7d4c564df1eeb64d1765164cfb05664c9de65645a64c86451261864456bb1644556d46409cfc16401096263e67dd563d7187c63a10d95637cb3906359ddcd631395d362feb19d62fa3f2962f609ef62e9a1cf62cfc9ec6268a4d76214d49561f1b53461c4ca0961a5612861824b9e610723526105ed1760b0a06660927ba8608021b660771a2e6062d4eb604333af5fbf91bb5f9e2a595f80e1005f7e4f5f5f2345085f13bdfb5ec6fa7f5e7eeda35e41b9095e3ef37e5e2696f05e253fc65e087dba5e0501665de5ef40
  | 7, 14 => 0x6e7d88a06e7094f26e64e69e6e295eb96e144d456e0351376def1a866dd475796d49040e6d4039186d3d738d6d3864836d2c29ab6d0372a86cfe579d6cf2899a6ceafa406ca2f2a26c9e0db56c895a616c30ddd46b7f01cc6b56c2126b34f9f16b0f69a26b03bbc66b00f63b6af397156addca896acac4746ac05b686a9942516a71bd546a5d6d8d6a4f56666a31dc9469fa57be6989a0f6698375266971b3f8695ff1d06938c57868c8312968b92df768afb5526884795d6880fa486810f87c6810395f680b0fab6809bf0f67dfa94067d0742167ba188f67aebdcb67886c83678286006770f194676ab9436769073667607f7d673aad5066fc8cd366ea5593
  | 7, 15 => 0x76a18abe76631574761b003275fe789e75df56ad75b65fd3759330d2758401bd7570a5497567283f75517b827520957674ffc07c74d6c805747cec9a7471dc89746eb095745a372c7407542374048e9873ed845973b93c3b73ae7b8773631c9172d6cc9f72bce2ca7265fc2772570322724a9691720425c371f0a60171b9cb2171b922287199e6aa715719e3715454587137565e70ff8aad70ff6b9a70f0696570e66c6970e2a20970dfdc7e70d40c7e70b9c884708f8134708c04e0706a167b70697379705a60a2703d20ac6fe18a426fc477266fbc41e66f25326b6f1ec3496f14064c6edb41df6ed9ebf36ed76ed46ed18d1b6e93a4626e8d91ff6e8b0fcc
  | 7, 16 => 0x7d4e079d7d475ee27d4424c07d2177ed7d1437bf7d0a8db37c674eb07c5e952b7c35fc257c0960437bf5e21c7bf58cb67ba5d1cc7ba30c417b7562417b6994847b621a007b5f54757b4e4f277b4e07a07b3f20127b35e3317b2246947b205a2c7acfa6757a83e5557a7d51517a6026a37a1ed5ca79fca58d79f6d08479cd94e079be860e799459167964f55f795538f8794b58b6793b1da07907e91678d1f4b478c80f8378bfda4378860f82786cfde4786ac26e784311967806fb3477d1f37a77d0a06477cf2def77b4d66377967ecd77919002777231f8776e2b1b776d562d775bdef57759196a7756b3d077353d237710e1de76feaf8876f2570576e5e759
  | 7, 17 => 0x84a2a9738496e31e848f9194847892e4845ae46884554d61843d8d4b842f58ea842ce84784289c5e84219e82841b5931840328a083ff176483fc51d983b5fb2483b1ad2183af9dc38369a583832734518320314983134f6282f8a7a782f8317e82bf2ae582bc655a826b17d782688dbc8268524c8266625e82649a208211b84281f99a1681aa4a178159c9f08130b352812d36fe80b0623380980f6f8096d1e3807d561d80761e00805e5dea804e43568023df26801093747fe4932b7fd7b1b17fd5d1077f7740317f61f45d7f34ac6f7f1ebabe7f16c98d7ee2ae6c7ed47d647ebd748f7eae3d617e7c7edc7e706ff17e1cc0b37dadb6747d9d1b4f7d6c15fc
  | 7, 18 => 0x8cf93f138ca089dc8c6299ca8c5bedf68c54985a8c3351a28c0003358bf5056b8bba7e6e8ba5b0268ba2ea9b8b9d7ae68b27892e8b00c48f8ac43c358a89fb078a543bd98a344baf89d827e989b5cde589791292896d434e8956a05b895177728949df098923114b88d88a2d88c3331f88bb8eed88a2f48d88856b3a887a3a628822531b881bae0988100a5d880cee8687f8a54687f7e5ee87ef607b87d7b3ca87d6fd64875cc5a7875bae16872f0a3186ef078086e56b8786e22f3b86b8561086a83d2386a5779886a47f5d86543c5d864a57048647bd1d8645f2558611d76785d5181e85966c7e856331c0854bebae853b83f085325e868515a65e84a63bd9
  | 7, 19 => 0x937bc7e4933652cc9334d6a1933492f79331cd6c9309bfda92cbdb9a92a0c6cd9274984b925ff30391d10b0191bb27d0915194519148ac6d913362cd9117501e9113a2ba9110daea910866ae90fb7e4b90f0952e90e37b619080c9bb9066cae3904ab5949041c92b9033c7bb902ba8409021a2cd901edd42901dd4e88ff1716e8fd40b988f8421288f212ce38f156fc48f0c51aa8edf9ed18e642e528e51afca8e446f9c8e1d882c8e1bccad8e0bc07a8ded54008de891008de4625f8de299388dd2c9618dd215928da4a5348da15e9c8d983e968d86b0a18d5a122c8d5841f38d4c72af8d44168d8d32f1478d31ab898d2a907c8d1a424e8d126c0d8d03730c
  | 7, 20 => 0x9a9a9c9d9a8db0ae9a8d30b19a61f4169a552cae9a3e72399a1ae87b9a0adbb49a03286599ffa31e99f0740999d39a8b99a96ef699a7df6a999799a0998ff0809983183b9980fa6c995eda82993a6305992f409d99255dc09922983598f6b6c898d1428798b731ef9886f9ef98825a89987ee8d79876011e9845fb4398203fea981f8bc497b68f5e97a7e280979656a297718c5d9751a6df96ec295d96dee70596c3850396abe951966c1a70965f42d8965daa89961dd29e961a1627960ed42695dcf3a895cf48e895b34c86958b1c45957fab219560f37b95462e5f9529cc2b95100f3094b35c5a941a97b6940ad7a19408121693c53f1393b4f3169385e66b
  | 7, 21 => 0xa2d128c4a296c985a261c1cba25efc40a257c8cfa25204a3a23591f7a21e5207a1f31067a1f04adca1dd5d1fa1d88848a1d49452a1cdfa4aa1c4a359a1bba7cca17419bfa13e87c8a0d8e4b1a0c97d86a0801229a0761805a06a3235a020cf0ba01091ea9fabd1cf9f9ed0dc9f73db939f505e7f9f34cacf9f2e7a269f28fb8b9ef5815a9ee672889ebae6bd9ea443139e7e74ea9e7d52aa9e4b06549e1e2fe69dede79d9de7e4dc9d94ea5e9d65f69e9d1992669d1299bd9d11ec529d0f26c79d0e6ffe9d0baa739cf5ca789cc42ee09bef06e99bdb3efb9bc412cd9ba371b69b8fb2109b680f909b5438c19b53d81d9b0e5f319b02a3d69afff3be9afd2e33
  | 7, 22 => 0xac52b293ac523555ac1afb15ac16f3faac013418abe0428aab51ddd3ab28ac27ab05ec51aaa477dfaa5056b2aa1d5a1ca9fd05ada9efc862a9e6cc51a9d072bba9cdad30a9c9ca00a9c70475a9c4022ca9c19100a9b13cd6a9430d46a93b4b2ca92d13a9a920f00ca89574a1a88a8f0ba84c7657a7dcc229a7d1140aa7227d2ba71a47eba6daaecca6d67604a6c5ca76a669eeeca620dd3fa6076445a5fe2332a5f962d5a5ecd2b1a5e7607da5e60416a5e49af2a5e05e28a5b70c88a5aeffd0a5a23351a50d1fa2a4cde5cda4b7ded9a498c873a48c73dea3db2707a3d65963a39daa41a38c8de9a38b0130a31ddd0da3120dc9a2ed63c6a2e7a993a2d4b0bb
  | 7, 23 => 0xb4a22ac5b45d2689b4098ec8b398956eb37ba437b350a29bb34a013ab30c7f63b2df2d80b2de4f3db2754e97b1db491fb1a7239cb1a5d129b1935d20b17be717b128a6f7b125e16cb11e3baab0d1de62b0c2fb64b06b73f1b05be5f4b03607c1b0121dedb0040d53aff90b2baff6235baff01394afe94b16afe89d7eafdf39f1afbf71ebafa095e0af5c0aa0af4ca8e9af24759caeeaf8daaee8334faee51bb2aedc33f9aec08c48ae99b408ae42d19aae429fcbae1cc239adfba401adcaaea9adc0bf04ada54cd5ad97e07ead89a750ad5428b2ad414d38ad3007c6acf9655dacf8891eacf5c393acde037dacbd1471ac9d4b7eac65e7a8ac5d950eac5bd2c7
  | 7, 24 => 0xbba7e2a8bba71e6fbb9e36b6bb8d5eefbb70eca8bb623642bb238155bb0557aabadec4f6bace1b3bbabe8c3abaa00935ba0ae387b9b416a7b9b1511cb9a4f6d3b966b376b9509c4ab94cd0e8b9344ae2b8e504e8b8e23f5db8e17e1bb8d43dedb89c9b0fb89a4bd5b894ad2bb88eb957b88b3d03b7f16464b7d46b43b7c8b347b7ae08a2b7a26cdeb754e947b7437d1fb739b4d9b732ac36b72d5cdeb71603e4b6d0dfbbb67cc0c3b678c9cab63d3effb5fb7db0b5f8b825b5f12616b5efae6cb5ece8e1b5d55140b5c738d6b5ae0107b5a3bbd3b5802395b574d8fab5678a0cb55bb435b5582c3eb54488cab537b285b50cda0bb50cab5eb4b13997b4ac0da2
  | 7, 25 => 0xc4083ae5c3e25d53c3a53f24c3246cf4c313fc70c2e1adf6c2dee86bc2931cfdc27ba007c244f79fc21db6f2c219e298c202163fc1ff50b4c1d2ac37c1c5d3f2c19bfac7c18d7345c18604b2c1275bc5c11c134cc0c99b53c0b8bcd5c0b3ed53c0ad224fc07bc497c06a3f94c047c27ec041c7fec01f28a7c01aea96bffe1095bff9dccdbff94b15bff208d2bfee360dbfb99a7cbf9b2b24bf96f89dbf82158cbf7ad17dbf6e1062bf55ebf3bf1fe768bec32b5fbe44c167be3e5fcebe3316a8be2ad96ebe16caf7be14056cbdc78934bda6d551bda223f5bd97bed8bd8f8998bd6fdd6cbd482c64bcb82618bcab4dd3bc62989dbbe8989fbbe2090bbbc864cc
  | 7, 26 => 0xcbcd89eecb9de560cb82671bcb7526edcb68dda6cb66181bcb214f4fcb176c72cb10e67ecb060661cb03894cca67c5dfca468591ca3e450aca3ba020ca17557cca148ff1c9dbe0cfc9ca8099c9b46058c945605bc9031381c8c84686c8c44279c8af9a56c893c583c8755623c871f6cbc861f688c80901c9c7f61b65c7ee892cc7ea7aaec7e7b523c789ae45c7846e85c75b8179c7383d11c72e71cbc7189132c6b66a53c68757acc660c04bc61e73d1c5fce653c5f95e5cc5bcce23c5bbbe75c5ba0898c5aee630c5850d05c579d2b2c56630fac5469705c537b917c5321e52c53154c8c4db5ff3c4b81831c4aab6ccc4a1cf13c45af3f8c44999e7c42598aa
  | 7, 27 => 0xd3e51f19d3b0be5dd39c51fed3885ee8d37dfa44d3628d8ed321735fd30e7a80d303e4a1d2c617f7d2bbd396d275bea4d25a837cd240b5b8d202a09cd1d9204fd1c69a1fd17678aed16d7dc2d144a0a0d140a754d130158dd0f9b3c2d0e8f49cd0e5aa67d0cfb8d0d0ca075ad07a79c9d0563805d04e8caed02fd559d02833bad0100f4bcff4336ccfcce651cf03fb04cf007eb0cefcf6b9ceeac8afcee80324cee5692ece860bb7ce638dd7ce143b7dcdb5eb8acd97494dcd938fb9cd886acdcd846b84cd2dcdf1cd12eb77ccf20270cce242e2ccb0237dcc88d239cc6e1a3acc6d2b70cc6b54afcc493475cc478247cc2e3cedcc2b7762cc057ca9cbd7efce
  | 7, 28 => 0xd9ec8cf9d9cd7083d9caaaf8d972d370d969bdaed9657497d960f761d9298259d917b965d90c5cb6d8d29febd8b84927d8b3a6c1d896998dd88bd4ddd85fe81dd84cc917d843d19dd7f2f06fd7d96f2fd7d11b89d7b888aed788576fd78591e4d77f6fb6d74fbb92d74b9fccd7377236d71006a7d6ecf6dfd6e6c563d6e5db88d6bffdf6d6aa36cad69fc53ad69cffafd68ad725d670a0d3d64c5e49d6377cd4d633f60ad63069a2d6076318d5fe0f03d5f63ab4d5f55755d5d8c46bd5aab7c9d582a74bd5723b89d568b0f1d4fca1f7d4fa2533d4c61c2dd4a41cafd4a27a0dd46da0e1d463abc8d4550fcad453d07dd4467142d43ee6d4d42dbc0fd40d082c
  | 7, 29 => 0xe0efbecce0dd078ce0cf0ae9e02ea024e01c9ac7e01b008ce0183b01e00f0010e004a74bdff0c459dfa6d682df7e4a35df701895df358e02df0e1470deea97d0dede61eadebecbbede50faa1de096a95dda7b50cdd8c6fafdd87a3d8dd7ee344dd7a6e3cdd5f9754dd4a099fdd456682dd455094dd42a0f7dd2554b7dd1950dedcd3cf97dc9a3549dc8ee90edc57c609dc4912cfdc40dd8fdc3e8f5edc3351e5dc2f9540dc232b71dc2300fedc203b73dc198727dbef145fdbd85042dbcca982dbc2816ddbbbd8b2db8828b0db608901db5596eadb4036e2db2d59dedae8fa02dad903c5dad63e3ada6bb2b7da559276da4d867dda208f12da0c126eda094ce3
  | 7, 30 => 0xe7d186bee74bdd42e73c13c8e7391618e735b29ae6d0fdd1e668c321e651a75de61d1459e616bed8e604c103e5fdd998e5fb1fdbe5eb0704e5e99108e5d3c32de592816be542d710e51bf545e4cb9d88e4c4065ce4ae3a4ae485ba91e47238f8e44b1e65e44858dae43c0982e3fe676ce3f6a68ee3f0f065e3db78dee3d9d697e3d75465e3d48edae3c41933e37f76d6e36f4b14e36cade1e3592ad3e31ab5a9e2f3e19fe2f11c14e2a7ddfce272fb5ee2690cf4e2646d41e243d4c0e2326e0de2269ec9e1ed1569e1e899f6e1db59c8e1da975ce1d7d1d1e1a96f2de1843e2ce16b748fe16874dae163807ae13de105e12e78c0e12d21b4e12bb335e0f8803f
  | 7, 31 => 0xf024e4b7ef5c6db9ef189e53eec41471eeaa9cb3ee9d5c85ee84adb0ee545ea6ee0f2c2aedc280a3edb54efbedb4ffc6edb1d2a7ed853575ed784389ed3362a4ecfb6a2aecd489f7ecc76e41ecc76811ec48cf8fec1a5c24ebca6b59eba62559eba35667eb936030eb8a2c20eb7388ebeb50b2f4eb477ce2eb3681fceb1ba777eb1411dcead7139aead474f3eab89a10eab87239eab7cf05ea86bbddea5ac554ea2a57a9ea29406fea267ae4ea0e9b62e9f35729e9d6bf0ce9d2a346e9ca9782e9c8c069e9c7d1f7e96eb876e9220671e8eb90d0e8e503bbe8e23e30e8c0b657e8bdf12de8b96856e8975068e83f33b2e7fd78a1e7ed8c62e7e61875e7e1bd1e
  | 7, 32 => 0xf588df73f582b914f574474bf546ad97f543e80cf53c2b1cf53ae9b1f510cbeff4e09f92f4dc82a0f4d944e9f4d3bca8f4cee2faf4cad83af4a87c20f494a606f48dc47df47c8197f47bcb1df47418e3f44aa8f3f43424c9f417d57ff4162c1df40ddffff40953d8f3f424f1f3c522d2f3c09ea2f3b7e2a4f3977d39f38ac399f342bbfbf337f597f3340a00f3052474f2fc3cbbf2d5091bf2cf0fadf2bda292f2a5904bf29d48ebf29a75d2f2967310f28b81e8f2801299f2536c16f23ccafbf2366f09f22a0267f21c923ff1e89c18f1e5d68df19517eaf180fe26f15d236df1474d74f1378f9cf0e6f45bf0c94cbff0b3f493f0af8180f08555aff075c9a1
  | 7, 33 => 0xfc09642efb9fd784fb763187fb70d7b5fb59d5abfb44f4a7fb1d43cffafe8f4dfaf3cfb5faa06856fa9d3f33fa77f12afa73d564fa6d2ca9fa1d8ca5fa19b46bfa16eee0f9deadd5f9dc8960f9c01992f97bbcf7f97a9700f977d175f976400af9573119f928661ef926833ff906bdb1f8e4b3acf8d8aad7f8b68fc1f893c2a6f870220ef8652d4af85763bff8230059f7b1e8ddf7aedcd5f7ae3510f7a652a3f7a2b9c8f7a0f4e2f79fce03f785e04af766e720f7481018f72cb833f702fcf0f6e335e7f6be1b59f6b7773af6b5523af68ac326f67c0887f6650233f64e45d9f64cebb7f64a262cf63405ebf5ef30d3f5edb246f5e4092ef5c9ffdaf5aa601d
  | 7, 34 => 0xff8e5b83ff8e117aff8ace07ff6babe3ff54216aff32cd90fefc7330fee7a18bfed01455feb05e48fe865171fe8323fafe516ed3fe3e28e3fe204b9ffdd312f1fd9c6aa0fd75bc15fd5aec58fd576461fd3d5f87fd388490fd0b9529fcd0f7ccfcce3241fcb7da38fcb77c06fcb043e9fc792c06fc6db308fc6a6169fc5978d2fc34924e
  | 8, 0 => 0xdcb36fc0dadfa5a0d3268a60c96cc030c7ea7a60c7be21b0c773f860c5d09e50c3965cf0c0d30c80bfe0a830b0609310adca4e30ab35a530aaacedd0aa809520a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a39349c0a332f510a1fa6d609bf261d09b19a350959750709362f25090539cd08f35af2089092cb088e2d48085d45d50833f08107c4f17b078c230207778738074f616d072f7f9a069910f8068a0226068504fc0630f1ee0611f02b04d9263803ec7ec8039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d03025d084f02364b0c0223e09702211b0c0207384501dbcf0801203cb5011ae94c00ddf2a300cfb35b0028e6e6
  | 8, 1 => 0x1d4bb7dd1d48f2521cf51ab41ceb37d71cca14431c4f9d401c429a3b1bfa5e071b7a5e6c1b2c93f61afe2ed51ac0a6871a8a871e1a69146e19d9378519cec22119adf713191da051190c087619056fde18f6971718d249fc18668b0217d0b1b8179e92531795e89716bebe4f168f19c115c9f8f41526407d14e4c63813f1825713e03d4013d5d67113b9b299139e092c1398ef501383d228137f559c13741cbf136e7e0313172ba712dcf80212afea60127e0843120d0f3e1207000812034bf411f56dd811aa665d11a74fbc1134d98b10cf47f7100673930ff72b020fd78a7a0fc3b1df0f8b0a810f6b8a3d0f6354fd0f3fa5900f3808bd0f0eb80d0ebc67fb
  | 8, 2 => 0x2b7606152b61d0852b1fd4852b0034712ae1f8ba2adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad929cf964b29c1469029ad3a94299e18fb292cd5a028e43b1e28d33cda28c93b4a286ba29d285ea28a27fb74ab27b71d74279ef9052788a41f2770017726c984a326bddde326bb18582651bd62264ef7d72629e4ba26279be22603f20d25c7729b25b8ea7e258b0893254a64ef25050bbd24bbdf5924582c842417f12f2406283b23d66c012386ef3923511c7e2337f35b2276c645224ab559211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac1f7a0c981f6c42e51f598dcd1f54e0291f521a9e1e6c691a1da0ad9c1d6cc125
  | 8, 3 => 0x3b20111c3ac240543ac0c3fa3ab903833a4da21a3a4adc8f39c157c739b58883394fb8b438b5980338066d96379bce5137839df33758d8c136c21e2336b8da2f3665029135d682b235a63ddb351f28e73517af4535099d5034ee810e3415ef49340a2dc333fa8a6f33c6600133b1eab833af252d3380ffa73320e7c332ebe77732b0d2f1327bf053326090e2321af59831e4c1ee31a90883316461b0313616a930f8a76830ef0df930be633530a6a31f2fd2bb572f636d592f407caf2f2d3de32f2a78582efa42272ee480802ecb0af82e8161812e4d59812de250752dc2dfc42d964cd22d8fa4172d85324f2d616a342d0125432c54b4db2c1b908a2c07c3d5
  | 8, 4 => 0x485d335648262bfc47fcc98a47fa03ff47aa8650479eb2bf4747e7a84732c7a14729fcca46a7880d467d24f346710d20466ebc01465f8381460f732745c7f056458e7394458bae09454ab35b451c491b44a1f912446905d64464ac9d443d19be43baff444340ea8c4328eb0143193243431145a44273a13c426ce242423aaae8422334834210a9cf41ce8a6741bedf3841a8ab9b41a5e610416b83fa41579f7d4129e34b4127055140bb73744073ed75407127ea404bf1993f3c68383f2f8ff33f22939f3f2081f13ea9d6383e8e344a3e70b6583e26646d3e050c1e3dd5d1c13d79f0be3d4653de3ceb48163caadeff3c9cdd8f3c5a87423bef7fd43b6409d3
  | 8, 5 => 0x5a85d80d5a659f515a5db14f5a3189ca5a079d6d5a04d7e259e10fc7598a10785985c23758afec955843cc14583fe4dd5709eed657071c3856cab36256bc14ea55ca6f1f55802c59555817c955432b3055229a3554faa4b6547a381d53af9a6d53a138d5536d36bc52f4ce4052c743405288adbf5259d3f6520cb61851e8ca4851b693ab518776db5184b1505146eedb50a4bc874ff417044fd860234fb656414f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ecd20774eca5aec4ea4dd984ddd2f934d1f0d0a4c197ce34beff0934bb054c54b8bd0864b7de2204b4f885c4982a83a497785d24974c0474942a334493fdda948c49ed04881287348729a87
  | 8, 6 => 0x6990f2506905f1de68cac9576865a0126810f87c67c38335670c27f966a00faf66963696668492776633c4bb65a3f96a659bd6d4658d4dec65386bc564f452d764bf7039649c97a163edca6b6379968f632cf89862e4a82462df2e226256236e62407f8b623d59bb61ea5a3f61c4ca0961aab76f619d587e6151ec7461437d3a611f4c95610b409960de9ed75ffebdc45fe8db155efb95e65ed814615ec4e5225e76f40d5e46c38d5e10b92b5df314645dd1ec855d5a6afc5d2578a05d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c5f392f5c5260ea5c2887bf5c09abb45b642e405b4e31865b4549cd5b104e755b03cc9f5b0107145aaf22835aabb59f
  | 8, 7 => 0x7656ba3b75c248c775ae762f75a3384475846a72757993917546e97a74b531aa744b2fc67433b9e774211ddd741e5852741b9d7c73f5bfea73f2d57473ed845973d8428573d65445739aba4d72f0848b72de8bd97265fc27724be98d716e180b712eded37124643071219ea570c409cc709f29e0709007b36ff842d26fed42076fe72bac6f18262b6efb5b9c6ecbe70b6e9f6f316def1a866dedef186deb298d6ddf9bf86ddf391b6db8b9526db13d6a6d9071996d7021b16d0443e06ccba2d86caaddd26c7230226c3fb0cc6c2af9786c21c35c6be756ea6bc50eb06ba28d866b6945db6ad2bbe86aad1ab56aa615616a49ed7c69dfb63469b0504269a020e9
  | 8, 8 => 0x817d0fd4817a4a4980f8674380bf2f298096d1e380761e00805cdfa18059a2527fdacc907fd0a08c7f4e6f717f4caa8d7f3218677f07cb617eb1fcf27e7070f57e6dab6a7e439ce07e29b6107ddf8e827dbe67387cd1c3137cacc4a47c9d6db97c6652a27c64df8a7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af7a32246e7a12c5ce79fca58d79eed83c79eac4a4794b58b6790c87ae78e8b0d578bbf1df789c2ad678684b4e781bbe887806fb3477d1f37a77cf2def778082467761408c7703944876f5200b769239d8768099a4
  | 8, 9 => 0x8faf63b68fac9e2b8f9deae28f7e85b78f76f72b8f532f108ed83cbc8ebfc4d98ebcff4e8e51afca8e446f9c8e2d228d8e2a5d028dbb17a38d8d8c8c8d7d2b808d7050208d6ad0bf8d6196138cf9d90f8cf5db518ca131358ca08ee28bfe1f158bf9ac1f8bf8ef468b44b64e8b313f378af95f2b8af699a08af104c38aebb8cd8abc432d8a59084f8a4c21108a31c07589e55ab8896abc1d891d8b73888c16d288895147887fc3178836d176878f7c00878bfb77873abcfc873a781286b3f4e886b12f5d869920c38679d8ee866a8faf863e8dca84a4eb0984833e2e84554d6183f51b858379858d8335bccb831979238315e72a82fcaaae82912c5381825f16
  | 8, 10 => 0x9f7083209e3da5289e2ebeaa9d9b0b2d9d99e6009d88b8ae9d74f3089d5b548d9d4346a79cf9dcd99cc887c49c702a6a9c35912b9c2db8489bdba5659b2729919a1ae87b99f3538199e605dd9980045f99563c299953801d98a02c339856c76d97f29c19973ed5bb971b78fa971b0b0c96f806e596bfd52d9631d63d96135d6e961097e395a5e402958b1c459535e3b29529cc2b94964da3946db52f943c37c09403e07a93ef512a93ed392e93b4f316936e5d7d92e0a5cc92b76c1d924c0e4492271bc392251e7692239134920fb90a920cf37f9176e311916cbbed913f15cc913ca0a89117501e90f3b9b090bdf752904481bd9016997d90063eec8fd5b827
  | 8, 11 => 0xac0707d9ac040c56ac03c689abb93d63aba938e9aba72f48ab8d39dcab658904ab623f55ab5143c1ab346810ab31a285aaf8f363aaab0016aa8f5ebaaa83b7faaa3c91deaa179779aa085ec7a9c4022ca9a9ef92a920f00ca9167427a89c5e09a87d0737a854886da8249728a7d6ccb2a7b45779a7451c10a7325707a707e295a6ccf1cda6ca2c42a69ea38aa676e48fa6762c30a624e046a6132c8fa609bc34a5b90342a5979a20a4df4548a493f4f9a408e3d7a3bc95ada390573ea381d7eaa34944c9a2dc573ea2856c09a230c1eda22ad984a1f93924a1dd5d1fa1227608a11191f4a0cdf1f5a0580e3aa01ea3699fe86e8d9fdffdca9fabd1cf9f796eda
  | 8, 12 => 0xbceb6dddbca839f7bca76cc7bc61b383bc4588b9bbe65413bb5aa7dabb57e24fbad4500eba7e2584ba5dd02cba0ff7aaba0d321fb97c442db9797ea2b9344ae2b91bb9acb917cd8fb8a6039ab87c35b6b7f3667ab777c4cfb74b13ccb6e81122b6c6f64cb574d8fab54ee1f2b5416367b3f98d29b3a73663b398956eb38bd90ab36f1e86b3294770b2fc440cb2f97e81b2eae545b2c58594b2846bcbb2840b19b270e6dfb1c7f7b8b1b9b89cb1935d20b1902a73b1835a13b07786a3b074c118afe6373aafb0ccd5af18598aaedf1bd4ae99b408ae42d19aae04ca34ae0204a9ade478c5ad414d38ad3efc7bacfa78fdacf8891eacf5c393ac857047ac6a2aea
  | 8, 13 => 0xcd221a8ccd12eb77cd087d4bccf611f9cca371dacbf8a2e1cbf453a8cbc2a3a1cba16045cb9ed109cb4cccc0cb0bf4d2caff024acacc134fcaada87dcaa8a944ca6f605dca247a61c9c5b1c5c9c2ec3ac99f71c2c9819739c93813c2c8755623c8056c20c7b2b977c74fc98cc749d4ecc6b13515c665ab70c5abd254c57e8c6bc56e85b2c4fea445c4c3a943c439c78cc401c7bcc397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc249bed2c23db30dc2054b3fc202163fc1c961a3c1c7c6d9c1a17268c1905420c0b1d38bc05ae385c01f313fbf6310eabf604b5fbf4b6b8dbe91cc00be9151c1be3cff8dbe137c31bde04f65bdadf2e6
  | 8, 14 => 0xdd4e61d9dd2676c2dc400327db9cc1d4db22e5a3db1f1e4fdb1011a3dadfddefda67937ed980a4dad92f797bd909a4cbd902d596d8d3cd99d8bf007fd88972f7d886ad6cd76b586dd7575791d744e4e4d70629ebd6d774dfd64c5e49d5a17579d58cc4afd57b2f68d56e1b5dd54d50f2d513864bd4faffb6d4f91132d4f48d21d4e71ac7d4a765cad4a70246d4a43cbbd4950c5cd46d5c29d4289873d4029aa7d3803890d3261dd9d303e22ad2ef6187d2e7ae7fd2cc32a8d292fa8ed220727dd2093797d170931fd134612bd0ca075ad0198869cf7e006acf2bfc21cf1e1ca8ceeac8afcee80324cee4c0d7ce791111cdfdc547cdaa8891cd75390ecd3d5fe9
  | 8, 15 => 0xeec995ddee936416ee43f5cfedd61869ed87fde6ed4cb68ced407379ec49cb77ec02065ceb9a0147eb6e52dfea5ac554e9f35729e9b0e5b2e955a311e8a34a82e8975068e857eb01e7b46f4be7a23e5ee7919837e7484ecae6e03b4ae6dd75bfe6c9add1e6b6c017e682d354e646e807e642a797e60659a2e548998ee5439b84e5427ecae4fa4eb6e4f1973be4ee52bee3e7eb29e3db6be9e2b31bb3e2699555e2079320e15a8946e10884fde052c65fe01b008ce0183b01dffc3c88dff6d8e6dfdf8bdfdfb9ecf3df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de745541de2863bfde2301cdddcd7784dd82e64b
  | 8, 16 => 0xffdd1f43ff6babe3ff4ee851fea82cddfe2600bafe1aa226fe02d276fdae81a5fd22c8dffcfd74c7fc959272fc1715cdfbd7cab9fbb7c077fba4bd59fb97cd91fb443382faea3f8cfad91c3efa8ae9a3fa3b72c5f9cf5244f98822def886cad6f8213c27f81e769cf7e6f7f4f7cf37def7cd2e3af7cc7253f7984b9cf7705476f6b1a46cf65271f2f5d284e5f5b7f4c5f50052a3f4ea3e47f4e5aef1f4a87c20f4a27137f4063ffcf3f7ad9df3481209f2d80fa1f2d2750bf2b86089f29d48ebf2721ab8f2301733f1585dc2f1551f9cf11ca230f0ec9208f0ca0198f0c94cbff09d6ea6f09436ceeffe5403ef602a22ef463ff4
  | 9, 0 => 0xfb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fe01b008ce0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd8e70a8f485e9baae7be7163e7b9511f56aa6156163e0daa35c4f4d0e586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f000f000f000f000f000f000f000cc88888800000000cc88888800000000ff00f000f000f000ff00f000f000f000cc88c88800000000cc88c88800000000ffff000000000000ffff000000000000ff88f888f000f000ff88f888f000f000cccccccc00000000cccccccc00000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cc888888cc000000cc888888cc000000cc88c888c000c000cc88c888c000c000cc00cc00cc00cc00cc00cc00cc00cc00ccccccccccccccccccccccccccccccccf888f888f000f000f888f888f000f000cc00cc0000000000cc00cc0000000000
  | 0, 2 => 0xff000000ff000000ff000000ff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00cc00cc000000000088888888000000008888888800000000ffffffff000000000000000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafffffffff000f0000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xf000f000f000f000ff00ff00ff00ff0055555555555555555555555555555555ffaaaaaaffaaaaaaffaaaaaaffaaaaaacc88cc88cc00cc00cc88cc88cc00cc00aaaaaaaa00000000aaaaaaaa0000000033333333333333333333333333333333fc00f000f000f000fc00f000f000f000fffff000f000f000fffff000f000f000
  | 0, 4 => 0xcccc8888cccc8888cc888888cc888888ffff000000000000cccc000000000000aaaa8888000000008888888800000000ff00000000000000ff000000000000000000000000000000ffffffffffffffffffaaaaaa00000000ffaaaaaa00000000ccccccccc000c000ccccccccc000c000ffaafaaaf000f000ffaafaaaf000f000
  | 0, 5 => 0xcc888888cc888888cc888888cc88888833333333ffffffff33333333ffffffffffffaaaa00000000ffffaaaa00000000cc88cc88cc88cc88cc88cc88cc88cc88ff88ff88ff00ff00ff88ff88ff00ff00f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f0aaaaaaaaaaaa0000aaaaaaaaaaaa0000ff00f000f000f000ff00000000000000
  | 0, 6 => 0xff0fff0fff0fff00ff0fff0fff0fff8888888888888888cc88cc88cc88cc88cc88cc8800000000cc88cc8800000000ffaaaaaaff000000ffaaaaaaff000000cccccccccccc0000cccccccccccc00000000ffffffffffff0000ffffffffffff88888888888888888888888888888888ffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 7 => 0xffffffff00000000ffffffffffaafaaa00000000ffaafaaa0000000055555555ffffffff55555555ffffffffffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffffc888c888c888c888cc88cc88cc88cc88cc88c888c888c888cc88c888c888c888cc88888888888888cc88888888888888
  | 0, 8 => 0xcccc0000cccc0000cccc0000cccc0000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff000000000033777777337777773377777733777777ff00ff00ff00ff00cc00cc00cc00cc00ffffaaaa00000000ffaaaaaa00000000aaaaaaaaa000a000aaaaaaaaa000a000ffaafaaafaaafaaaffaafaaafaaafaaa
  | 0, 9 => 0xffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaa8888aaaa8888aaaa8888aaaa8888ff00f000ff00f000ff00f000ff00f000cc33cc33cc33cc33cc33cc33cc33cc33fffff0f0f0f0f0f0ffff000000000000ffffcccc00000000ffffcccc00000000
  | 0, 10 => 0xffff0000ffff0000cccc0000cccc0000ffffcccc00000000cccccccc00000000ffff000000000000ffff0000ffff0000ffffffff00000000cccccccc00000000f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaa0000aaaaaaaa0000000033333333cccccccc33333333cccccccccccccccccc00cc00cccccccccc00cc00
  | 0, 11 => 0xffaaff00ff00ff00ffaaff00ff00ff00ffaaffaaffaaffaaffaaffaaffaaffaaaa00aa00aa00aa00aa00aa00aa00aa00aaaaaaaa22222222aaaaaaaa22222222f0f0f0f0f0f0f0f0f0f0000000000000fffff0f0f0f0f0f0fffff0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0aa88aa88aa00aa00aa88aa88aa00aa00
  | 0, 12 => 0xcccccccccccccccccccccccc00000000ffff888800000000ffff888800000000ccccccccc0c0c0c0ccccccccc0c0c0c000ff00ff00ff00ff00ff00ff00ff00ff333333333333ffff333333333333ffffcccc8888cccc8888cccc8888cccc8888ffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000eeee0000eeee0000
  | 0, 13 => 0xcccccccccccccccccccc000000000000cccc000000000000cccc000000000000ff00ff0000ff00ffff00ff0000ff00fff0f0f0f0f0f0f0f0c0c0c0c000000000bbbbbbbb00000000bbbbbbbb00000000cccccccccccccccc0000000000000000f0f0f0f0f000f000f0f0f0f0f000f000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 14 => 0xeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaacccccccccccccccccc00cc00cc00cc0033333333000000003333333300000000fafaf0f0f0f0f0f0fafaf0f0f0f0f0f0fffffffff0f0f0f00000000000000000f0f0f0f0f0f0f0f0ffffffffffffffffaaaaaaaa00000000aaaa0000000000000fff0fff0fff0fff00ff00ff00ff00ff
  | 0, 15 => 0xffffccccffffcccc00000000000000000000ffff3333ffff0000ffff3333ffffffffffff00000000ffff000000000000ffff0000ffff00000000000000000000ffffccccffffccccccccccccccccccccffffffffffffffffcccccccc00000000cccc888800000000cccc88880000000088888888888800008888888888880000
  | 1, 0 => 0xff00ff00ff00ff00ff000000ff000000aaaaaaaaaaaaaaaaaaaa0000aaaa0000bbbbbbbb33333333bbbbbbbb33333333fc00fc00f000f000fc00fc00f000f000f0f0f000f000f000f0f0f000f000f000ffff0000cccc0000ffff0000cccc0000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000
  | 1, 1 => 0xaaaaaaaa88888888aaaaaaaa88888888ffff0000ffff0000ffaa0000ffaa0000aa55aa55aa55aa55aa55aa55aa55aa55ffffffff00000000eeeeeeee0000000055555555000000005555555500000000ff00ff00ff00ff00cc000000cc0000003333cccc3333cccc3333cccc3333ccccff00ff00ff00ff00ff00000000000000
  | 1, 2 => 0xffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000000ffff0000ffff00000000ffff0000ffff0f0f0f0f0f0f0f0f0000000000000000cccccccccccc0000cccc0000cccc0000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0fffff0f0f0f0f0f00000000000000000f0c0f0c0f000f000f0c0f0c0f000f000
  | 1, 3 => 0xffff0000f0f00000ffff0000f0f00000aaaa0000aaaa0000aaaa0000aaaa0000eeeeeeee00000000eeeeeeee00000000aaaa888888888888aaaa888888888888f000f000f000f000fc00fc00fc00fc00ffffffffcccccccc0000000000000000ff00ff00f000f000ff00ff00f000f000cccccccccccccccccccc0000cccc0000
  | 1, 4 => 0xa8a8a8a800000000a8a8a8a800000000ffff000088880000ffff000088880000aaaaaaaa00000000aaaaaaaaaaaaaaaa33773377337733773377337733773377bbbbbbbbffffffffbbbbbbbbffffffffffffffffffffffffcccccccccccccccc00000000ffffffff33333333ffffffffaaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 1, 5 => 0xaaaaaaaaaaaaaaaa8888888800000000cccc8888cccc0000cccc8888cccc0000cccccccc88880000cccccccc88880000ffff8888ffff88888888888888888888ffaaffaa00000000ffaaffaa00000000cccccccc00000000ccccccccccccccccff00ff0000000000ff00ff0000000000ffffffffff00ff000000000000000000
  | 1, 6 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000cc000000ffff0000cc00000000000000ffffffffffffffff00000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffaaaaffff0000aaaaaaaa0000000088888888ffffffff88888888ffffffffaaaaaaaaaa000000aaaaaaaaaa000000
  | 1, 7 => 0xfcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0ffffccccccccccccffffccccccccccccffffffff00000000ffaaffaa00000000aaaa8888aaaa0000aaaa8888aaaa0000cccccccccc000000cccccccccc000000cccccccc000000000000000000000000cccccccccccc0000cccccccc00000000aaaaaaaa55555555aaaaaaaa55555555
  | 1, 8 => 0xfaaafaaafaaafaaaffaaffaaffaaffaa44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa00cccccccc00000000cccc00000000000000000f0f0f0f0f0f00000f0f0f0f0f0faaaa8888aaaa888888888888888888883333ffff3333ffff3333ffff3333ffffaaaaaaaa88880000aaaaaaaa88880000
  | 1, 9 => 0xffffffff00000000ffffffff0000cc88cc8888888888cc88cc8888888888ffffffffffffffffff00ff00ff00ff00ffffffffffff0000000000000000000077777777777777777777777777777777aaaa888800000000aaaa888800000000ffff0000aaaa0000ffff0000aaaa0000ffaaffaaff00ff00ffaaffaaff00ff00
  | 1, 10 => 0xcccc3333cccc3333cccc3333cccc3333aaaaaaaaaaaa0000aaaa0000aaaa0000ffffffff00000000cccc000000000000f000f000f000f000ffffffffffffffff0000000000000000ff00ff00ff00ff00fc00fc00fc00fc00fc00fc00fc00fc0077777777ffffffff77777777fffffffff000f000f000f000ff00f000ff00f000
  | 1, 11 => 0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaa888888888888888800ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffffffff000000000000ffff0000000000000000000000000000f0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 1, 12 => 0xffff00000000ffffffff00000000ffff0000ffff5555ffff0000ffff5555ffffaaaaaaaaaaaaaaaa5555555555555555ffccffccffccffccffccffccffccffcc00005555ffffffff00005555ffffffffee00ee00ee00ee00ee00ee00ee00ee00fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 13 => 0xf000f000f000f000ff00ff00f000f000aaaaaaaaaaaaaaaaaaaa000000000000aaaaaaaaffffffffaaaaaaaaffffffffff888888ff888888ff888888ff888888ffffcccc00000000ffff000000000000fffffffff000f000fffffffff000f000f0fff0fff0fff0fff0fff0fff0fff0fffff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
  | 1, 14 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cccccccccccccccc33333333333333330f000f000f000f000f000f000f000f00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa00003333ffffffff33333333ffffffffcccccccc88888888cccccccc88888888aa88aa8800000000aa88aa8800000000
  | 1, 15 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ff00ff00ff00ff0000ff00ff00ff00ff00000000ffffffffffffffffffffffffaaaaaaaa000000008888888800000000ffff0000cccc0000ffff000000000000555555555555ffff555555555555ffff77777777000000007777777700000000
  | 2, 0 => 0xffff0000cccc0000cccc0000cccc0000cccccccc33333333cccccccc33333333ffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaa000000000000aaaa0000000000003333333333333333cccccccccccccccc99999999999999999999999999999999ffffaaaa00000000aaaaaaaa00000000ffff0000ffff0000cccc000000000000
  | 2, 1 => 0xf0f0f0f0f0f0f0f0a0a0a0a000000000f0a0f0a0f000f000f0a0f0a0f000f0000000ffff0000ffff3333ffff3333ffffffffff00ff00ff00ffffff00ff00ff00ffffffffffffffffcc00cc00cc00cc00ffffaaaaffffaaaaffaaaaaaffaaaaaafffff0f000000000fffff0f000000000ffffffffffffffffcccc0000cccc0000
  | 2, 2 => 0xff0000ffff0000ffff0000ffff0000fff000f000f000f0000000000000000000ffff0000ff000000ffff0000ff000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000003333ffffffff00003333ffffffffffffffff0000000000000000ffffffffffccffccff00ff00ffccffccff00ff00ff00ff00ff00ff00ee00ee00ee00ee00
  | 2, 3 => 0xa8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a0ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffffffff0000ffff000000555555005555550055555500555555cccccccccccccccccc88cc88cc88cc88f000f000f000f000c000c000c000c000cccc888888888888cccc888888888888ffffffffffffffffffff0000ffff0000
  | 2, 4 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffffffffff00000000ffffccccffff0000cccccccc00000000aaaa5555aaaa5555aaaa5555aaaa5555aa88aa88aa88aa88aa88aa88aa88aa88ccccccccffffffffccccccccffffffff44444444cccccccc44444444cccccccc44444444000000004444444400000000
  | 2, 5 => 0xffffffaaffffffaa0000000000000000f0fff0fff0fff0ff0000000000000000ffff000033330000ffff000033330000ffff0000ffffffffffff0000ffffffffffffff00ffffff00ff00ff00ff00ff000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccccccccccc8888cccccccccccc8888cccccccccccccccccccccc00cccccc00
  | 2, 6 => 0xaaaaaaaaafafafafaaaaaaaaafafafafffffff00ffffff00ffffff00ffffff00ffffffffff00ff00ffffffffff00ff00fffffffff0f0f0f0fffffffff0f0f0f0ffffffff00000000ffffffff0000fffffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffff000000000000ffff0000
  | 2, 7 => 0x88888888cccccccc88888888cccccccc0000ffff0000cccc0000ffff0000ccccccccccccccccccccccccccccffffffff8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeff88ff88ff88ff88ff88ff88ff88ff88
  | 2, 8 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffccccffffccccffffccccffffcccccccccccceeeeeeeecccccccceeeeeeeeeeeeaaaaeeeeaaaaaaaaaaaaaaaaaaaa00ff000000ff000000ff000000ff0000ffffffffff00ff00ff00ff00ff00ff00ccccccccffffccccccccccccffffcccc
  | 2, 9 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000ffff0000ffffff00ffff0000ffffff002222222222222222222222222222222200000000aaaaaaaa00000000aaaaaaaaffffffffccccccccffffffffcccccccc333333333333333333333333ffffffffffccffccffccffcccccccccccccccccc0000ffff000000000000ffff00000000
  | 2, 10 => 0xfffffffffffff0f00000000000000000ffffffffffffffffffaaffaaffaaffaaff00ff0fff00ff0fff00ff0fff00ff0fffffffcc00000000ffffffcc00000000cccccccccccccccccccc8888cccc8888ffffffff00000000f0f0f0f000000000ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc
  | 2, 11 => 0xffffffff00000000ffffff00000000000000ffff00ffffff0000ffff00ffffffffff0000fafa0000ffff0000fafa0000aaaaaaaa0000000000000000000000000000000000000000fffffffff0f0f0f033333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffbbbbaaaabbbbaaaabbbbaaaabbbbaaaa
  | 2, 12 => 0xff00ff00ffffffffff00ff00ffffffff00000000ffffffff00000000ccccccccfafafafa00000000fafafafa0000000033003300330033003300330033003300f0f0f0f0f0f0f0f0808080808080808000550055005500550055005500550055f0f0f0f0f0f0f0f0fffff0f0fffff0f0ff00ffffff00ffffff00ffffff00ffff
  | 2, 13 => 0xccccccccddddddddccccccccddddddddffccffccffccffccff00ff00ff00ff00fafafafaf0f0f0f0fafafafaf0f0f0f088888888880088008888888888008800fff0fff0fff0fff0fff0fff0fff0fff00000ffff0000ff000000ffff0000ff0055554444555544445555444455554444fffffffffffffffff0f0f0f0f0f0f0f0
  | 2, 14 => 0xfffffffffafafafa0000000000000000111111111111111111111111111111115555555550505050555555555050505000cc00cc00cc00cc00cc00cc00cc00ccf0fff0fff0fff0fff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f0f0f00000f0f0000aaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaa
  | 2, 15 => 0xffffffff0000ffffffffffff00005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaffffffff88888888ffffffff88888888ccccccccccccccccccccccccc0c0c0c0ffccffcc00000000ffccffcc00000000000000000000000000ff00ff00ff00fff0f0f0f0f000f0000000000000000000
  | 3, 0 => 0xffffffffcc00cc00ffffffffcc00cc0000ff00f000ff00f000ff00f000ff00f000005555000055555555555555555555ccccccccccccccccccccffffccccfffff0faf0faf0faf0faf0faf0faf0faf0faffffaaaaffffaaaa0000000000000000fffff0f0fffff0f0fffff0f0fffff0f055555555550055005555555555005500
  | 3, 1 => 0xffff0000ffff0f0fffff0000ffff0f0fffffffff0000ffffffffffff0000ffffffffffffffffffff3333333333333333ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33fffffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000
  | 3, 2 => 0xffff0000fff00000ffff0000fff0000088888888aaaaaaaa88888888aaaaaaaacccccccc88008800cccccccc88008800ccccccccccccc0c0ccccccccccccc0c0ffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffff0000ffffaaaaffff0000bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaafcfcfcfc00000000fcfcfcfc00000000
  | 3, 3 => 0xffffffff00000000ffffffffffffffffffff0000ffff0000fcfc0000fcfc0000f030f030f030f030f030f030f030f030f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000
  | 3, 4 => 0xcccccccccccccccccccccccc888888883333333333333333ffffffffffffffff0000000000ff00ffffffffffffffffff00000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000ffffccccffff0000ffffccccffff00000000333300003333000033330000333388888888808080808888888880808080
  | 3, 5 => 0x3333333333333333ff33ff33ff33ff33ff33ff33ff33ff33aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000cccccccc0000cccccccccccc0000cccc00000000ffffcccc00000000ffffcccc00fc00fc00fc00fc00fc00fc00fc00fcffffffff33333333ffffffff33333333
  | 3, 6 => 0xffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0cccc8888cccc8888cccc0000cccc0000ff00ff00ff00ff00ffaaffaaffaaffaaffffff0000000000ffffff00000000000000000000000000ffffffff00000000
  | 3, 7 => 0xff000000ff000000ff000000ff00f0f0f0f0f0f0f0f0fff0fff0fff0fff00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0aaaaaaaa0000aaaaaaaaaaaa0000aaaacccccccccccccc00cccccccccccccc0055555555555555554444444444444444
  | 3, 8 => 0xffffffffffffffff00000000ffffffff0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f00aaaaaaaaaaaaaaaaaaaaffffaaaafffffafafafafafafafafafafafafafafafaaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000
  | 3, 9 => 0xffff0000f0f00000ffff0000f0f055005500550055005500550055005500ffffffffffffffff0000000000ff00ff333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaaffffffff00000000ffffaaaa00000000555555555555000055555555555500008888888888888888cccccccccccccccc
  | 3, 10 => 0xcccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33f0fff0fff0f0f0f0f0fff0fff0f0f0f0ffff0000ffff3333ffff0000ffff333300003333000033333333333333333333f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222
  | 3, 11 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ffffffccffffffcc0000000000000000ccccc8c8ccccc8c8ccccc8c8ccccc8c8ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaaffaaff00ffaaff00ffaaff00ffaaff00
  | 3, 12 => 0xddddddddddddddddccccccccccccccccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ff000000ffff000000000000f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0303030303030303033223322332233223322332233223322
  | 3, 13 => 0xffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000f0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcffff8888ffff8888ffff8888ffff88880000000000000000cccccccccccccccc0f0f0f0f0f000f000f0f0f0f0f000f00ffff0000ffffaaaaffff0000ffffaaaaf080f080f080f080f080f080f080f080
  | 3, 14 => 0xff0fff0fff0fff0fff00ff00ff00ff00f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0f0000ffff0000ffff0000ffffffffffffffffffff00000000aaaaaaaa00000000ffff0000ffff0000ffff0000ffffffffffff0000fcfc0000ffff0000fcfc0000ffff0000ffff0000ffff3333ffff3333
  | 3, 15 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffff0000aa000000ffff0000aa000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc33333333330033003333333333003300fffffffffff0fff00000000000000000ffffffffff00ff00ffffffff0000000033337777333377773333777733337777cccccccc88888888cccccccc00000000
  | 4, 0 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000cccccc88cccccc88cccccc88cccccc8800ff00ff00f000f000ff00ff00f000f0ffffffffccccccccccccccccccccccccaaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ffffeeee00000000ffffeeee00000000
  | 4, 1 => 0xff00ff0000000000ff00ff00000000000000ff000000ff000000ff000000ffccccccccc8c8c8c8ccccccccc8c8c8c8ffffffffffffffffeeeeeeeeeeeeeeeeccccccccccc0ccc0ccccccccccc0ccc0cccccccccfcfcfcfcccccccccfcfcfcfffffffffaaaaaaaa000000000000000033333333777777773333333377777777
  | 4, 2 => 0xcccccccccc88cc88cccccccccc88cc8800000000555555550000000055555555ffffffffaaaa0000ffffffffaaaa0000ffffaaaa00000000ffff000000000000ffffffff00005555ffffffff00005555eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55445544554455445544554455445544ccccddddccccddddccccddddccccdddd
  | 4, 3 => 0xffff0000ffffffffffff0000ffff0000ffffffffffffffffaaaaaaaa00000000ff00ff00ff00ff00ffffffffffffffffccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffffaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaacc000000cc000000cc000000cc000000
  | 4, 4 => 0xffff3333ffff33333333333333333333ccccccccccccccccccccc0c0ccccc0c0ff00ff00ff00ff00ff00ff00ffffffffeeee0000eeee0000eeee0000eeee0000ffff0000ffffccccffff0000ffffccccf0f0f0f0f0f0f0f000000000f0f0f0f000000000cccccccc00000000ccccccccffffffff00000000ffffcccc00000000
  | 4, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000eeeeeeeecccccccceeeeeeeeccccccccaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffffffaa00000000ffffffaa00000000
  | 4, 6 => 0xff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000333333333f3f3f3f333333333f3f3f3fffffffffffccffcc0000000000000000
  | 4, 7 => 0x33333333222222223333333322222222ffffffffff000000ffffffffff000000f000f0f0f000f0f0f000f0f0f000f0f0ccddccddccddccddccddccddccddccddffffffffffffff0000000000000000000000ffff0000ffffffffffffffffffff0000cccc0000cccccccccccccccccccc55555555444444445555555544444444
  | 4, 8 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa000000000000000054545454545454545454545454545454cccccccccc00cc00cccccccc000000003333333333333333333333330000000000000000ffffaaaa00000000ffffaaaa8888888888888888888888880000000000ff00ff00ff00ff00cc00cc00cc00cc
  | 4, 9 => 0xff00ff0000000000ff00ffababababababababababababababababffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff555500000000333333330000000033333333ccccccccccccccccffffffffffffffffffffffffffff0000ffffffff00000000aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 4, 10 => 0xff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc00000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f00000f0f00000f0f0ffff0000ffff0000ff000000ff00000088888888888888888888000088880000ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffff
  | 4, 11 => 0xcccccc00cccccc00cccccc00cccccc00ff03ff03ff03ff03ff03ff03ff03ff03ffff0000aaaa0000ffff000000000000000000000f0f0f0fffffffffffffffff0000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff333333330000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000
  | 4, 12 => 0xaaaaaaaaaaffaaffaaaaaaaaaaffaaffbbaabbaabbaabbaabbaabbaabbaabbaa3333333330303030333333333030303000000000ff00ff0000000000ff00ff00cccc8888cccc8888888888888888888833333333333333330000000000000000ffffffffffffffffff00ff0000000000ff00ff00ff0fff0fff00ff00ff0fff0f
  | 4, 13 => 0xffff0000ffff0000000000000000f000f000f000f000f0f0f0f0f0f0f0f0aaaabbbbaaaabbbbaaaabbbbaaaabbbbccccccccffccffccccccccccffccffcc000000000000ffff000000000000ffff55555555555555555555000055550000f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffffffffffff000000ff000000
  | 4, 14 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffceecceecceecceecceecceecceecceeccffffaa00ffffaa00ffffaa00ffffaa00fffffcfcfffffcfc0000000000000000ffffffffffffffff0000ffff0000ffff
  | 4, 15 => 0xfcfc0000fcfc0000fcfc0000fcfc000055555555555555550000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffaaffaaffaaffaa0000000000000000f0f0fffff0f0fffff0f0fffff0f0ffffffccffccffccffcc0000000000000000000000000f0f0f0f000000000f0f0f0fffffffccffffffccffffffccffffffcc
  | 5, 0 => 0xffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 5, 1 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff8888888888888888ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000
  | 5, 2 => 0xffffffffffffaaaaffffffffffffaaaa0303030303030303030303030303030300aa00aa00aa00aa00aa00aa00aa00aafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505fefefefefefefefefefefefefefefefeffffffffaa00aa00ffffffffaa00aa00
  | 5, 3 => 0xfafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffff00ffffff000000000000000000ffffffffaaaaaaaaffffffff00000000eeeeeeeeeeeeeeee0000000000000000fffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffcccc
  | 5, 4 => 0xffffffffffffff00ffffffffffffff00fafafafafafafafa0000000000000000ffffff00ffffff00ffff0000ffff0000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfafaf0f0fafaf0f0fafaf0f0fafaf0f0fffffffffffffffffcfcfcfcfcfcfcfc
  | 5, 5 => 0xffffffffffffffffaa00aa00aa00aa00f0f0f0f0fffffffff0f0f0f0fffffffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffaaaaffffaaaaffff0000ffff0000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffcc
  | 5, 6 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0ffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f055550000555500005555000055550000
  | 5, 7 => 0xfffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffccffccccccccccffccffccccccccccfffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccccccccccccc8888888888888888
  | 5, 8 => 0xcccc0000cccc00000000000000000000ffffffffffffffffffffffffccccccccc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0eeeeeeeeeeeeeeeeccccccccccccccccffcc0000ffcc0000ffcc0000ffcc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0703400400c0503000400c0902c00400c0202800400c0902000400c0701800400c0501000400c02004004
  | 5, 0, 0 => 0x60240281b00142300c050281b500c2201c0a0014030142104800500c200140a00140307c0a06c00500c050041e0014030740700400500c070701b0014030141b06800500c190041200141805c01048005038160541404d4030140a04811500c100240100140f0380902c005
  | 5, 0, 1 => 0xc050482e0014030140105000504016098140014030a0010480050b40e01c2c0014030401603400506024004120014030ac2a02800508c030140104940f0380703400500c050041b0014030140a0a400500c1f004120014030a00a06c00503c0e01c2700141005826094005
  | 5, 0, 2 => 0xc1605414001405004120c800503c030143900140f00c070e000508c0307c0a06d4030281b0dc00500c100240a00142303c0e01c36500c070d4120014030d00702800500c050cc120014050281b0c800500c050043100142d0c00702800503c0301c2f00142303c0e01c2f5
  | 5, 0, 3 => 0xc050281400140f0380902000500c400140100140f0380701800500c280281204d40301c0805000500c2b0a8010014030140a06c005038070bc3f0014030f80502800500c050283d0014030f00700400508c0307c0104940f01c2f0ec00500c010483700142303c0e07c3a5
  | 5, 0, 4 => 0xc190281b00140f038070bc00503c0e01c440014030584305000500c0702c1400140e1080702800500c10058060014030140a10400500c070b01b00140301401048005
  | 6, 0, 0 => 0x30401613c1b00180000c4e0580a06c00600003090070281b00180003c0e10c3113400600003040160044c00180000c4b058010480060000f038160543100180003c0702c310ec006000030f0100580100180003c0e0584a0480060000f040160bc3b001800124030400a0481360000f038070701200180003c0e01412068006000480401611c12001800118450580a048136
  | 6, 0, 1 => 0x2300c1001c0a06d8000400a06c3216400600003040160045800180003c1610c310ec0060000f040570c40014d80000c10058330a40060000301c0102c1200180003810058560c40060002315410058010498000381005854130006000030400a0c41314d800038100043104c53600003040160285200180000c100283d1340060000e040160485100180000c100585006c006
  | 6, 0, 2 => 0xe040161501400180000c100581218c0060000f040161886100180003c10058600c4006000030580110c1200180000c5f0580104800600003178160045d001800168100281b0c800600003040161701a00180000c10058120b800600003040160041400180000c1016c010480060002303c10058570c580008c0f0381f0283160000f038070b01e00180016803040010c4006
  | 6, 0, 3 => 0x3040161b8140018000386d0580a0480060000f038070201400180003c0e0ac2a00400600003040011b01200180000c100586b068006000100580a0f432001800038101501214c6a600003040690281b001800038101a067048136000660401611c3100180003c0e01c0a0bc0060000f038050281b00180000c100586506c0060000301c01048640018001680304033048006
  | 6, 0, 4 => 0x3040070041b001800118100281204c53600010004120ec1314d80000c05028120001360000f038071d83100180000c1001c0a0a4006000030401606c7500180008c0f0380502812600003040740041200180000c1606c1a19000600003040160281b1cd8001c82300c1000412600003040160287100180003810158121340060002303c0e028121c180000c100586f06c006
  | 6, 0, 5 => 0x3058010786400180008c0f07c0a0483b600003178070281b0018001f410028121f053600003040161ec1b0018000380702c310fc00600003040161e81400180000c4e05801048006000030900700412001800038100582f0fc00600003040161e41200180000c100580a1e00060000f0585710c31001800038450586704813600010058560483b00180000c1005877050006
  | 6, 0, 6 => 0x5a040010483200180003816150430486a60000f21c16028861f180000c100580a2140060000e058430c43f00180000c84058010480060002300c1001c0104980000c1020c0a06c0060008204016004120018000400104832164006000030401602014001800038810580a06c8060000f040470487f14d80003c031000502800600010028120c81314d80004016004121f8006
  | 6, 0, 7 => 0xf038160288d001800038100588c0c400600003040160048b001800060030400a06c00600003040690041200180003810058540c40060000f00c050281200180003c0e014010480060000e058010541204d800040160281b0c80060000f038162283100180000c1006c1a0005360000f04016048890018001201001c4704800600003220160281204d80000c10058010c4006
  | 6, 0, 8 => 0x304016004121cd80003c100580a048956000030400a06c0025180008c030580a06c646000100585615c1200180003c0e04016018006000030401624c1200180000c102480a06c006000030400a0481324580000c102400104800600082040160048f00180008c030401606c1a6000030281b1900014d80003c0e01c2c06c0060000f238070281200180000c1005833048006
  | 6, 0, 9 => 0x30ac160041400180000c10058012700060002303c0e26c0a04980000c10028141340060002300c1005801079800038100041226853600003264160281b00180008c0f038070b012600003040070482e00180000c10058331e000600003040070041400180003c0e01c0b05000600003040162601b00180000c100580125c96600003040010780014d800038450580a06c136
  | 6, 0, 10 => 0xf040160983100180000c870580a06c00600003040160b01b001800168030400a0f400600003040160a41a001800038100586b0b80060000e040160c4a100180003c0e05843050006000031780700412001800038450580a280136000480401611c1e00180003c0e074070680060000e040670481314d80003c9f0140a0480060002d040161889e00180000c100589d0c4006
  | 6, 0, 11 => 0xe204070281b00180000c101a00a0481360000e040680041204d80000c16028291900060000e108100580a00180000c100580a29c006000a6040160043100180000c10058a205000600003040830041200180000c100580a2940060000f03807048a400180008c0e07c0a0483f6000030401628c2e00180000c810580a04880600003040162881b1a98000388105801048806
  | 6, 0, 12 => 0x3040160782e001800060030400104800600003040162b41200180003c0e040090040060000f0401611cac00180003c0e07c0a0780060000f038050283100180000cab01c0a0480060002300c10058aa049800168030140a06c00600010058010483200180000c100580b050006000030580106c6400180004016028140c80060000e2a4160281b2a180008c030400a06c536
  | 6, 0, 13 => 0x82040070041200180e040161b81400013700003040010480025180008c03058010486460000f03810058440018000b4100587927800600003040920041200180003810058012c40060000304016028b000180000c10058012bc0060000f0385e01c6200180000c100140a06c00600003040162b81b00180003c1015c3113400600003004121900014d80003c0301c2c048006
  | 6, 0, 14 => 0xb50401600412001800040070281b0c8006000b4038100580a0498000b4100580a184006000030400a0a40014d80000c1001c010c4006000030400a06c5900180000c990580104800600048058470486400180000c100a8010480060000f038100582f00180003810058562cc006000030402a0281400180000c100580a2c800600003114160281204d8000384505801048136
  | 6, 0, 15 => 0x321c160041200180000c10058b90480060000f040980487c14d80003c0e058430c40060000e04016028b8001800040160282606c0060000f0381f0481a00180003c1015cb70486a60002300c100580a0a580000c1001c3304800600048040161b812001800168030400a06c006000030400106c0014d8000381001c540c40060002303c0e2d80702980008c0f0381d01c0a6
  | 6, 1, 0 => 0x2300c100041214d80000c160482e1900060000f038070701b0018001201005857048006000480401611c1b00180000c16004141900060000320407028120018000388101c010480060000f00c190281200180003c0e0640104800600003040162ec1200180003c05028120ec0060000f060170281200180000c100580a0f400600003040161e8122e980008c03040160041b6
  | 6, 1, 1 => 0x3014160281b0018001201011c1200053600003040163101200180000c100281b30c0060000f0401615cc200180012010058123040060005a00c050041200180000c100580a30000600082040160041e00180003810150b70c400600003040bf0281b0018002f8100586e06c006000032a416028122a1800038bd01c0a0480060000e2a416004122a180000c100580a2f0006
  | 6, 1, 2 => 0x3040160042900180000c10058330780060000f0381f0281b00180000c100580132c006000480401611cca00180003c030140a078006000c9040070281b00180000cc801c0a06c0060000f00c1d01c0a00180003c0e0740700400600023120100584704980008c0f038c707c0a60000304016004c600180000c100580131400600003040050041200180003c0e01c2c0c4006
  | 6, 1, 3 => 0x3040010485900180000cd20580a06c00600010058570c43f0018000381005856048006000030401b0684d0018000b41001c0a2780060004900c100281b00180000c100580a3440060000e04016150cb00180000c100581b0b80060002303c0e3400a049800040160281233c00600003040161881b00180003c0e01cce04800600003334160281b20180000c1002812330536
  | 6, 1, 4 => 0x2300c100580105180003c10058d70480060000304016004b300180008c0f0381f0281260005a00c1000412001800038a905850048a860000304016028d600180000c100482e0005360005a00c100281400180000c0a06c4d19000600003040010500014d80004007004120c80060000e0401635431001800120100584713000600003040160701b0018003500f038d3028126
  | 6, 1, 5 => 0xf00c050481a00180003c10058571300060000304016004dd0018000401606c1a0c80060000f038160c4dc00180036c100580a06cda600003040d90281b00180000c1d04016004006000820580104864001800198100584704800600003040162141a00180003c0e0880702800600003040d80281b00180000c100041e13400600010058010981200180008c03040160482e6
  | 6, 1, 6 => 0x3058330486400180003c0e01ce20c40060000304001048c3001800038161503119000600003040e10281b00180000c100580a32800600003040161e41b0018000580a06c640c80060000f3800e01c2c00180000c102fc010480060000304016004df001800378030140a04800600003058010c46400180003805028120fc006000030140a0481b00180003c070b0120ec006
  | 6, 1, 7 => 0x2300c100281b13580000c1001c0a0f400600003040160502e00180003c0307c0a0480060000f0381f0041200180000ce40580b06c00600082040160041b0018001f4870580a0487c6000100580a278e300180003c10058570500060000f0380710c31001800040160041e0c80060000e124100281204d80000c1016c0a048136060030400a0480004dc0000c0505801048006
  | 6, 1, 8 => 0x3004121346400180004016150260c40060000f00c050281b00180000ccd01c0a06c00600003348160041200180000c103a40a06c00600082040010480014d80000ce80400a06c0060000e040011b01204d8001240304001048006000e7040160281200180003c1015c1214c6a6000100580a06ce600180000ccd0580104880600003088100580a00180003c0e04016028e56
  | 6, 1, 9 => 0x2d040162781a00180008c03040160043160002d0385e01c0a0018001c8030400a06c006000c90580a06c640018003ac1005847048006000ea00c0502812001800038101503100053600003040160041200180003c0e10cb70c4006000100281b0c80014d80000c100580a05000600023208100580104980000c1000431000536000c90401606c1a00180000c100583306c006
  | 6, 1, 10 => 0x2300c1005833049800038100587a0501360002d0580a2786400180000c10058013b80060000f0381d01c2f00180000c10058013b40060002303810058540c580008c0f00c050281260000f038ec01c0a00180036c1005801048da600003040d90041200180003c0e01c0b32c00600023040160281b0c980000c10360010480060000f038100582700180000c100cc12000536
  | 6, 1, 11 => 0x30400a06c0024580015410058010480060000f0381610ccb00180000c103840104800600003040160048f001800038070b0120fc0060000f074070283b00180005801048640c8006000030400106c4d00180000c100580a3c00060002303c0e3bc0a0498000381001c560480060000f060240281200180000c100282913400600003220160281b00180012010058470c4006
  | 6, 1, 12 => 0x5a00c1006c1a00180000c103a401048006000033a0100041200180000c100580a06ca8600003040160c42e00180004016028290c8006000c90400a06c0014d80008c03040010484d60000f0401615c3100180003c030a00a0480060000f0381f0283100180003ce00c00702800600082040160482e00180020810058010500060000f0585710c121a980003c0e04016034006
  | 6, 1, 13 => 0x30400a0781314d800038100041e04c5360000f038073cc3100180008c0304016028a56000a604016004120018000b4100289e00053600003040161503100180003c03014010480060000e0585410c31001800038030140a06c00600023324100580a06d80003810058123c800600048040470484d00180032410058f106c006000033340700412001800040160041b0c8006
  | 6, 1, 14 => 0x2304016004120c980000c101a00a06c0060002d038100582c00180003810058013e000600003040f70281b0018001c803040010480060000f038070bc1200180003c0e04016048f66000030400a06cf500180008c2d040160289e600003040160f41a0018000400104832000536000030400a2dc1b00180003810058560780060000304016004f4001800168030281b190006
  | 6, 1, 15 => 0x3040ff0281b00180000c100281b3f80060000f03816028123f580000c100482e13400600003058010541200180000c10004141340060000e040161e83104d8003f0030400a048536000fc038100041214d80004016028263ec0060000322016004120018003e810058010480060000304016028f900180008c0f0381f0281e60005a00c100041e00180000c160283d190006
  | 6, 2, 0 => 0xf038100590304980000c10058470500060000f038100590200180000c100580a4040060000e040160050100180000ca901c0a06c0060000f27c4b0281200180008c0f038100582f6000030401600486001800324100580106c006000030400702814001800038a90580a314a860000e074070283f00180000c10004120009160000f07c0a0483b00180003c1005900050006
  | 6, 2, 1 => 0xf0401641c3100180008c5a00c100281b60000e040164181200180000c100586706c0060000f038430c40014d8000b410058012780060000f21c16260121f180000c2b058010480060010504016005040018001f4103600a0487c600003040120681314d80000c450580a06c00600082040160043100180000c2b0580a05000600003040160285c00180008c0f0380702c316
  | 6, 2, 2 => 0xf0390a01c0a0018004240e0400a0487360002303c0e058430c580003c030140a0c40060002303c0e07c1206980000c100580a1ac0060000e040160046b00180003c10059080c47c6000030400a0f40014d800038161581219000600010058120b832001800038100585609400600010058010503200180000c1005801048a8600003028121901314d800038010486404c536
  | 6, 2, 3 => 0x10c090160281b00180000c10004123d40060000f0383401c0a00180000c160281b1900060000305c070281b001800038100585630800600003040012dc1200180016803004121900060000f038070b00025980008c03040160283d6000030401606c1a00180000c10058330c40060000304016004a3001800000030140a06c0050000f0380742c310018000380301401048006
  | 6, 2, 4 => 0xe040161581b00180000c104380a06c0060000304016028fb00180000c10058010780060000f00c100582f00180000c100281b04c5360000e0400106c1314d8002081000412134006000030402a0041400180003c10058314340060000f0400715c310018000600e040010480060000f038100240a00180000c101a0010480060000f038070d41200180000c103dc01048006
  | 6, 2, 5 => 0x30400a06d0f00180003810150311340060002303c0e07c0a06d80003810158120005360000f0401640031001800168030400106c006000100281b1343200180003c0e12c0a04873600003040ff0041200180000c10004123f80060002d0c0100580a001800040161584704800600003040010c44d001800168030400a0a40060000f00c0702c310018000401615826048006
  | 6, 2, 6 => 0x100584704913001800038100580a0491260002303c0e040160d980000c100583504800600010058540c43b00180000d1105808048006000030d0100580a00180000c450580104800600003040160043d00180003c1015cb70c400600023038100585604980000ca901c010480060000e07c0a0483f00180003c0e059100c40060000f00c1610c3100180000c100cc12134006
  | 6, 2, 7 => 0xf0401615ccb001800040160cc120c80060000e040542dc121a980003c0e0b0120011660000f0140a04832001800000030140104800500003040160501a00180008c03040160281b600003040163c41b00180004016004310c8006000033a40a06c6400180000c10058aa048006001152a416028122a180008c5a00c1000412600003040160051400180000c10058012f0006
  | 6, 2, 8 => 0x11804016158121f180000c100041204c5360000304016004d1001800038100482e04c5360000e040010501314d803040161b831000137000c90400a06c4d00180000c4b0580a06c0060010c090160041200180000c16004121900060000305c070041200180003c0e058150500060000f00c100583800180000c0700408048006000030580a0506400180003d170580a048006
  | 6, 2, 9 => 0xf00c3c01c0a00180008c0f00c1f0281260002303c0e07c0104980004016150570c4006000030400706c1a001800040010484d0c800600003040160282900180016803040120b80060005a00c100041400180003c03028120dc0060000f038050281e0018000b4100289e13400600003040164641b00180000c10058560480060000301c0a02c1b00180000c10058ae048006
  | 6, 2, 10 => 0x3c0e01c2f00140000c100580a4840060000f058570c46400180000c100281400053600003040160052000180000c100580147c0060000301c0a06c6400180000c10058014780060000f474100580a04980000c100580106c006000030580a10c1b00180003c0e01c0a47000600046040680281204d80003c0e01d1b0480060000f038434683100180000c1016c0a06c006
  | 6, 2, 11 => 0x1c82300c100281b600003040164941200180000c10058013280060000f040160292400180008c030401600412600003040160052300180000c1005801280006000030140a0041200180000c100592206c006000033a4010486400180000c1001c010780060002300c100580a05180000c05028120fc006000100580141c1200180003c10360980487c6
  | 7, 0, 0 => 0x2d038100580a06c007000030580a004121900070000f038100580a2b00070000f0381619c121900070000f03810058471300070000f00c880580a0480070000f414100580a278007001270381001c0a06c0070000f3e8100580a0480070000e0401615012068007000d403c0e0400a048007001260381001c0a0481370000f038162883119000700126118100580a048137000030580a048640fc0070000e05801048640fc007
  | 7, 0, 1 => 0xe00c100281b1340070000f4b0100580a0480070000304016004970480070000f038100482e1340070000f038100586f0480070000f0392b01c0a0480070000f03816004150480070002303c0e0400a2dc1270000f03810028124a80070000012010058470480060000f03810004141340070000f03810188121340070000f03810059290480070000f03816029141900070000f0381005928048007000fc03c0e0400a048537
  | 7, 0, 2 => 0xe04016028c50fc0070002303c0e040f70281270000f038103dc0a48c0070000304132058010480070000f03810059310480070000e040160281b4c00070000f038100580a0492f70000f03810028120012e70000f038103fc0a06c0070002303c0e0400a048f570000e0580a150121900070000f0381037c1a0005370000f038100281b3f80070000f45410028121340070000f4b410058120680070000f00c1000412134007
  | 7, 0, 3 => 0xf4d8170580a0c40070000f00c10028120009170000f4b0100580a3b40070002303c0e040680281270000f0385e01c0a0009670000f03810058121d40070000f038101a00a2800070013500ca90580a04800700135038a9058010480070002d03810028120005370000f038160481a1900070013400c100580a06c0070000f0381701c1206800700133038100580a0480070000e04016028c60fc007000033341005801048007
  | 7, 0, 4 => 0xf03810058f30c40070000e04016028cb0fc0070001001c0a0483b0fc0070000f324100580a06c0070000f040160482e0ec0070000e040164e4310fc0070000e05922048640fc0070002303c0e0401637c1a70000f0381001c0a0500070000f460100580a2187c70004803810058120680070000f04016004140ec0070000f0393801c0a0480070000f04016188120ec0070000f038100580a4dc0070000f33416028120ec807
  | 7, 0, 5 => 0xf038100580a404007000de00c100580a0a40070000f11810058010480070002303c0e040160281e70000f040160293c0ec0070000f038a901c0a06c0070000e04016028290fc00700003040160281b0ec0070000f03810058f10780070000f040120684d0ec0070000f4601001c0a0487c70000e040160293b0fc0070000f038e90281e1900070000f00c100580a2180070000f03810058012180070000f03810058124e8007
  | 7, 0, 6 => 0xf038100587a0486a70000f039410580a04880700003040160281e0001370000e040160041e0001370000f038e40580b0c40070000f34816028120ec0070000f038100481a04c5370000f038450580a06c0070000e20810058010480070000f208100580a0c40070000e04016500120fc0070000f038100580a4fc0070000f04016028124f80070000f0381005847050007000230b40e040160281270000f038100593d048007
  | 7, 0, 7 => 0x2303c0e040ff0281270000e04016510120fc0070000f038100580a50c0070002303c0e0400a048fe70000f02812134640ec0070000003c0e07c0a0480060000f0b4100580a2780070012c040160281e0fc0070000f03807028125080070002303c0e0400a0c44d700003040160281b0fc0070000e040160041b0fc0070000f414100580a4100070000f0382b058010480070000f038100582f048007000480381602812190007
  | 7, 0, 8 => 0xc10058120b80060000304016004120007c70000f00c100580a048a870000f0381005801048a870000f0380a0486404c5370000f03810059461d40070000e00c10058010c40070000000c10058010500060000f038100587b0480070000f0400a0c43b0005370014500c100580104800700003040160280106c0070000f0380702c120c40070000f038100586706c007000030401600412000ba70000f3241002812000537
  | 7, 0, 9 => 0xe040160285406c0070000304016028125200070000f038100586225c0070000f038100580a1ac0070000f038cd01c0a0c40070000f04016004120c80070000f16803040120680070000f03810059490c40070000f04016028315200070000f04016028573740070000e040160281b0c80070000f0394701c0a0480070000f038100283d0005370000f038103a40a0c400700126038101a00a0481370000f03810028ed134007
  | 7, 0, 10 => 0xde168030400a0480070000f03810288310005370005a03810028120fc0070000304016028125300070000f038030140a048007000100580a150260480070005a00c100281206c0070002303cc904016028127000030400a0483f0005370000e040010483f0005370000f32410058f10480070014b03810058010c40070000f0384b0580a0780070014503810058540480070000f04016028120ec0070000f0381005812528007
  | 7, 0, 11 => 0x14e04016028120fc0070000f038450580a2800070000e00c1005833048007000030400a004120005370000f038100581b0680070000f03810058330c40070000f038100580128c0070000e1f4100580a2180070000f040d8028120ec0070000f0381019c120005370000f03810058df5340070000e04016028b30fc00700126038100580a0781370002303c0e2a4070281270000f0381001d220480070002303c100580a0c43b7
  | 7, 0, 12 => 0xf03810004b70480070002300c100580a0483f70002303810058010483f70000f04016028ed0ec0070000f038070280b0780070000f038100288f1340070000f038100281253c0070000e040164881b0fc0070000f040d9028120ec0070000f16803028121900070000f0381610c120c4007000fc00c100580a048007000fc03810058010480070000e1f41001c0a0480070002303c0e114160281270002303c0e040160283d7
  | 7, 0, 13 => 0xf038160281b1900070000f03810058a23746a70002303c0e07c160281270000f0381701c0a06c00700003040160286e06c0070002303c0e0401619c1270000f03810058672800070005a00c10058010480070000e0400a150120005370000f038100595304800700003040165480a0480070000e04016548010480070002303c0e040162883170000e0400a0784d0fc0070000f04016544125400070000f00c10028b7048007
  | 7, 0, 14 => 0xf0395601c0a04800700135038a90585004800700048038100580a06c0070000f00c103dc0a0480070000f038103dc010480070000f380100289e1340070000e074100580a0fc0070002303c0e040160291470007203c0e0400a0c40070000e040160c41a0fc0070000f00c10028123d40070000f36c100580a0487c70000f03810004123d40070002300c100580a0041270000f039550580a04800700154038100580a048007
  | 7, 0, 15 => 0xe0580a0c4640fc0070000f00c10058df0680070002303c0e0401602c3170000f038100a8010500070000f040160288f0ec0070000f0381001c1e0680070000f0600e0400a04800700023038100580a1501270000e041220483f0005370000f038100580a5600070000f0400a06c4d0ec0070000e04016028dd0fc00700003040a90580a06c0070000f00c101a00a0480070000f038101a0010480070000f038100580a049577
  | 7, 1, 0 => 0xf0381001c500480070000f03816028430780070002303c0e040160481a70000f03810059230680070000e04016028df0fc0070000f460100580a0787c70000f03810058a00680070000f038100281b04c5370000f03810058125680070000f564100580a048007000480401602847048007000fc4980e040160281270000f20810028121340070000f038e90481a19000700127324100580a06c007000100580a0783b0fc007
  | 7, 1, 1 => 0x15f038100580a0480070011800c100580a06c0070000f038070281e1900070002303810059220483f70000f04016028125780070000f574100580a04800700048038100281200053700003040160481a0001370002d00c100580a0480070002d038100580104800700126038450580a0481370000304016028120015c70000f038104380a06c0070000f00c100580a0780070000f03810058010780070015b03c0e04016028127
  | 7, 1, 2 => 0xf038100283158c0070000f00c10028123f80070000f03810004123f80070002303c0e0580a0486470000f03816029231900070012603810058670481370000f038163c4121900070002303c0e05c070281270000f03807028125880070000f03816028a01900070012c040160481a0fc0070000f5840e0400a0480070000e00c10004121340070000f00c10028311340070000f03810004311340070000f0396001c0a048007
  | 7, 1, 3 => 0x13400c10058010480070014b038100041213400700135038a90580a0c40070000f0390a04016028007000231200e04016028127000030580a048640001370000e05801048640001370000f3901602c120ec0070000f0381005850048a870000f0400a0484d5200070000f168030400a06c0070000f03810059510c40070000000c100281b1340060000e04016004124c00070000f00c103fc0a0480070000f038103fc01048007
  | 7, 1, 4 => 0xf038100582c0009670000e324100580a06c0070000f038100584c0680070000f038100cc121340070000f0384b058120680070012c0580a048640fc00700003041680580a06c0070000e59c07028120fc0070000e04016028125980070000f038100590b0c400700003041650580a0480070002303c10028121343b70000f03810058980480070000f038100281b43c0070000f038100583159000700048038100580a328007
  | 7, 1, 5 => 0xf04016028125a80070000e33416028120fc8070000f040e9028120ec0070007208c0f038100281e700127038100581b0680070000f038100580a5a40070000f00ca901c0a0480070000f038a901c010480070000304016004120ec0070000f118100580a0c40070012603810058120681370000f04016004310ec00700109038100580a06c0070000f03810059220780070000f03810360980480070000f3241005801048007
  | 7, 1, 6 => 0xf03810058470c40070000f03834040160280070000f33407028120ec0070000e040160482e0fc00700003040170580a06c0070000f00c450580a0480070000f03845058010480070000f51410058470480070000f00c100580a0f40070000f04016028570480070000f03810058010f40070000e1f4100580a0780070000e04016004140fc0070000e04016188120fc0070000f03810058505b0007000035ac100580a06c007
  | 7, 1, 7 => 0x2d038100580a2780070000f03810058350480070000f00c10058a20c40070000f0396e01c0a0480070000f03810058a20487f70000f03816288430c40070011504016028120fc0070000304016004120fc007000030401602801050007000002081005801048006000030416d0580a06c0070000e040120684d0fc0070000f03911058080480070000f0380702c120680070014b04016004120ec0070000f038160284c190007
  | 7, 1, 8 => 0xf03810028125c80070000f038100580a0c4a870017103c0e040160297070002303c5a00c100281270000f00c100580a4500070000f03810058014500070000f03810058012f00070000e34816028120fc00700127038160281b1900070000f038100596f0480070000f00c10058670480070000f040160cc120ec00700048038100580a1300070000f0381001c0a22c0070012603816028121901370000304016028120b8007
  | 7, 1, 9 => 0xe0580a150430480070000e04016004120c80070000f03810058f106c0070002303c0e34c070281270000f04016028310c80070000f038100582c0480070000f038e90281b1900070000000c10058010c40060000f039380580b0c40070000e02812134640fc0070000f03810058aa0480070000f03807028125d00070000f03973028121900070000f04016028f40ec0070000f0394101c0a0480070000f27c100580a078007
  | 7, 1, 10 => 0xf46010058120687c70000f0385e0585d0680070000f038101a40a048a870007203c10028120ec0070000f00c100580b0c400700000040160281b0c800600010058120683b0fc0070000f4b01001c0a0480070000f03810058140680070000f03810058315d80070000e0400a0c43f0005370000f038100580a5d40070000304016028540480070000e04016150010480070000f03810058a20486a70002303c0e040160281b7
  | 7, 1, 11 => 0xc10058330480060012c040160281b0fc007000035e8100580a048007000de00c100580a0480070000f03816028125e48070000e04016028120fc0070000f03810028122a17870000f038100580a0497770000f038073cc0a0480070000003810058540c40060000f00c10058120680070000f03810058500780070000003c030140a0480060000f0381610c1206800700003040160281b0001370000e040160041b000137
  | 7, 1, 12 => 0xf038100292300053700066038100580a0480070000f038103c41200053700016028121903b0fc0070000e040d8028120fc0070000f03810028a00005370000f038100597b0480070000f0381001c0a25c9670000f454100580a3140070000f03807004080480070000f03816028141900070000f0381001c121d40070000f03810028b70c400700023038100580a0c43f70000f038070481a1900070000304016488120fc007
  | 7, 1, 13 => 0xf038103dc0a0c40070000f040160289e5f80070000e040d9028120fc0070007208c0f0381f028127000030400a0480004c5370000e040010480004c5370002303c0e0417d0281270017c03810058010480070000f430240580a0480070000f00c16028121900070000f03816004121900070000f03810028313d40070000f00c1701c0a0480070000f0381701c0104800700003040160046e0480070000f46016028121907c7
  | 7, 1, 14 => 0x3040a9058010480070002303c0e040160292370002303c0e040163c41270002303c0e04016028a070000f038100580a6000070012c0400a0483f0005370000f038101a00a0c40070002303c0e3a40a0486470000f03810028861340070000f1680e0140a0480070004800c100580a0480070004803810058010480070000f0384b0580a06c0070000e04016028125fc0070002303c0e040070281e70000e04016028ed0fc007
  | 7, 1, 15 => 0xe040160287a0481370000f0381005856048007001352a416028120ec0070000f038070280b06c0070000f03810058ae0480070000f038100580a25d8270000f00c100281204c5370000f038100041204c5370002300c100580a0481370002303810058010481370000f03810058013440070000f6049f0400a0480070000e040161ec560480070000f11810028121340070000f040010484d0ec00700126038100580a06c137
  | 7, 2, 0 => 0x3040161dc010480070000f03810058650780070000f03810059840480070002303c0e07c0a0480070000f038100284c0005370000e040160288f0fc007000234b0100580a0483f70000e1f410058120680070000f0381001c7b0480070000f27c100580a4500070000e1f410058c40480070000f038100580a3180070007208c0f038100481a70002d038100580a0c40070000f03983028121900070000e0400a06c4d0fc007
  | 7, 2, 1 => 0xe0040160289e0fc0070000000c10004121340060007208c0f0380a0486470013605c16028120fc0070018703810058010480070000f038103fc0a0c40070000f038160281261800700127038100281b0005370000f038100580a6140070000f03810028fe0c40070000f038101a40a0780070000f03816488121900070000f0381002812134a870011800c100580104800700126038100281204c5370000f04016028860ec007
  | 7, 2, 2 => 0xf038100581262800700126038100580a280137000100580a06c3b0fc007000be00c100580a06c00700003040161e8010480070000f03810059400480070000f0381001c1b0680070002303c0e040160284c70000f27c10058120680070002303c0e12c160281270000f16803040010480070005a038030400a06c00700189038100580a0480070000f0400a0484d0c80070000e1f4160281219000700188038100580a048007
  | 7, 2, 3 => 0xf00c100580a4780070000e3901602c120fc0070000f4b0100580a0780070000f324100580a0c40070008204016028120fc0070000f03810058316340070000f00c100580a06c0070000f038100580106c0070000f630100580a0480070000e040160281262c0070002349c0e040160281b70000f038160284306c0070012703810058f106c0070000304168058010480070013600c100580a06c0070000f460100580a06c7c7
  | 7, 2, 4 => 0x19200c100580a0480070002303810028121343f70000f038100599106800700003041900580a0480070000304016004080480070008204016028010480070000f038100580147c0070000f038070281b1900070002303c0e01c0a02c12700000324100580a06c0060000f63c100580a0480070018e040160281b0ec0070000f27c16028121900070000f04016028120eca870000f038a901c0a0c4007001090381005801048007
  | 7, 2, 5 => 0x304016028310fc0070000e04016004310fc0070000f038100581e1d40070000f038100580a48400700003040162880a06c0070000f038160781a19000700010028120ec3f0005370000f03810028140005370000304017058010480070000f03810059940480070000f038100580a0787370000e00c100580a0f40070000f038450580a0c4007000035ac10058010480070000f0399301c0a0480070000f0381005801480007
  | 7, 2, 6 => 0x304016004121740070000e33407028120fc007000000b4100580a278006000100580a049480fc0070000f038100580a2cc0070000f04016029070480070000304016028010c40070000f03816140121900070000f03810058670c40070000e040e9028120fc0070000f1680e0400a0480070000e04016489960fc0070012c04016028124c00070000f46010028121f05370000304016004120009670000f0381005995048007
  | 7, 2, 7 => 0xf00ce9028121900070000f038e9004121900070002303c0e178160285d70000f038100580a0499970000f03810028973f89670000f660100580a0480070000f0400a2dc120ec0070002304016028120ec3f70000f65c100580a0480070000f0381037c1a1340070000f04016029080487c70000f00c1001c0a0780070000f0381001c010780070002303c0e040160281470002303c0e040070481a700003040160281b000807
  | 7, 2, 8 => 0xe04016004140001370002303c03040160281270002303c0e040160041270000f038100599b0480070000f03810058654500070000f00c100580a48c0070000f038100580148c007000de00c10058330480070000f00c10058f10480070000e04016028540c40070002303c0e0580a10c1270000f00c100580a2800070000f03810058012800070000e040160cc120fc0070000f038100592206c0070000f038100580a668967
  | 7, 2, 9 => 0xf040f7028120ec0070000304016004120001370000304016028120500070000e04016028f40fc0070000304016028330480070000e1f4100580a06c0070000004016004120c80060000f038070290b0480070002d03810028121340070007208c0f038100281b70000f03810059250480070000e040160482e0001370000f0400a048f50ec0070018e040160281252000700003040160280b06c0070000f038106700a048007
  | 7, 2, 10 => 0x12c04016004120fc0070000f0401611c126840070000f0385e01c0a0780070000f03810058656800070000f038100587b0780070000f04068028120ec0070019f08c03040160281270019f08c0e040160041270013500c100580a06c0070000344410058010480070000f039110580b0480070000f0419e0580a0480070000f03810674120680070000e3ac100580a0480070002303c0e01c0a0486470000f0381005831068007
  | 7, 2, 11 => 0xf03816028311900070000f038100588b0680070000f0381701c0a0c40070000f00c3c040160280070000f27c100580a06c0070000f038101a412068007000030401602812001a470000f0381001c980480070000e0401600412001a470000f03810488120005370000f68c100580a0480070000f0401637c1a0ec0070007203810028120fc0070000f688100586e0480070000f03810058982180070000e04016488310fc007
  | 7, 2, 12 => 0xe040160482e1d40070000f00c4b0580a0480070000f0384b058010480070000f0400a0483b00116700048038100580a0c4007001a603c0e040162881270000f03807028125e40070000f038102fc0a0480070000f038100580a4700070002d04016028120ec0070000f038100580a37c007001a503c0e040160281270000e1f410028120005370000f6040e0400a0487370000f038100591b0480070000f040160281e0ec007
  | 7, 2, 13 => 0x3040160281b1900070000f038100281230c007001a800c100580a0480070000f04016028124340070012600c100580a0481370012603810058010481370000f5141001c470480070000f0400a0c44d0ec0070000f04007028570480070002303c0e040164881270000f03816194121900070000f03810059a70480070000f32410028121340070000f038100580a4507370000f00c100580a1300070000f0381005801130007
  | 7, 2, 14 => 0x3040160281b0006a70000e04016028126a80070000e00c100281204c5370002303c55040160281270000f03816028126a40070000f038100283104c5370000f038100283d134007000230387d040160281270000f4b010058120680070012700c100580a06c0070000f040ff028120ec00700127038100580106c0070000f038160288b1900070000f038100585006c0070000f0381001c470c40070000f0400a048fe0ec007
  | 7, 2, 15 => 0x30400a004121340070000f038100580a6b40070000f6b0100580a0480070000f0381019c121340070000f038100781a0005370000f03810058120687370000f03810058330a40070000f03810288311340070000f00c10059190480070000003c0e040160bc0060012c04016488120fc007000030400a0484d0fc0070000e040010484d0fc0070000f00c070280b0480070000f038070040b0480070000f040166ac120ec007
  | 7, 3, 0 => 0xf0380a048640012e700003390100580a06c007000db00c100580a06c0070000f0381001ca20486a70000f2a407028120ec0070002303c0e040070281b70000f03810140120005370002303c9f040160281270000f0381001c2c0480070000f03810058011600070000f4b016028121900070000f03810058970689670000003c0e01c0b0c40060000f038c801c0a0480070000f0396701c0a0480070000f038870580a218007
  | 7, 3, 1 => 0xf03810058010500070000f039ae058125900070000f00c1016c0a0480070000f03810058620480070000f00c1001c120680070000e04016028860fc0070002303c0e040160781a70000f0380a078640005370000e0400a150121340070005a03803040010480070000f03816028121907370000f11416028120ec0070000f168030400a0c40070000f040160283d0ec0070000f04016029000480070002d038100580a25c007
  | 7, 3, 2 => 0xf038490400a0480070000f46010058010487c70000f00c5e0580a1740070000f0385e05801174007000de00c1001c0a0480070000f04016288310ec0070000f03816028971909670000f038100585c0680070000f03810058120b800700003040070281206c00700000168030400a06c0060004604016028120fc00700010058010483b0fc007000be00c10058010480070000f03816048751900070000f00c100580a050007
  | 7, 3, 3 => 0xf0400a15cb70480070000f038100581218c0070000f04016029140ec0070000f039ae01c0a0480070000f0401615c120c40070000f0401619c120ec0070000f454100580a0480070000f00c10058010480070000e00c100580a06c0070000f00c16028430480070000f03816004430480070002303c0e040161401270000f038102480a0780070000f00c5f0580a0480070013600c10058010480070000f03810058126bc6a7
  | 7, 3, 4 => 0x30401628801048007000100580a150120ec0070000e0401600412000da70000f038101a40a06c0070000e04007028ed0fc0070000f0385e01c120680070000f6c00e0400a0485370000f038100581c0480070000f038100586506c0070000f00c07028121900070000f03807004121900070000003c0e058430c40060018e04016004120ec0070000f038100281e0009470002303c0e0580a0786470000e041220484d0fc007
  | 7, 3, 5 => 0x18100c100580a06c0070000f038990580a07800700003040240580a06c007000100580a048320fc0070002303c0e6c8160281270000f038100046c0480070000f040160481a0ec0070004803810028121340070000f038100586b0680070000f038100589807800700135038a90580a3140070000f0401602c310ec0070000e04016028120fca87001b1038100580a06c0070000000c100580a0f4006001a200c100580a048007
  | 7, 3, 6 => 0xf04016028570780070000f03810058f10c40070000f038e9028311900070000f0381001c0a3180070000f4b0100580a06c0070000f0381001c0a314007000100580a004120c80070000f03810288b70486a70000f6dc10058126d80070000e6d4100580a04800700010059220483b0fc0070000e041b4028120fc0070000f038100586e0500070000304016004120008070000f03810059b30480070000f038161ec12190007
  | 7, 3, 7 => 0x304016028310001370000e04016004310001370007d00c100580a0480070000e1f410058010480070000f038100580a06c7370007208c0f00c100281270007208c0f038100041270000f038100580a6e0007001181f4100580a0487c70000f0580a048640ec00700003040160040b0480070000f05c07028120ec0070002303c0e040160283170000f51410058470780070000f038100288b0005370000f00c1005922048007
  | 7, 3, 8 => 0xf6f0100580a0480070013500c10058010480070000f0381001c0a0a4007000236ec0f038100281270000f038100581b1d40070000f04016029ba0ec0070000f00c101d00a0480070000f0381606c1a1900070002303c0e040161941270000f03810059b90480070000e04016028b10fc0070000f38010058622780070004804016028120ec0070000f0381001c0a32c0070000e0400a2dc120fc0070000f0381001d390c4007
  | 7, 3, 9 => 0xf0400a0483b04c5370000f58016028126fc007000d408c0f038100281270000f038100582c0780070000e040f7028120fc0070000f038100580a314a870002303c0e6f8100281270000f038100584732c0070000f4b010028120005370000f038100587b3080070002303c0e040160288b70000e0400a048f50fc0070000f03810028126f40070002303c0e040690281270012c04016028310fc0070000f038100580a3b4007
  | 7, 3, 10 => 0xf03810048750005370000f03812068640005370000f0384b0580a0c40070000e0401637c1a0fc0070000f038100580a5180070000f700100580a0480070000f03810058770500070000e04068028120fc0070000e04016028543ec0070000f00c1001c0a06c0070000f0381001c0106c0070000f03810058a20786a70004803810058a20480070000f27c10058010480070000f038870580a0780070000f0381005958068007
  | 7, 3, 11 => 0xf03810248120680070000f00c4e0580a0480070000f00c2401c0a048007000de00c100580a0780070000f0381070c160b000700126038100580a0c41370000e040160281e0fc0070000f038103840a0480070002303d2c0401602812700c100580a1b81200013803810058011b8120001380000f038100289714c9670000f03810058790480070000f00c100581e0680070000e04016029c20fc0070000e0401602812704137
  | 7, 3, 12 => 0x304016004120006a70000f03810028127180070000f03810028127140070002303c0e0400a0785370000f0385e01c0a06c0070000f038100587b06c0070000f6040e2640a0480070012700c10058010480070000f038100580a0bc0070000f03810058316d80070000e36c100580a0481370000f00c10058500480070000f038100587a0500070000f038100580a7100070000f00c100584f048007000030401600412190007
  | 7, 3, 13 => 0xf03810059080486a70000e0400a048fe0fc0070000000c100281204c53600000038100041204c5360000f0381001c0a2cc0070000f04016028121f80070000f04016288570c40070000f038990580a4500070000e0400a0c44d0fc0070000f00c160281e1900070000f038160041e1900070002303c0e040160487570000f038070280b0c40070000f038100481a0009470002303c0e058120686470000e0400a049c70fc537
  | 7, 3, 14 => 0xf0380a04864000947000db00c10058010480070002303c03040070281270002303c0e040070041270000f208100580a0480070000f2f810058470480070000f0400a048321640070000e04016150120006a70000f03810059c80480070000f040161ec470480070000f040160281b0ec0070000f03810058080500070000003810058560480060010500c100580a06c0070000e040ff028120fc00700003041c30580a06c007
  | 7, 3, 15 => 0x100580a0c43b0fc0070000e00c100580a0500070002303c0e04016029cb7000c904016028120fc0070000f0381001c31068007001ca038100580a0480070000f03810029231340070000f038103c4121340070000f03899058120680070000f03810028a0134007000100580a150570480070000f038160b0120008070000f038100580a7240070000f038101ec120005370000f0388405801048007000033901005801048007
  | 7, 4, 0 => 0xf038d20580a3d00070000f03810058010c40070000f038070281e7380070000f03816028430c40070000f038100580a049cd70000f16810028120c80070000008c0f0381f0281260000f0381626012190007000030400a0484d0001370000e040010484d0001370000f0401615c120680070000f460100580a0c47c70000016803040010480060000f038100580a2140070000f03810058127300070000e2a407028120fc007
  | 7, 4, 1 => 0xf03807028311900070000f038107440a0480070000f0381006c1a0005370000f03810058127400070000000c100580a06c0060012c0400a0484d0fc0070000f040160281273c0070000f03810058760c40070002303c0e178070281270002303c0e040161ec1270000f03810059226580070000f0381001c0a3740070000e11416028120fc0070000e040160283d0fc0070000e00c10058010480070000f00c100580a0c4007
  | 7, 4, 2 => 0xf00c101a40a0480070000f038101a4010480070000f04016029230ec0070000f5141611c121900070000f040163c4120ec0070000f0580a15c121900070000f04016028a00ec0070000e0401619c120fc0070000f3a40a048640ec0070000f0381001c0a37c0070014b03810058010480070000f00c10058650480070000e04016288310fc0070000f0401602812520007001a803810058121d40070000f040070281e0ec007
  | 7, 4, 3 => 0x2303c0e0401606c1a70000f03887058120680070000f0380a06c6400053700046040160281200013700010058010483b0001370014512010058470480070000f74c100580a048007001b103810058010480070000f03810058330480070000f03810058127480070000e04016029140fc0070000f0381611c311900070000f00c100580a22c0070000f038100580122c0070000e04016288540486a70002303c100580a0483b7
  | 7, 4, 4 => 0xf514100586e04800700127038100281b1340070000e0401602c310fc0070000f03810058930480070000f038102480a06c0070000f03810059d70480070000f038107580a0480070018100c10058010480070012603810028121341370000304024058010480070000f03810240010480070002d00c100580a06c0070000f039d50580a0480070000f038107500a0480070000f208100580a23c0070000f038100284c134007
  | 7, 4, 5 => 0xf04016028127640070007208c0f038100283170000f03816288121906a70000f038100281b0009470002303c0e0580a06c647000de00c10058120680070000f038160b0121900070007203c0e0400a0480070000f038100586e0c40070000e040160481a0fc00700003040160481b0680070000f03810059220c40070000f4b0100580104800700003178100580a06c0070000f039d801c0a0480070000f00c100586f048007
  | 7, 4, 6 => 0xf00c10058121d400700135454a90580a0480070000f00c160481a1900070000f040160284c0ec0070000f03810059dc0c40070000f12c16028120ec0070000f1680e0400a0780070000f380100580a1840070000f00c100281e0005370000f038100041e0005370000f00c100580a0487370002303c0e040120685370000f03810058010487370007d04016028120007c7001db03dda040160281270000e1f4100580a0c4007
  | 7, 4, 7 => 0xf0401611c120007f70000f0381005812780007000de00c16028121900070012604016028120ec137000100580a048320001370000e0580a048640fc007000030580a0481b1900070000f038100589806c0070014b038100580123c0070000e05c07028120fc0070000f0381077c0a0480070000f03810028b73740070000f038100580a049de70000f00c100580a25c9670000f038100580125c9670000f03810059dd048007
  | 7, 4, 8 => 0x2303c03040160281e70002303c0e040160041e70000f03810058a21300070000f03810028122685370000f27c100580a0c40070002303c0e02812190537001e200c100580a0480070000f038990580a06c0070000f0381001c120b80070000f03810058df0c40070000f038100481a7840070000f03810058331e00070000f0381001c0105000700127040160281b0ec0070000f0381001c620480070000e040163b41a0fc007
  | 7, 4, 9 => 0x2303c0e040920281270000f51410058570480070000f514100584706c0070000f038107900a0480070000f038100589d0c40070000f040160285706c0070000f46010028121347c70000f0382b058010500070000f00c100580a2700070000f0381078c0a04800700010028121343b0fc0070000f01c0a02c120ec0070000f4541001c0a0480070000f03810028141340070000f00c1001c010480070000e00c1001c0a06c007
  | 7, 4, 10 => 0xf03810058500c40070002303c0e0400a0489470002303d61038100281270000304016004120780070000f03810058c60680070000f03810058c50680070000f03810059e70480070000f038107980a0480070000f03810260120005370000e0400a0483f04c5370000f27c10058650480070000f03810058570c40070000f794100580a0480070000f4b010059220480070000e0580a3b4640fc0070000f03810058770c4007
  | 7, 4, 11 => 0x1e904016028120fc0070000f04016028140ec0070000f03810058cb0680070000f51410058123040070000f040070481a0ec0070000f454100580a048a870000f03810028120009170000f038100587a0c40070000e04016028560480070000f00c5e01c0a0480070000f0385e01c010480070000f00c100587b0480070000f038107a00a0c40070000f460100587b0487c70000e0400a0041204c5370014b2081005801048007
  | 7, 4, 12 => 0x3040160281b0c80070000f0381011c310005370000f7b010058470c40070000f178160285d0ec00700003041c3058010480070000f03810059eb0c40070000f038100582c06c0070000f03816028c61900070000f03816028c51900070000f238100580a0480070002303c0e040162601270000f03810058290680070000f5141011c120005370000f03810028127a80070000f0400a15c120005370000f0381005831304007
  | 7, 4, 13 => 0xf00c1020c0a0480070002303c0e040070283170000f038103600a2180070002303c0e264160281270000f03810058a30b80070005a00c10028120fc0070000f038cd028120011670000f118100580a0480070000f04016004120ec0070000f038810580a0488070000f03810058a206c6a70000f0580a10c120ec0070000f038107b40a0480070000f038870580a06c0070000f038101a4500480070010500c1005801048007
  | 7, 4, 14 => 0x2303d450401611c1270000f03816028291900070000f03810488121340070002303c100580a15c1270000f7c0100580a0480070000f27c100580a0487370005a00c10028010480070000f7bc10058470480070000f298100580a0c40070000f03816028cb1900070000f01c0a048640ec0070000f00c100581b068007001ee00c100580a048007001ee03810058010480070000f03810058a20500070000f038164e431190007
  | 7, 4, 15 => 0xf04016028127d00070000f038102881214c6a70000f040161800a0480070000304016028127cc0070000e04016004127cc0070002303c0e0400a06c5370000e1f410028121340070000f0381001c0a3b40070000f038100b012000537000030401602812000ba70000f7c8100580a0480070002303c0e0401611c317000de00c100580a06c0070000f038101a00a0481370000f7c4100580a0480070000e040160281b0fc007
  | 7, 5, 0 => 0xf03810058650c40070000e040160281244c0070000f038100281204d1670000f04016028120c80070000f1680e040120680070000f038100580b0500070000f00c100481a0005370000000c10058010480060000f039380580b0480070000f038107d80a0480070018e038100580a06c0070000f00c160281b1900070000f038160041b1900070000f038100580a049f570000f038100580a048a870000000c100580a050006
  | 7, 5, 1 => 0x7208c0f0400a0483b70000f03810058620780070000f038100580a28c0070000f038cd0580a0788070000f060030400a0480070000f03810058ad0480070002303c0e21c160281270000f038101a40a0c40070000f04016488120ec0070000f039f702812000947000de00c10028120005370000f03810058b30680070002303c0e040160b01270000f038ab01c0a048007000030400a0481b0005370002303c0e040162a8127
  | 7, 5, 2 => 0xf00c10058010780070000e3a40a048640fc0070000f1680e028121900070000f038100781a1340070002303c03040160481a70000f00c0a048640005370000f03801048640005370000e04016004120009a70000f51410058471300070000f03810058127e40070007d04016028120ec0070002d03810058620480070000e040070281e0fc0070000f038100581e0b80070000f03810059f80480070000f0381001c0a23c007
  | 7, 5, 3 => 0xe04016028ed5300070000f03810058127f00070000f038100580a2c40070000e0400a3b43f0005370002337803040160281270000f03816028b319000700023038100580a0483f70000f03810058012bc0070002300c100580a0481b70000e04016029230fc0070000e040163c4120fc0070000e04016028a00fc0070000f038100580a049fb7001fa038100580a0481370000f03810058ae06c0070000f454100580a078007
  | 7, 5, 4 => 0x2303c030580a0486470002303c0e058010486470000f040070281b0ec0070000f03810028127fc0070000317810058010480070012c00c100580a0480070000f7f8100580a0480070000f4b0100580a0c40070000e04016028543740070000f0381d0401606800700003041fd0580a06c0070000f3801001c0a2780070000f03810140121340070000f038d20580a0780070000f00c102480a0480070000f0381024801048007
  | 7, 5, 5 => 0xf040160781a0ec0070000f038160c41a1900070000f0381005a030c40070000f038100580a2c80070000f038450580a0481370000f2081001c0a04800700023038100580a3b43f70000e0401602a020fc0070000f0381602c128040070000f038100580a0c47370000f03810058dd06800700200038100580a0480070000f0380a0784d1900070000e0401619c120001370000f00c10028120009470000f0381000412000947
  | 7, 5, 6 => 0xf03816028dd1900070000f038100a8010480070000f0381005a050480070000f04016140120ec0070000f03816028128100070000f03810058650487370000f0393801c0a0c40070000f038100580a7080070000f00c10058980480070000f03810058df0680070000f03810058122900070000f46010058980487c70000f03807028760480070000f03810028c60005370000f03810058311d40070000f03810028c5000537
  | 7, 5, 7 => 0xf038103600a0780070000e00c1001c010480070000f00c1001c0a0c40070000f0381001c010c40070000f0381005812820007001a800c10058120680070000e040810580a06c0070000f03810028cb0005370000f00c990580a0480070000f03899058010480070002d038100580a0480070000e040160284c0fc0070000f038100281281c0070000f038104e4310005370000e12c16028120fc00700206038100580a048007
  | 7, 5, 8 => 0xf03810028128245370014b0381001c010480070000f038103640a0780070000f2d4100580a0480070000f00c10058470c40070000f04007028125200070000000c1001c0a06c0060000f04016004570480070000f0580a15c430480070000f038100281271c5370000f03816028df1900070002303c0e04016028c670002303c0e04016028c570000f03810028290005370019200c100580a06c0070000f0580a078640ec007
  | 7, 5, 9 => 0xf038100587b0c40070000f03810059ab0480070002303c0e040160282970000f0381001c33048007000032ac100580a0480070000f1680e0400a06c0070002303c0e04016028cb70000304016004120b80070002303c1001c0a0483b70000f0381005a0a0480070000f00c100281b0005370000003c10058570c40060000f038100041b0005370000e01c0a02c120fc0070002303c0e040164e43170002300c100580a06c007
  | 7, 5, 10 => 0x2303c0e040160041b70000f00c870580a0480070000f03887058010480070000f04016028310ec0070000f03816288430486a70000304016004120c80070000f03810058b90480070000f00c100582c0480070000f460870580a0487c70000f324100580a0480070000f0385e0582c1740070000f0381005a0c0c40070000f0381005a0b0480070000f038100288b1340070000f0381d01c0a0480070000f0385e01c0a0c4007
  | 7, 5, 11 => 0xe178160285d0fc0070000f04016194120ec0070000f03810028b30005370000f45410058120680070000f0381005a0d0480070000e00c100581b0680070000e04016028140fc0070002d03810058790480070000e040070481a0fc0070000f038100587a048ba70000e1f410058980480070000f038cd058120688070000f00c10058a20486a70000f0385e040161880070000304016028120a40070002303c03040160281b7
  | 7, 5, 12 => 0xf4d8170580a0780070000f03810058bb0480070000f040160288b0ec0070000f038d2058120680070000f04069028120ec0070000f03810058a20c4007000de00c10058010480070000f039ae01c120680070000304016028120fc0070000e04016004120fc00700003040160041206c0070000e0580a10c120fc0070000f05c16028128380070000e040160281271da470000f4b010028121340070011804016028120fc7c7
  | 7, 5, 13 => 0xe00c160281b1900070000f038120684d1900070000f0381005a100480070000f038a90580a048a870002303c5a038100281270002303c030400a0485370002303c0e040010485370000e01c0a048640fc0070000f038160482e190007000e00b4100580a2780070000304016028010480070000f03810058670480070000f03816004141900070000f03816188121900070000f038070281283c0070000f0388101c0a048007
  | 7, 5, 14 => 0x304016028ed0fc0070000e04016004ed0fc0070000f208100580a0780070005a00c10028120001370000f038100c41a0005370000f27c990580a0480070000e850100580a0480070000f038100289713496700213038100580a0480070002303c0e04016028b370018e03810058010480070000f45416028121900070000f0381005a120c40070000f00c16004121900070000f03810048751340070000f038100580a844007
  | 7, 5, 15 => 0xf0380a0c4640005370000f04016028120ec7370000e1f4870580a0480070000f03810058120680070000003c0e0140a0480060000f03810028dd0005370000f03810058c4048007001344240e0400a0480070002303c0e0400a0784d70000e040160281b8580070000e040162300a0480070000f168030140a0480070021500c100580a0480070004800c10058010480070000e04016028540480070000f038e40580b078007
  | 7, 6, 0 => 0xf03810058013140070000f0381005a180c40070000f0381005a170480070000e040161e8010481370000f04016048750ec0070000f00c100140a0480070000e04016488120fc0070000f03810028df0005370000f05812068640ec0070000f03810360120680070002303c0e2d8100580a70000e00c10058010780070002303c0e074100580a70000f4b4100580a0480070000f0400a0783b0005370002303c0e040160c41a7
  | 7, 6, 1 => 0x14b03810058010780070000f038c801c0a06c0070000f03810364120680070000f038cd01c0a0780070002303c0e04016028dd700003041fd058010480070000f040160281e5200070000e04016488010480070007208c0e0400a0483f70000f038102480a0c40070000f0401602a1a8640070000f038103a40a0780070000f00c100580a3180070000f03810058013180070000f04016028970ec9670000f00c100580a314007
  | 7, 6, 2 => 0xf03810058330780070002303c0e04016028df70000f03a1b0580a04800700048038100580a0480070000f00c100580a32c0070000f038100580132c0070000f1181001c0a0480070000f04007004120ec0070000e04016028ed06c0070002303c100580a0783b70000f00c10059390c40070000f03810028310009470002303c0e0580a0c46470000f0381001c0a2180070000f038101ec121340070000f03810058ed068007
  | 7, 6, 3 => 0xf03816028ed1900070000e040070281b0fc0070000f038100581b0b80070000f03810058980c40070009f04016028120fc0070021f04016028120fc007000030401602a1e06c00700135038a90580a048a870000f038100586206c0070021d03c0e34c160281270000f038cd0580a06c8070000e04016870120fc0070000f03810028123305370000f00c100580a0a40070000f03810058010a40070000e04016488ed0fc007
  | 7, 6, 4 => 0xf038d20580a06c00700003040810580a0480070000e04081058010480070007203c0e0400a0780070000e040160781a0fc0070000304016028128840070000f17807028120ec0070000f040161ec120ec0070000f038990580a0c40070000f038100588f0680070000f454100580a06c0070000f00c100580106c0070000f0381006c1a1340070000f03810059460680070000f04016260120007c700220038100580a048007
  | 7, 6, 5 => 0x3040160281b000da70000f03810188120005370000f3800e178070280070012600c100580a06c0070000000c1001c010480060022304016028120fc0070000e2f4100580a04800700003040160284706c0070000e04016140120fc0070000f51410058470c40070000f04016028570c40070000f038100581c06c00700003040162740a0480070000f0381001c0a048a870000f00c10028121640070000e0400a0483f888007
  | 7, 6, 6 => 0xe00c100281b0005370002300c10058010480070000e0580a078640fc0070000f038160288f1900070000f0381005a260480070000f03a250580a0480070000f038100482e0005370000f0381005a240c40070000e04016029960fc0070000f380100589e0680070000f0401611c310007c70000f4d817058120680070000f0380a06c4d1900070000f03810004140005370000f04007028120c80070000f0389905865048007
  | 7, 6, 7 => 0x2303c0e040160041470002303c0e040161881270000f20810058120680070000f038100580a8a40070000e04016028122840070000f00c100580a2cc0070000f03810058012cc00700228038100580a0480070013403c0e12c0a0480070000f460100580a2cc7c70000f0401606c1a0ec0070000f038100581289c0070000f168030400a0480070000f1680e040010480070000f45410028120005370000f00c1000412000537
  | 7, 6, 8 => 0xf038100041e1340070002303c03040160041270002303803040160281b70000f03810058a20c46a70002303c0e040120684d70000f038870580a0c40070000f038100580a8b40070000e0422c0580a0480070000f038100580a4780070000f04016028260480070000f038100582c0c4007000230381001c0a0483f70002303c0e040160482e70000f380160289e19000700003040168ac0a06c0070000e0401602a2a0fc007
  | 7, 6, 9 => 0xf00c1d040160280070000f0381d040160040070000f00c10058310680070000f2081602812190007000100580a048325200070000f040120683b0005370002303c0e348160281270000304016004120500070000f03810058850680070000f03810059e70780070000f038100580a4800070000e04016488128840070000f0580a06c640ec0070000f038103600a06c0070000f00c100281e1340070002303d1504016028127
  | 7, 6, 10 => 0xf03810058013740070000f03816028433740070000f038cd01c120680070000f040160481a5200070002303c0e028121346470000000c100581b0680060000f118101a00a0480070000f038103a412068007000de00c100580a0c40070010c00c100580a06c0070000e04016028310fc0070000f038100585031400700135038a90580a0780070000f038990580a0487370000f038103640a06c00700003320100580a06c007
  | 7, 6, 11 => 0x17c03810058010c40070000e00c16004121900070000f118100580a0780070000f040160041e0ec0070000f00c16028311900070000f03816004311900070002303c10058120683b70000f028121903b0005370000f03810058ce0480070007203c0e07c0a0480070000e04016194120fc0070002303c0e0400a0c45370000f120100584704800700066038100580a0c40070000f0381001cdf0680070000f00c100580a374007
  | 7, 6, 12 => 0xf03810028ed0005370000f038108bc0a0480070000f03810058f10480070000f04092028120ec0070000000c160281b190006000030401602812000cc70000f038100580a8b80070000f00c102fc0a0480070002d0381001c0a0480070000f038102fc010480070000e040160288b0fc0070000f03810260121340070000f00c100580a37c0070000f038100580137c0070000e04069028120fc0070000f2f8100586e048007
  | 7, 6, 13 => 0xf0400a15c121340070000f00c050580a0480070000f038160cc121900070000f0400a0483b0009470002303c16028121903b70002303c0e040d80281270000304016028120001370000e04016004120001370000f00c100281230c0070000f8c8100580a0480070000f58007028120ec0070014b03816004121900070000f03810058128c40070000f03810058f40680070000f0580a048645200070000f038100580a04a307
  | 7, 6, 14 => 0x3c0e01c2c0480060000f03816028f41900070002303c0e04016028ed70000f039d4028121900070000f038100580a8080070000f038100580a04a3470002303c0e040d90281270000f4d8170580a06c0070000f038100580a078a870000f0381011c311340070012c04016028120fc0070000f1689f0400a0480070000f038100580a8cc0070007203c0e040120680070000f04016544310ec0070000f5141011c12134007
  | 7, 6, 15 => 0xf26416028120ec0070000f3241001c0a0480070023a03d18040160281270000f0381005a3904800700003040164e40a06c0070000e0400a0783f0005370000f040161ec570480070000e04016028120fc7370000f038100288f0005370000f038100580a8e00070000f040160281e0c80070000f03816028128dc0070000000c10058010780060000f0381005a360480070000f04016260120ec0070000f8d4100580a048007
  | 7, 7, 0 => 0xe0401680c010480070000f038100b0121340070000e00c100580a0a40070000f038101a40a3140070012c04016028ed0fc0070000f0423d028120ec0070000f038e40580b06c0070000e04016028970fc9670000f0381005a3c0480070000304016004122780070000e04016048750fc0070000f04007028310ec0070000f208100580a06c0070000f038100580a04a3b70007203c0e028121900070000e05812068640fc007
  | 7, 7, 1 => 0xf00c10058620480070000f0383001c0a0480070000f00ccd0580a0488070000f038cd058010488070000f0401611c310ec0070000f038220401602800700126038100580a0481370000f380100289e0005370000f03810288121346a70023e00c100580a0480070002303c0e0400a06c4d70000f118450580a0480070000e04016004121d40070000f0381001c0a0f40070000f03810058140b80070000f0401600500048007
  | 7, 7, 2 => 0xe040160293f0fc0070000f00c100481a1340070000f124030400a0480070000f0400a06c3b0005370000f0381001ca20c40070000f039df028121900070000304007028120fc0070000e04007004120fc0070000f00c10058120b80070000f03810028b707800700023038100580a0783f70000f03810058679040070000f03816028129000070002303c0e040160288f70000f03810058128fc0070000f00c1005801050007
  | 7, 7, 3 => 0x2303d3605c1602812700003040160281204c8070000e040160041204c8070000f0381005919048007000de00c10028121340070000f038103a40a06c0070000f2081002812000537000030400702801048007000030400a0481b1340070000f038100281e3d40070000f0381001c670480070000f038105cc0a0480070000f11810058670480070000f45410058010480070000f0385e01c2c0480070000e00c100580106c007
  | 7, 7, 4 => 0x2303c100580a06c3b70000f21c16028120ec0070000f038101a00a0780070000304016004470480070000e04016028129080070000f03810058316bc0070000f040160b0120ec00700135038a9058120680070014b00c100580a06c0070014b038100580106c0070000f038cd01c0a06c0070000f040160281b5200070000f038103dc0a0780070002303ce0040160289e70000f00cd20580a0480070000f038d205801048007
  | 7, 7, 5 => 0xf038100580a04a467001a200c10058010480070000f038100583306c0070380304007028120001380000e17807028120fc0070000e040161ec120fc0070000f038100580a9140070002303c0e040167201270000f0381005a440480070000e04007028540480070000f00c0a0484d1900070000f038010484d1900070000f038100581290c0070000f04016288120ec6a7000030401600412000da70012600c1005801048007
  | 7, 7, 6 => 0xbe03810058010480070000000c100281b0005360000f038100580a9200070000f11810058120680070002303c0e3901602c1270000f038e40580b48c0070000f3800e040160b00070000f1680e0400a0c40070000e00c10004120005370000e0400a3b44d0fc0070002303c82040160281270000f00c10028310005370000f0381091c0a0480070000f03810004310005370000f03810028121fc5370000f0381005886068007
  | 7, 7, 7 => 0x7203c0e0400a06c0070002303c10028120ec5370000e0401606c1a0fc0070000e040160041292c0070024a03c0e040167ac1270000f00c100580a0480070000f03810058010480070000304016004124100070000e04007488120fc0070014b03810004120005370000f03810058e20c40070000f460100580a0487c70000f0400a049480005370024900c100580a0480070002d038100580a078007000100580a0483b0fc007
  | 7, 7, 8 => 0xf03810028c51340070000f03810028fe0780070000f11816028121900070000f05801048640ec0070000f00c103600a0480070000f03810360010480070000f038100cc120005370000f039ed028121900070024d038100580a0480070000f930100580a0480070002303803040160041270000f460103600a0487c70002303c0304016028317000e000c100580a06c0070002303c0e040160043170000f0381602886190007
  | 7, 7, 9 => 0xf00c103640a0480070000f0381036401048007000480381001c0a0480070000f03810288b70c40070002303c0e334070281270000f0381005812068a870002303c100580a049487000100580a3b43b0fc0070019f00c100580a0480070019f03810058010480070000008c03040160281b600003040160281b0680070002303c0e040e90281270000f03810058622780070000f038103fc0a0780070000f03810028c6134007
  | 7, 7, 10 => 0x2303c0e040160cc1270000f040160481a0c80070000f03810028cb1340070000f038104e4311340070000f00c100580a3b80070000e0580a06c640fc0070000e2a4160281293c0070010c00c10058010480070000f00c100580a3b40070000f03810058013b40070000304016004120c40070000f038100580a9380070000e040160281238c0070000f03810058430c40070000f36c100580a048da70002352c0e04016004127
  | 7, 7, 11 => 0xe0400a150b70480070000f0381602812190a870002303c0e04016028f470000f038a901c0a0780070000e04016150120c40070000f0381002812608537000de04016028120c80070000f324100580a0780070000f03a5301c0a048007000100580a0481b0c80070000f03810058989480070025103810058010480070004803810058470480070000f03810028291340070000e040120683f0005370000f04016028129407c7
  | 7, 7, 12 => 0xe028121903f0005370000f038100580123c0070000f0401615c120006a70000f0580a048640c80070000f0400a0483b9500070000f00c100281b1340070000f038100041b1340070000000c16004121900060000f038450580a0780070000f038101a0670480070000f03810059220480070002303c0e041d602812700003040160289706c0070000f04016028c60ec0070000f038102482c0480070000f04016028c50ec007
  | 7, 7, 13 => 0xdb00c100580a0481370000f04016028cb0ec0070000f154100580a0480070000f038160281295c0070000f0381005a5604800700003334100580a06c0070000f040164e4310ec0070000e1f4100580a0480070000f040160281295400700003040160281e0fc0070000e040160041e0fc0070000f00c103840a0480070007208c0f038100281270000f038102dc120680070002303810058120683f70000f00c100580a23c007
  | 7, 7, 14 => 0xf38010058012780070000f038103dc120680070000f03810059223b40070000f4d817058010480070000e1f4100580a1c40070000e1f4103600a0480070000304016028010780070000f04016028290ec0070000e04092028120fc0070000f038100481a3d400700135038a90580a06c0070000f03810058670780070025903c0e040160281270000f04016028129600070000f038070282c0480070000f4541005850048007
  | 7, 7, 15 => 0xf208100580104800700003040164e4010480070000f03810028b31340070000e04016028540780070000f118100580a06c0070000f040160041b0ec0070000f87c100580a0480070000f03810058a232c0070000f038101a0120680070000f0381005a1c0480070000e0400a0483f0009470000f040160281296c0070002303816028121903f70000f03887058980480070025a038100580a0480070000e04016158120007c7
  | 7, 8, 0 => 0xf0384e0580a0480070000f038100587b2cc0070000f038cd0580a0c48070002303c030400a0484d70002303c0e040010484d70002d03810058120680070000f04016288570486a70000f974100580a0480070002d0385e040160280070000f03810059080c40070025c03c0e040160281270000f038100581e0680070000e04016260120fc0070000f038160285d5880070000f00ce40580b0480070000003c0e07407028006
  | 7, 8, 1 => 0xf0381637c1a1900070014500c100580a06c0070000e00c10058120b80070000e04007028310fc0070000f03810058310b80070000f03810028860005370000f038100580a6440070000f88c100580a0480070000e040164881e0fc0070000f03810058500480070000e00c10058010500070000e26416028120fc0070000000c100580a0a40060000f04016028123980070000f038100584f0480070000f03810058620c4007
  | 7, 8, 2 => 0x234d40e2a416028127000100580a15c120fc0070000f0381701c0a0780070000f03810048fe0680070000f038ec0401602800700003040160281b0007c70000f03a5e0580a0480070000f454100580a0c40070000f038100580a06ca870000f00c10058010c40070000f16810028120ec0070000f11810028120005370000f038100c41a1340070000f040010483b0005370000f038100580b32c0070000f03810058df1d4007
  | 7, 8, 3 => 0xf038d20580a0c40070000000c100580106c0060002d03816028121900070000f00c103a40a0480070000f038103a4010480070000e0401611c310fc0070000f68810058470480070014b03810058010500070000f00ce80400a0480070000f03a600580a0480070000f0381005a5f0c40070000f04016028b30ec0070000f0381d040160bc0070000f038103fc120680070000f038160281e190007001450401611c120fc007
  | 7, 8, 4 => 0x2303c0e040167ac3170002303c0e040160288670014b00c10058010480070000e04016028d50480070000e0400a06c3f0005370000f03a6101c0a04800700048038100580a0780070000f03810028dd1340070000f00ccd01c0a0480070000f038cd01c010480070000f04016004125200070000f03845058670480070000f7b010058470480070000f040160281b0c800700105038100580a06c0070014b03810058120b8007
  | 7, 8, 5 => 0xf00c10058330480070000f03810028df1340070000e59c16028129900070000f038100580a98c0070000f0381001c0a48c0070000f0400a0784d0ec0070002303c46040160281270000f454101a40a0480070000f0381001cf10480070002303c10058010483b70000f0380a0c44d1900070000f0381001c0a2800070000f118100580a2800070000f038100580a8a80070000f03810058126366270000f03810058540c4007
  | 7, 8, 6 => 0xf03810058013d00070000e040160b0120fc0070000f074100580a0ec0070000f038a901c120680070000f040160c41a0ec0070000304007028120001370000e04007004120001370000f038100281e04c5370000f038100580a99c0070000f03810028122a05370000f430170580a0480070002303c0e04016028a570000f0381005a660680070000f32410058120680070000f03810058129940070000f298100580a048007
  | 7, 8, 7 => 0xf04016028dd0ec0070000f038100580a9a80070000f038109a40a0480070005a00c100580a06c0070012c04007028120fc0070000f03845058120680070000f038100583d0680070000f0400a048320005370000e04016288540c40070000e04016288120fc6a70000000c10004120005360000f03810028b706c00700023038100580a06c3f70000e21c16028120fc0070000f03a6801c0a0480070000f00c100580a3d0007
  | 7, 8, 8 => 0xf038103dc0a06c0070000f0580a0c4640ec0070000f038103600a0c40070002303c0e0426e0281270002303c0e0401f028127000e000c10058010480070007203c030400a0480070007203c0e040010480070000f32416028121900070000f00c100586e0c400700003040160481a0fc0070019f6c00e040160281270000f038100580a9b40070000e040169b0120fc0070000304016028129ac0070000f038100281b3d4007
  | 7, 8, 9 => 0xf38030040160280070000f0381001c0a1300070000f038100580a22c0070000f038103640a0c40070000f168030400a0780070000f038160283d1900070002303c100580a0483270000f03810059140680070000f038101a00a06c0070000008c0304016004126001bb03c0e0400a0480070000304016004120680070000f038100580a04a7170000f04016028df0ec0070000f038100580a3e00070000f04016028129c26f7
  | 7, 8, 10 => 0x2303810028120fc537
  | 8, 0, 0 => 0x3c0e040160281200209803c0e074100580a04800803c0e040160281268400803c0e040160483106800852c0f038100580a07800803c0e178100580a0c400803c0e040160286e04800803c03041fd0580a04800803c0e041fd0580104800803c0e040164880a04800803c100580a868120ec00803c0e040160281271c008038100580a02c120fc00803c0e0400a0481e13400803e72038100580a04800803c0e00c100580a078008
  | 8, 0, 1 => 0x3c0e0400a0489e00053803d450381001c0a04800803c0e6b810058120680080000f038100580a25c96703c0e040169cc0a0480080000f03810058121d400703c0e04016028df0480080000f038160481a19000703c100580a0481e0ec00803c0e0580a048311900080000f038100281e0005370000f038100580a04873703c0e0401602a1e06c00803c0e04016029dc0480080000f4b0100580a0480074d40e04016028120fc008
  | 8, 0, 2 => 0x3d45038100584704800803c0e040160285704800803c1070c16028120ec00803d18038100580a04800803c0e040160284706c0080002303c0e040160281e703c0e040160281e06800803c0e040161dc0a048008038100580a048640fc0083802d038100580a04800803c0e040162740a04800803c0e04007028120007c803c0e040160281283c00803c0e040810580a04800803ce0038100580a07800803c0e0401602812884008
  | 8, 0, 3 => 0x3c0e040164e41206800803c0e040160287a04800803c0e040169d40a0480084d40f038100580a31400808c0f00c100580a04800808c0f038100580104800808c0f038100580a0489e803c0e9d0100580a04800803d18038103600a04800803c0e0401602850048008038100580a0483f0006a803c100580a0483b5200084980f038100580a06c00849c0e04016028120fc0080000f00c1001c0a0480070000f0381001c01048007
  | 8, 0, 4 => 0x3c0e040160498d06800803c0e059390281219000803c0e042770580a0480089280f038100580a04800803c0e0401602812940008038e404016028120fc0084980f03810028120005389d80f038100580a04800803c0e040160289707800803c0e0400a11c120005380000f0385e01c0a0480070000f038100587b04800703c0e04016029eb04800803c0e040168ac0a06c00803c100580a0483b86400803c0e0401602812304008
  | 8, 0, 5 => 0x8d2603c0e040160281283780e00c100580a04800803c0e04016028126680083780f038100580a0c40084980f038100580a28000803803040160281206c00803c0e0416d0580a04800808c0f038100580a11c12803c0e0400a25c123f800803c0e178100281213400803c0e320100580a06c00803c0e00c100581206800803c0e334100580a0780080000f04016028120ec00703c0e040160041205000803e78038100580a048008
  | 8, 0, 6 => 0x3c0e040160281285800803c0e04016028129c00080000f038100481a00053752c0f038160281219000803c0e040162880a37400803c5e04016028120ec00803c0e0400a048310005380000f038160281b19000703c0e0401602812000cc803c0e04016028650480085f00f038100580a0c400803c0e00c160281219000803c0e04016028120027a852c0f038100581206800803c0e04016028129e40080000f038100581b068007
  | 8, 0, 7 => 0xf00c100580a0780070000f03810058010780070002303c0e040160481a70000f0380a0486400053703c0e040160281e0027e808c0f038100580a04831803c0e0427d0580a04800803c0e040160281e0007c803ce0038100581206800803ce00385e0401602800803d45038100580a07800803c0e444100580a04800803c0e04016028120027c86040e04016028120fc00803c0e040160281200013803c109ec16028120ec008
  | 8, 0, 8 => 0x3c0e0401625c120680088f80f038100580a04800803c0e04016028121d40080000f03810028120009471c80f038100580a0480080002303c0e0580a04864703c0e0580a0481a19000803c0e0401680c0a04800803c0e04007028120ec00803c0e04016028ed04800803ce0038160281219000803c03040160281227800803c0e040160041227800803c0e040164e40a06c00803c0e041fd0580a0c400803c0e3341602812000808
  | 8, 0, 9 => 0xf0381001c0a0c400708c0f6c00e0401602812852c0f038100580a06c0080000f038990580a04800703c0e178102480a048008038100580a0481e0fc00803c0e334100581206800803c0e040160281204c8083780f038100281213400803c0e040070280104800803c0e0400a0481b1340080000f038100589804800703c0e041390281200053803c0e00c100580a06c00803db7038100581206800803c0e04007028120fc008
  | 8, 0, 10 => 0x3c0e334160281219000803c0e040161ec0a04800803c0e0427f0580a04800803c0e00c10028120005380000f03810058470c400708c0f038100580a0c40080000f51410058470480070000f040160285704800703da2038100580104800808c0f038100593902812803c030401602812000da84980f00c100580a0480084980f038100580104800803c03040160284704800803c0e040160044704800803c0e0580a25c12190008
  | 8, 0, 11 => 0x3e81038100580a04800876c2303c0e0401602812803c0e040160281292c00803c03040160281241000852c0f038100281200053803e80038100580a04800803d36038100580a048008038100580a0483f53000803c0e040168300a0480089240f038100580a0480083780f04016028120ec00803cbe038100580a04800803c100580a0481b0ec0080000f038100281b00053703d6004016028120ec0080381070c16028120fc008
  | 8, 0, 12 => 0x3c0e04016004120c400803c0e040162880a0480084d00f038100580a07800808d4b03c0e0401602812803c0e040160481a0007c803c0e040160281e31800867c0f038100580a0480080000f03810058a20486a70002303c0e040160281b70000f038870580a04800703d45038100581206800803c0e040160281b0680080000f038100582c04800708c0f038030401602812803ce0038100580a06c00803c0ea08100580a048008
  | 8, 0, 13 => 0x2303c0e0400a04853703c0e0400a0481a00053803c0e0580a048640007c803c0e040160281e0ec00803c0e0c0100580a04800803c0e040168480a04800803d45038160281219000803ce00381002812000538000de00c100580a0480079440f038100580a0480080000e04016028120fc00700003040160281206c0070000f00c100581206800703d0c00c100580a0480084d40f454100580a04800803c0304016028120c4008
  | 8, 0, 14 => 0x8c0f038100580a0481a803c0e042830580a04800803c0e334100580a06c00808c0f3800e0401602812803c0e040160281e0fc00803d180381001c0a0480080000e04016028ed0fc00703c107f416028120ec0085c42303c0e0401602812803d18038100580a21800803c0e178100582c0480080000f00c16028121900070000f038160041219000708c0f039da0401602812851448038100580a04800803c0e040160289706c008
  | 8, 0, 15 => 0x4d00f6040e0400a04800803c0ea18100580a04800803c0e334100281200053803c0e04016028120007f803c03040164e40a04800803c0e040164e4010480080000f038100580a3180070000f038100580a314007038100580a0483f4c000808c0f038100281213400803c0e0400a25c1200053803c0e0401602812a140080385e04016028120fc00803c0e0401602812a100084d40f038100580a04800803c0e0401602801078008
  | 8, 1, 0 => 0x3c0e040160281b0007c803c0e04016028120006a808c0f038cd0401602812803c0e040160281200288808c0f04016028120ec00803d45038100580a06c00803c0e040070281200096849c0f038100580a0480080000f038100580a0a400703c0e04016028980480084d00f038100580a4500080000f038100580a32c0070000f04007028120ec0070000f03810059390c400708c0f038100580a25c12803e87038100580a048008
  | 8, 1, 1 => 0x3c100580a11c120007c8a2c0f038100580a04800803c0e04016028470c400803c0e04016a280a04800852c0f00c100580a04800852c0f03810058010480084d00f038100581206800803c0e042530580a04800803c0e040160281270400803d450401602847048008a240f038100580a0480080000f00c100580a06c0070000f038100580106c00703c0e040160481a6d800803c0e454100580a04800803c0e00c1005801048008
  | 8, 1, 2 => 0xf00c10028120005370000f03810004120005374d00f038160281219000803c0e0428d0580a04800803c0e040160481a0ec00803c0e040070281200013803c0e040160281200182803c0e0400a048001f053803dec038100580a0c400803d45038100281200053803c0e390100580a04800803c0e0401602a8c0c400803c0e36c100580a04800803c0e040a90580a07800803c0e040168900a0480084980f038100580a0c4008
  | 8, 1, 3 => 0x8740f038100580a04800808c0f038100580a0487c803ce000c100580a04800803ce0038100580104800803d18038100580a07800803c0e040160481a0fc00803c0e04016028129ac00803c0e040162880a0486a808c0f5140e040160281280000f038100580a2cc00703def038100580a04800803c0e040160282c048008a400f038100580a04800803c0e0401602a8f04800803c0e0428e0580a0480080000f1680e0400a048007
  | 8, 1, 4 => 0xf038100580a37400703c0e0580a0041219000803c0e042910580a04800803c0e041680580a0780080000f0381d0401602800703c0e0400a0489e13400803c0e0580a048640fc0080000f03810058310680070000f038100281e1340070002303c03040160281270002303c0e0401600412703c03040160281206800803c0e04016004120680083780e04016028120fc00803c0e0580a048640ec008038100580a0481b0fc008
  | 8, 1, 5 => 0x3c0e042610580a04800803c03334100580a04800803c0e334100580104800803c100580a0489e0ec00803c0e04132058010480080000f038100580a37c007a500f038100580a04800803c0e040170580a0780080000f040160281e0ec0070000f038160283119000703c0e5ac100580a078008a4c0f038100580a04800803d45038100580a13000803c03040160289704800803c0e040160049704800803c0e0401602812a48008
  | 8, 1, 6 => 0x3c0e040164e40a0c40083780f038100580a0a400803c0e042680580a04800803c0e040160281b0ec00803d360381001c0a04800803c0e040a90581206800803c0e0580a04864a5400803c0e0401602a1a04800803ce0038100580a27800803d36038170580a0480084980f0381002812134008038107f416028120fc00803c0e0400a11c121340084d40f038a90580a0480084d00f038100580a06c00803c1005951028120ec008
  | 8, 1, 7 => 0xf03810058620480070000f038cd0580a04880703c0e0400a0483b00053803d18038100581206800803d4500c100580a04800803d45038100580104800803c0e040160280106c00803c0e040072880a04800803c0e0401600412000ba84980f04016028120ec00803c100580a11c120ec00803c0e040160281b0fc00803c0e040160281e00013803c0e0401637c1206800803c0e208100580a04800803c0e0401602812000a88
  | 8, 1, 8 => 0x3c0e04016028126bc00803c0e040160281252000803c0e0580a0486483c00803d05038100580a0480080000f454100580a0480070000f00c10058010480070000e00c100580a06c0070000f038100481a13400703c0e0400a048311340080000e04007028120fc0070000f03810058120b800708d3403c0e0401602812803c0304016028120007c803c0e04016004120007c803c0e00c100580a0c40080000f0381005801050007
  | 8, 1, 9 => 0x3c100580a048310ec0080000f0381002831000537a600f038100580a0480083f00f038100580a0480080000f0380a0484d19000703c0e0400a0041200053803c0e4ac100580a048008a5c0f038100580a04800803c0e041680581206800808c0f038100580a0483b803d18038160281219000803c0e0401602812a580080000f038d20580a04800703c0e0400a0483f00053852c0f038100580a0c400808c0e04016028120fc008
  | 8, 1, 10 => 0x3c0e040160283106800803c0e04016288120c400803c0e4e0100580a04800803ce0038100580a0c400803c0e040160481a00096808c0f038100580a00412803c0e178100580a00096803c0e5a0160281219000803c5a00c100580a04800803c0e04017058120680086980f038100580a0480080000f040160481a0ec00703c0e5ac100581206800803c0e040165480a0480084d40f0381001c0a04800808c0f038100580a0483f8
  | 8, 1, 11 => 0x3c0e040160481a00013803c2d038100580a04800803c0e040160281250800849c0f0381001c0a0480080000f038100580a3b400703d36038100580a07800803c0e0580a0486400096803c0e04016028128380084d40f038100580a048a8803c0e0413902812134008038100580a0483f001a480000f0580a048640ec00703c0e040a90580a06c00803c0e040160485d06800803c0e040a2028b70480080002303c0e04016028317
  | 8, 1, 12 => 0xf038100281b13400703c0e04016028124c000803c1005939028120ec00803c0e040162880a07800803c0e51c100580a04800803c0e0401611c120006a803d36038103fc0a04800803c0e0427b0580a04800803c0e00c100281213400803d18038100580a06c00803e99038100580a04800803c0e178100580a04800803c0e04016028970c400803c0e0401602c120c400803c0e04007028120006a803c100580a0483b6fc008
  | 8, 1, 13 => 0xa6c0f038100580a04800803c0e041680580a06c00803c0e040160281e00080803c0e041650580a04800808c0f038102a4160281280000e040160281e0fc0074d00f00c100580a0480084d00f038100580104800852c0f03810028121340087e80f038100580a04800803c0e3901001c0a04800803c0e04016028120029a80000f038100580a23c00703c0e0580a0486400013803c0e334100580a0c400803c0e0401602812804008
  | 8, 1, 14 => 0x3c0e0416d0580a06c00808c0f4600e0401602812852c0f04016028120ec00803c0e040160290804800803c0e040170580a06c0080000f040160281b0ec00703c0e5ac100580a06c00803c0e040160280b07800803c0e118100580a04800803c0304016028120ec00803c0e04016004120ec0080000f380100580a27800703c0e040160481a1d40080000f4d8170580a048007038100580a0489e0fc00803d180381002812000538
  | 8, 1, 15 => 0x3c0e04016028120029c803c0304016028010480080002303c0e0400a0484d703c0e558100580a04800803d45038100580a0c400803c0e0400a0481a13400803c0e040160281200262803c0e04016028120b80080000f038e40580b04800703ce0038100281213400803c0304016028120fc00803c0e04016004120fc00803c0e040160280105000803c0e04016028620480084d40f038100580a0780080000f208100580a048007
  | 8, 2, 0 => 0xc100580a06c0060000f038103a40a04800703c0e0400a0480014c96803c0e040160285404800808c0f038100580a7ac12803c0e04016028120c800808c0f038105a0160281280000e00c10058010480070000f00c100580a0c40070000f03810058010c40070000f0400a0483b0005374980e04016028120fc008a740f038100580a048008038100580a11c120fc00803c0e0401602a5f04800803c0e04016028310007c8
  | 8, 2, 1 => 0x3c0e0429f0580a04800803c0e580100580a0480080002303c100580a0483b708c0f0396b0401602812803c100580a0481a0ec00849c0f038100580a07800803c0e0400a25c121340089282303c0e040160281280014b038100580104800703c0e040160281e19000803d36038100581206800803c0e040160281b0001380000f038cd01c0a0480070000f040160281252000703ce004016028120ec008a780f038100580a048008
  | 8, 2, 2 => 0x3c0e040160046e04800803c0e042a00580a04800803d3603816028121900080000f038100580a3d000703c0e334100281213400808c0f038100580a04896803810058a20285404800803c0e04016488120fc0084d00f27c100580a04800803c0e390103dc0a04800803c0e040160281e0006a80000f038100583304800703c0e5e8100580a0480083780f038100580a04800808c0f0381005c1602812803c0e0401602812588008
  | 8, 2, 3 => 0x3c03040a90580a04800803c0e040a90580104800803c100580a0483b54000803c100580a25c120ec0080007203c0e0400a0480070000e040160481a0fc00703c48038100580a04800803c0e390100580a07800803c0e7f4d20580a048008038100580a048310fc0080396704016028120fc00803c0e0400a0480004c53808c0f038100580a0485d85f00f038100580a04800803c0e040162881206800803c03040160286e048008
  | 8, 2, 4 => 0x3d18038100580104800803ea2038100580a0480084d40f038100581206800803c0e040161dc0104800803d45038100281213400803c0e5b8100580a04800803c0e042a10580a0480080000e0580a048640fc00703c0e0401602c1206800803ccd04016028120ec00808c0f038100580a04813803ce0038100580a25c00849c0f324100580a04800803c0e040070281207800803c0e058a20281219000803c0e040160481a000808
  | 8, 2, 5 => 0x3d81038100580a0780084d40f038160281219000803c0e040161ec120007c81c82303c0e0401602812803c0e040161e8010480084d00f038100580a0c400803ea4038100580a0480080000f00c10028121340070000f038100041213400708c0f0381034c1602812861c0f038100580a048008a8c0f038100580a04800803c0e04016028125d000803c0e0400a0484d0007c803c0e504100580a04800803d1800c100580a048008
  | 8, 2, 6 => 0x3c0e041900580a04800803c0e04016004080480080000f038100580a21800703c0e040160481a19000803c100580a0483b0007c803c0e04016028310ec00803d09038100580a04800803c0e324100580a04800803d4504016028120ec0084d00f038100586504800803c0e040163cc0a04800800135038a90580a04800703c03041680580a04800803c0e04168058010480080381005939028120fc00803d36038100580a06c008
  | 8, 2, 7 => 0x3c03040160281200096803c0e040160041200096803c0e04016028310fc00803c0e04016028125f800803d4503810058a204800803c0e040162880a06c00803c0e040160481a0006a803c03040170580a04800803c0e04017058010480080000f118100580a0480070000f04016004120ec00703c035ac100580a04800803c0e5ac100580104800803c0e390160280b04800849c0f038100581206800803d92038100580a048008
  | 8, 2, 8 => 0x3c0e0401602812002a6803c0e0580a0486400288803c0e040160281b00080803c03040160281217400803c0e040160041217400803803040160280104800849c0f038160281219000803c0e04016028010c400803ea5038100580a0480080000e040160281b0fc0074600e1f4100580a04800803c0e040160481a53400808c0f038100580a04800803c0e040160281293c00803d3603810028120005380380304016028120fc008
  | 8, 2, 9 => 0x3c0e040160041200013803c0e04016028330480080000f04016028120c800703c0e1781001c0a0480080000000c100580104800603c0e040160280b06c00803c0e040a2028120005383780f03810058330480084d00f038100580a04873808c0f4d80e0401602812852c0e04016028010480080000f038100580a048a8703c0e040165240a04800803c0e390100581206800803c0e0580a048640006a852c0e04016028120fc008
  | 8, 2, 10 => 0x23038100580a0483f703c0eaa0100580a048008038100580a0481a0fc00803c0e041c30580a07800803c0e0401602812001a484980e04016028120001383800e04016028120fc00808c0f03810058a202812803d2c04016028120fc00867c2303c0e04016028128a9c0f038100580a0480084d40f038100580a06c00803c0e444100580104800803c0e39016028121900080000e0400a0483f00053703c030401602812000138
  | 8, 2, 11 => 0x38100580a25c120fc00803c0e64c100580a04800849c0f038100580a06c00803c0e040160281b19000808c0f038100580a02c1286a00f038100580a0480084980f038100580a04813803c0e0400a0484d0ec00803d81038100581206800803c0e040a90580a0c400803eaa038100580a04800803c100580a0483b0026f84d40f038100281200053803c0e0401602aa90480080000f03810028123d400708c0f038100580a048808
  | 8, 2, 12 => 0x49c0f038100281200053803eac038100580a04800803d1804016028120007c803d18038100580a0c4008038cd04016028120fc00803c0e0400a004121340080002d038100580a04800703d8103816028121900080000f038100580a07800703c0eaac100580a04800803c0e0400a0484d0fc00808d3503c0e0401602812803c0e041fd0580a3d00084d00f04016028120ec0080000f03810058df06800703c0e040160281b0006a8
  | 8, 2, 13 => 0x3d3600c100580a04800803d36038100580104800808c0f038100580a0486483780f0381001c0a04800803c0e041680580a0c400803c0e040070281206c00803c100580a0483b0fc00803cbe00c100580a04800803c0e040160281287800803c0e040160290b04800803c5a038030400a04800803c0e0400a0480014c6a80000f038100283113400703c0e040165440a04800803c0e042ad0580a04800803c0e390100580a06c008
  | 8, 2, 14 => 0x3c0e040170580a0c400803c0e04016028470480080000f038a901c0a0480070000f04016028310ec00703c0e5ac100580a0c40080000f324100580a0480076380f04016028120ec00803c0e390100281200053808c0f038100580a0486a808c0f038100580a04970803c0e040160481e06800803c0e178100580a07800803c100580a004120ec00803810ab816028120fc00808d2703c0e0401602812849c0f03810058f1048008
  | 8, 2, 15 => 0x3c0e041c30581206800803dec038100580a04800803c0e0580a0481e19000803c0e1781070c1602800803c0e04016028125e4008038100580a0483f0007c80000f038450580a0480070000f038100580a0f400703c0e0401602812a3000803da2038100580a04800803c03040162880a04800803c0e040162880104800803c0e058a2028430480085140e04016028120fc00803c0e0401602812000da84980f038100580a048008
  | 8, 3, 0 => 0x3c0e70c160281219000803c0e04016028125d80080000f038100580a45000703c0e040168ac0a0480080000304016028010480070000f038100586704800703c03040160281200080803c0e040160041200080803d81038100580a06c0080000f03810058a20c400703c0e0401602812abc0081c82303c0e0400a0480080000304016028120fc0070000e04016004120fc00708c0f038e40401602812803c0e390100580a48c008
  | 8, 3, 1 => 0x3c102a416028120ec00803d0c038100580a0480084d40f00c100580a0480084d40f038100580104800803d18038100281213400803c0e17816028120008080000f038100580b0c400703c0e320100580a04800803c0e59c100580a0480080380304016028120001388742303c0e040160281280000e040160285404800703c0e040160283100013803c0e1f4100580a04800803c03040160280b04800803c0e040160040b048008
  | 8, 3, 2 => 0x3c0e04016028df0680083780f038100580a07800803d1804016028120ec00803c0e6b8100580a04800803eb1038100580a0480080000f03816028121900070000f0381701c0a04800708c0f6040e0401602812803c0e040160281222c0080000e04016488120fc00703c0e040160281218400803c0e0401602812ac000803c0e0427d0580a0c40084b00e04016028120fc0080000f03810058120680074d00f038990580a048008
  | 8, 3, 3 => 0x3c105a016028120ec00803c0e041c30580a06c00803db0038100580a04800803c0e0580a048645080080000f038100281204c53703c0e0400a0484d00096803c0304016028120006a803c0e04016004120006a808c0f0381001c0a0480080000f0400a0484d0ec00703c0e178100581206800849c0f00c100580a04800849c0f038100580104800803c03040160281219000803c0e040160041219000800048038100580a048007
  | 8, 3, 4 => 0x8c0f038100580a0481e8038100580a0483b0fc00803c100580a0483b00096803c0e04016028b30007c803c1005c16028120ec00803c0e042b30580a04800803d6b04016028120ec00803c03390100580a04800803c0e390100580104800803cdb00c100580a04800803d810384b0580a0480084d00e04016028120fc00803c0e178160281219000803c0e040164e40a04800803c0e0400a0481e00053803eb2038100580a048008
  | 8, 3, 5 => 0x52c0f038100580a04800803c0e040160481a002628ad40f038100580a0480080000f038100580a06c00703c100580a0485d0ec008038100580a0483f99000803eb4038100580a04800803c0e041fd0580a07800803c0e00c100580a04800803ce0038100586204800803d18038100580a0487c803c0e0400a0484d00013803d36038100580a0c400803c0e040160281263400876c0f038100580a0480080000f168030400a048007
  | 8, 3, 6 => 0x3d18038100589804800803c0e768100580a04800803d8100c100580a04800803d81038100580104800803c03040240580a04800803c0e040160283100080803c0e04016028120007380000e04016028310fc00703c100580a0483b00013803c0e040160286704800803db1038100580a04800803c100580a04a700ec00803c0e040162880a0c4008038100580a004120fc00808c0f0381070c160281284d40f0381005850048008
  | 8, 3, 7 => 0xf038100580a48c0070000f03810058f104800703c0e04016028120680080000f038100580a2800070000f038e90281219000703c0e0401602812ae000803c0e040160280b0c400803ce0038100580a0480080000f0381001c0a0780073780f038100581206800803c0e040160481b06800803c0e0401602ab704800803c0e178100580a06c00803c0e04016028970009685c40f038100580a04800803c0ead8100580a048008
  | 8, 3, 8 => 0x4d40f038101a40a04800803c0e27c100580a04800803de2038100580a0480080012c04016028120fc00703c0e17810028120005383780f038160281219000803c0e0580a0481b19000852c0f038100580a23c0080000304016028120001370000e04016004120001370381005922028120fc0084d40f038100580a0c4008038100580a049c70fc00803c0e040070281227800808c0f038100580a0780080002303c0e04016028127
  | 8, 3, 9 => 0xf0384b0580a04800703c0e040070284704800803c03040160281207800803c0e040160041207800803c0e0401602812002ba803c0e041320580a04800803d18038870580a04800808c0f0385e0401602812803db7038100580a04800803c0e0401602ab904800803d36038100281213400803c0e040160281e7380088e80f038100580a04800803c0e040160281254000803c0e0401602897048008038102a416028120fc008
  | 8, 3, 10 => 0x3c0e041c30580104800803c0e040a2028121340084600e04016028120fc008aec0f038100580a04800800127038100580a06c00703c0e04016028310006a800126038100580a04813703c0e041fd0581206800849c0f038100580a0c400852c0f208100580a048008038100580a0483f88400803c0e334100580a0480084980f0381001c0a0480080000f038100580a13000703c0e04016028311900084980f118100580a048008
  | 8, 3, 11 => 0x3c0e0401602812000ba803c10058a2028120ec0083780f038100580a06c008038105a016028120fc00803c0e0580a048645d000803c0e760100580a0480087b80f038100580a04800803c0e390100580a0c400803c0e042ae0580a04800803c0e7f416028121900080000e0400a0484d0fc00703c0e334103640a0480080000f038070280b04800703d0500c100580a04800803d3604016028120ec00803c03041c30580a048008
  | 8, 3, 12 => 0xf038160284304800703c0e0401611c120c400803c0e04016028120027e80000f460100580a0487c70000f0385e0580a1740070381005c16028120fc0084d40f038100281213400803c0eaf0100580a048008000100580a0483b0fc0070396b04016028120fc00803c0e04016028120007c80000f038100580a0500070000f0381001c1206800703c0e04016028127cc00803d45038100580a04800803c0e04007028120c4008
  | 8, 3, 13 => 0x3d81038100580a0c40084980f038101a00a04800808c0f038100580a0481b84d40f04016028120ec00803c0e04016028120009a808c0f0381602812190008038100580a0485d0fc00803c100580a02c120ec0080000f03807028121900073780f038100281200053803c0e0400a0481b000538038100580a0483f0009680000f00c100580a0480070000f038100580104800708c0f038100581206800803c100580a0483b000808
  | 8, 3, 14 => 0xf0381005922048007038100580a004120001384980f038100580a07800803c0e042be0580a04800803c0e0400a0484d0006a803c0e040160284707800803c03178100580a04800803c0e178100580104800803d2c038100580a048008038100580a0483f00013803c0e04016028f104800849c0f038100281213400803c0e041fd0580a06c00803c5a038100580a04800803c0e0401602812002bd808cde03c0e04016028128
  | 8, 3, 15 => 0xf0381001c0a06c0070000f27c100580a04800703c0e04016028120026f803d92038100580a06c00803c0e00c1001c0a04800803c100580a0483b0006a86a00f0381005812068008038100580a3b4120fc00849c0f04016028120ec00803c0e390100281213400803c100580a048640ec0080000e1f4100580a0480070007208c0f0381002812703c0eb00100580a04800803c0eafc100580a04800803c0e040074e40a048008
  | 8, 4, 0 => 0x3c0e040160489e06800803c10058a2028570480080000f038100585004800703c0e040160281eac00084980f038450580a04800803c0e2ac100580a04800803ce404016028120ec00803c0e040160281231800803c0e04016004120b800803c0e04016288120006a80000f038100581e06800708c0f038100580a06c00803c0e04016028126d800852c0f0381001c0a04800803c0e04016b040a04800808c0f038107f416028128
  | 8, 4, 1 => 0x3c0e040160041206c00803c0e04007028120680084d80e04016028120fc00803c0e0580a0489e19000803ce00381001c0a04800803ec3038100580a04800808c0f038100281200053803c0e040160481a59000803c0e04016028120ec0084980f03810058670480080000f038160281e19000703c0304016028120c800803c0e041c30580a0c400803c0e040160281e22c00803c0e042ad05812068008b080f038100580a048008
  | 8, 4, 2 => 0x3d8104016028120ec00803c0e4e0100580a0c40080000f038100580a0c400703c0e040164e40a0780086380f038100580a04800803c0e0401602ac504800803c0e04016028760480084980f038100581206800803c0e0401611c1206800803c0e040160280104800803c0e0401602812b100083780f00c100580a0480083780f038100580104800803c0e04016028120fc00803c03040160281206c0080002303c0e04007028127
  | 8, 4, 3 => 0x3c0e3341001c0a0480080000f038100580a22c00703c0e0401602812002c78038100580a0483f0008080000f03810058650480074980f038160281219000803c0e04016028b304800803c0e0580a11c1219000803c0e0400702897048008b180f038100580a0480088540f038100580a04800803c0e04016028ed0fc00803810058a2028120fc008
  | 9, 0, 0 => 0x4d40f038100580a04800803c0e040160280b04800803c0e04016028120008080000e04016028120fc00703c0e040162880a04800803d36038100580a04800803c0e040160281200013803c0e040160281217400803c0e040160281200096803c0e040170580a0480080000f04016028120ec00703c0e5ac100580a04800803c0e041680580a0480080000f038100281213400703d18038100580a04800803c0e040a90580a048008
  | 9, 0, 1 => 0x3c0e04016028122780080000f038100580a07800708c0f038100580a0480080000f0381001c0a04800703c0e041fd0580a0480083780f038100580a04800803c0e040160281206c00803c0e178100580a0480080000f038100580a04800703c0e041c30580a04800803c0e040160281207800803d81038100580a04800803c0e390100580a04800803c0e04016028120006a849c0f038100580a04800803c0e0401602812190008
  | 9, 0, 2 => 0x3d45038100580a04800803c0e334100580a04800803c0e04016028970480080002303c0e0401602812703c0e040160281206800803ce0038100580a0480080000f038100281200053752c0f038100580a0480080000f038100580a06c00703c0e00c100580a04800803c0e040164e40a0480080000f03816028121900070000f038100581206800703c0e04016028120c40084980f038100580a04800803c0e0401602847048008
  | 9, 0, 3 => 0xf038100580a0c400703c0e040160280104800803c0e04016028120fc00803c0e04016028120ec0084d00f038100580a0480080000f00c100580a0480070000f038100580104800703c0e04016028120007c8
  | 10, 0, 0 => 0xf038100580a048007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
  | 6 => 74
  | 7 => 84
  | 8 => 84
  | 9 => 84
  | 10 => 74
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0000fc07e1e00000000000000000186f00000000000000003fc003f01f8780000000000000000079bc0000000000000000fffff00000000000000000001fe001feffc3f8383000000000038e3cfe0007ffffffffffff800000000000
  | 0, 1 => 0xfffff80000000ffffffff800000000fffff001ffffe000ffc000001e0000000000030dfe6000000000000000000079bfc0ce00007800070000000f387999c1c18f0f0ce7201c71e7ff3f00000000000003c0003fdff87f0000000000000000079c0000
  | 0, 2 => 0x7f800000ff0000007f8001fe000ff007de1f81f8cfcbffc001fe001f0000003ce000000000000000000000061bc000fffff8000000000000000000038386ccccad6b9830d96fcaebffffe00000000000000000007f8003fc003e07f8007fc3fcf
  | 0, 3 => 0xff000ff87f9fc7c793333529467cf269035147070dff995ad7fc61b2dfffd700003c0003800000079ffccc1c1c300000000cc186cb780003e3e70f0f318dfe38e1800c0c0000000000003c0003f01f8780000000000007fffffe03f0f
  | 0, 4 => 0x7878663100000c37f9f0000000000000001c7000000000000000000000000030de00000000000000007f80000000000000000000000fffffffffffe3838600000001fe30d96f00038383000000000038e3cffe060e0e1800000007f8c37fbff0f
  | 0, 5 => 0x7860463100000c37f9f03e3e7fffffffffe38e180fffc7070c00000003fffff2de000700003c3023988000079ffcfcff0007f8007c0ff000fffff9e01fe000ff007de1f81feffcbc7070d999940033061b2df95800000000000007f8000000000
  | 0, 6 => 0xfffffffffffff00fff03f81e000000c0c08c6200001e7ff3f3800000000000000003cfe0000e0e1bfc000007f8c365bffc0e0e0c7878600000e38f3ff9e1ffffffffffffe00001ffffffc00001818118c4000030df85c000003ff328007f8c30003ff0
  | 0, 7 => 0x7fffffff000000007ffe3838600000001fe30dfef00038f8f3fffffffccf9e4d21fff8e0e1b3332b5aff8c365bf2bafffff800007ff00000fff801e00000c0c08c6200001e7ff3f000001818118c400003cdfe5e00000303023188000061bf0b8
  | 0, 8 => 0x7878600000e3800079e000000fffff001ffffe0000003fc001fe001f03fc003fe00007ffffc3cfdce77ffff9e40307ff0007f8007c000000f3879983838600000001fe30d96f00007070c000000033061b2df9050e0e1b3332b5aff8c37fbffbf
  | 0, 9 => 0xe0e0c7878673900e38f3ff9f9fe000ff000f81fe001ff0ff3ffc03ffe01ff043c0fc0e60680000033332b18e60c361bf2b8000007f800000ff000fc07f9fc03e7f00f3e0c0038fe70f33003fc001fe00fbffffc00000070706000000007fffff9fc000
  | 0, 10 => 0x7ffff80000e3800079e1c1c180000000001c71e7f00000000000000003ffffc001ff87ffffc00000000071c79fc00000ff0007f803e00000000000038386cccca0019830d96f00007c7cfe1e19ce7fc71c301e7e707063c0003800071c79ffccc
  | 0, 11 => 0xff0007f8007c0ff186ff87f9ffe386ffccafebfe30dffffffc7000198001a03300032c19450e0e183030842660c365bc20200ff0007f803ef0fc0000000001fe000ff007dffffff8cfcbc03fc001fe00f800003f19f978e000330003406600065bf28a
  | 0, 12 => 0xe0e0c7878673900e38f3f80000000000000001fffff86f00038383001e000e0038e3cffe16007ffc03ffc1f807ff803c0301f1f387879fffff1c70c0061e00000f0f0cc6201c7186ff3e000001ffffe00330618001958000003ffffc00667df0003ef0
  | 0, 13 => 0xe0e0c7878673900e380000000000000000000001c700000003fc00001ffe0fffc003fe0018007f8003fc01f0070078300001f1f380000000ff1c7cf78001c1c18f0f0ce7200000000000003fc000000003c3f03f19f87807f8003fc01f787e07e30000
  | 0, 14 => 0xfcfcf666656b5ccfbefbfe575c1c18f0f0ce7200001e70f3307c7ce00000003fc71c300000007f8003fc01f7e7e37e33f2ffffff807f803e00000000000001fe000ff007dfffffffffffc7070c00000003306180000007ffffffffffff807ff803c030
  | 0, 15 => 0xe0e0c7fffff39000000000001fffff0f0f3ffe00001fff0c3fffffe00000003ffffc000000000003ffffc00000000000000e0e0c7fffff3900e38f3ff9f9ffffffffffffe01c71e7f00000000000000000038e30de00000000303020000000061bf0b0
  | 1, 0 => 0xff0007f8007c0ff0000007f8038386ccccad6b9830c000cac07c7ce1e1e631bfc71f3de181f000000000000780007fc3f0f0000000000000f0fc0fc07e1e00000f0f0c001ffffe000f3c3ffffe00000003fc003fe00007f8003fc003e0000000000000
  | 1, 1 => 0x1c1c360604631cc186cb7e17000000fffff001fe30c000ffc0738f39866ba2b339e72c19457ffffc0000000667df7dfc000e3e3c8000000033e793480001fe000ff000f8000000000f303838301e1e7ce7fc71fcfe1867f8003fc003e07f8000000000
  | 1, 2 => 0xfffffffffffffcc186cb7e57438386ccccad6a00000000000000001ffffe00000003ffe007ff807ffc03fe0800000000000e0e0c7878600000e3800079e00038000cc0069e0301f8cfcbc03fc001fe00f8000000000000070000000000787007e33f0f
  | 1, 3 => 0x7f8000fffff0007e4000000cccca0019830c000cac3f3f3c0000000333efbefe0000000030302318e60c361bf0b80000000000000f0000ff87f9fffffff0f0ce72000000000003fc00000000003fc003fe1f87f07063c3c339c8071c0003cf0
  | 1, 4 => 0x1c000000000c0180cb7800000000c0c08001ffffe000c2c07070c000000033061b2df95d0ffffc3cfdc677ffff86003031f1f3ffffffffff1c7cf7ffffffffffffffffe01c71e7ff3f000001fffffffffc71c301fff8e0e1b3332b5ae60c365bc000
  | 1, 5 => 0x1c1c3666656b500000c37800000000f0f0c00001c7186ff3c38383181810000038e3cff858000003fffff188000061bf0b8ff1c300000000ff186fff8001c1c180000000001c71e7ff3f3fc00000000003fc003fe00007ffffffc003e0000000000000
  | 1, 6 => 0xff0007f803e00e00f06785838386ccccad6bfe30dffffffc00001e0000003ffffc001e60000003fffffffffffffffc0001c1c37ffffeb5cc186cb7e57438386fffff0019830d96f000000001fffffffc000030dffff8e0e1b3000000660c365bf280
  | 1, 7 => 0xff0007f803ef0ff8fc67e5fc1c18f0f0ce73fffffe7ff3f3ffffe00000003fc61bffe0000000033332800660c361bf2b0e0e0c7800000000e38f3ff981c1c180000000000000000000383831e1e18000038e3cfe0000e0e18cccd4a5660c365bcd45
  | 1, 8 => 0x1c1c3666656b5ff186fffffffc1c183030421001c7061031107070d98001a033061b2df94570706000000000071c0000000ff00fff807fc10000003981a000000ccccac620000186fc2e3ffffe1e1e7ffffc71fffe1878e0e1b0302000660c365bf0b0
  | 1, 9 => 0xffffffffff80000000fffffe1c0000c0c08c6200001e7fc2e3ffffffffffffffc003fe1fe7ffffffffffc00000000000000fffff9f9fb9cefffff3c81e8e00000000000019830d86f00000000199994003ffffc0019587f8e1bfc003e07f8c37ffffcf
  | 1, 10 => 0x1f1f3f87860c600e380c079e638386cccca0019830c000cac3ffffe00000000038e000000000000000000007fffffffffff0000000000000ff000ff87f9fc0000f0000e01e0001ff0ff3ffffffffffffffffffcf21fff80000000000007f8007e03fcf
  | 1, 11 => 0x1f1f3e7e7def7ff1c7cf7e777ffffffffff001ffffffffffc07070d99995ad4000030df85c007ffc03ffc1ffffff863c333ffffffffffffffffff0000000000000000000000000000000003fc001fe00fbc0003f01f87807f8003fc01f787e00003f20
  | 1, 12 => 0x7fffffff000001ffffff33335ffe00001fff353c7070d99995ad4cf9e4d206a2fff063ffc33fcfff1c7ffffffe3e3cffffffff000003487ffff8000fc000f0198001f70fb3803fc001fe00fbc3f03f19f978e0e1bfffff5afffffe5bfffa
  | 1, 13 => 0xff000ff87e1e38386ccccad6b9830c00000007070dffffffff3061b2dffff800003ff02318ff80061bfff8e0e0c00000000fffff0000001fffff00000001fffffffffc3c03ffe01ffe0ffc3ffff1ff9f807f8003fc01f7ffe07e33f2f
  | 1, 14 => 0xe0000780038f0e00fc67e5fc1c18f0f0ce73fe38e1800c0ffc001fe001f003c0000e0060000e03033231ae00c065bf2bafc1c37e6657b5cc186fbffdfc3e3e7fffffffffe38e180ffff83831818118c4038e3cff85c0e000000000006600065bc000
  | 1, 15 => 0x7f8000f0fc0fc07e5e01fe000ff007d8030190cc8abfc001fe001f0003ffc01e018000003fffffffffffffffffff1c1c30000000000000c37800000000f0f0c001ffffe00000038f8f26666bffccf9e4d206a7fffffc00000007ffff9e40000
  | 2, 0 => 0x7878600000e3800079e1c1c180f0f318c01c71e7f0c0c7070d99995ad7fffff2df95d0000000000000660c300000001f1f3878798c600e38f3ff9f806061c3c39ce6660838efc6e47070c000000033061b2de000000003ffffc000071c0000000
  | 2, 1 => 0xff0007f803ec0180c8600000038000000001e0301f8cfc3fffffe00001ffffc71fffe187ff8003fc003e07ffffffc3fcffffffffffffff00000f38799838386fffffd6bfe30d96fffe803fc000000003ffffff180007ffffffffffff8071c0003cf0
  | 2, 2 => 0xfffff80003fff000007ff80000000000000000000000000000001fe000003ffffc001fe00e0e18033001a660c365bf22a1f1f3ffffffff000000c07ffffffff0000000000000000ffffff831fe001f03ff8e3ffffe7ff8003fc003e0660007dc3ece
  | 2, 3 => 0x1c000660034c0180cb7e45438386ccccad6b9830d96fcaebffffe00001fffffffc001ff871f1e400cd4a50073c9a40005e0e0c7878673900000f3ff9f8000000000000000001e00f03000001818118c4038e30df85c7fffffffffffffffff8003ff0
  | 2, 4 => 0xfffffe66656b5ffffffffe575fffffffffffffffffffff000383831ffffe000038e3cfe00071f1e733328a5660c31a432b51c000666046b1cc000cb7e575c1c18fffffffe01c71e7fffff83831e1e19ce4038e0c21e7e70706000000000071c1840000
  | 2, 5 => 0xff1c37ffffff500000000000001fff00fff07e000000000000000001e1e6003ffffc000180000003ffffffffffff8003fffff0007fffffc0ff000ff87f9ffe01fff00ff821800c063024383831e1e198c4038e3cffe7c707063c3c339c8071c79c3cfc
  | 2, 6 => 0x1c1c37fe67ff5cc186cb7e5f5fe000ffffff81fffffff0ffffffffffe001f03fffffffffe7fffffc03fc01f7fffffffff2ffffff80000000ffffffff801fc1ff800ff007de1ff1ffffcbf83801e1e11ce403803cffe7e000003ffffc00000000003ff0
  | 2, 7 => 0x7878673900000c37f9f9fffff00000e7200001fff003383831e1e19ce4038e3cfffff8e0e1b030235a8000065bf0ba1c1c37fe657f5cc186cb7fffe3e3e70f0f3001fe38e1800c03f3f3df9f9def733efbefff7f7f8003ff023f8ff8007ffffff
  | 2, 8 => 0xff1c3666656b5ff186fffe5743e3e7ccccad6bfe38f9efcaeb83831fffffce7fffffcffffe707063f3f3bde8071c79ffefe1c1c37e7e76b5cc186cb7e5740000000fff00001ffe00000c3ffffffe001f03fc003fe1fe7f07063fffff9c8071c79ffffc
  | 2, 9 => 0xff00fff807fc10f03f039800000000ffffff81ffffe000fffc7070c18184213306182001010000033332b5a8000000032baffffff8786739fffffffff9f83e3e70f0f318dfe38e180ffffff831ffe19fe4038e3cffe7e7ffffc0000000000007ffc000
  | 2, 10 => 0xffffffffff83e000000000001ffffffffffffffe30dffffffffc03ffe001f07fc003fe7fe7fff06000000007fffffffc000e0e0c7878673900e38c37f9f1fffff00000001e1f81f8c0003fffffe1e19ffc038e3fffe7ff07060000039c8000079fc00c
  | 2, 11 => 0xfffff80000000fffffff80001fffff00fffffe00001fff00fc0000199ff4003ffffc001fd80e0e1800000000000000000000000000000000fffffffffe5e3e3e70f0f318dfe38ffff0c3c00001ffffe0ffffffc001ff80e0e1b3f3ef5aff8e3e5bf3ba
  | 2, 12 => 0xff0007fffffffff000ff87ffe00000fffffffe00000000f3f073fcc00000003f3f1bfde0000f80003c000607f800060030300ff0007f803e00000c06605001c790033501401cf2000000003fc001fe00fbffffff19ffffffffffc003ffff8007ffffcf
  | 2, 13 => 0xe0e0c79f9ef7b00e38f3ffbfbffc18fff0cff3fe001ff0ff3c73fcc01fe00fbf3f1bfdff9780000300003000000061bf088ffff07fff87fefffc0ffe7fdffffff00000f8000001fff003f838306666a420cf9e4c206a27fffffffffffff87e07e33f2f
  | 2, 14 => 0xfffffe67fd6bf00000000000006061030310846608208004078f8f200660028cf9e4d2068280706003c301c8071c003c03000fff807ff83ff0fc0fc67e5ffe01fff00ff821e07e00003407070d99995ad7fffffffffff8000000000000660c365bf2ba
  | 2, 15 => 0x7fffffff00000fffffffc7c790000029400000690001403fc001fe00fbf3f1bfdffdfffffff0302318fffffffff0b8e0e0c7878673900e38f3ff859ffc1800000001ffc71fff0000000000000000003ffc01e018007f800000000000000000000
  | 3, 0 => 0xffffff8000700fffffffff99801fe000fff07c01ffe00c00c38f8f200000528cf9e4d206a2f07063c3c339c8071c7fffcff00ff3007fd03ff0fc6fc7fe7e38386fffffd6a00000000000003fc1ffffe0fbffffff19ffff1f1e4cc000a019f3c9a40d45
  | 3, 1 => 0x7fffffc1fffff0007fe1fffff00000fffffffffff003fffffffffffffffc71c300181800003ff328007ffff8003ff0000007fffffff000000007fe03e3e70ffff1fffe38e1800ccc73fcc00000003ffffffde000707fe000000007fffffffc000
  | 3, 2 => 0x7fff8000fffff0007fc000000ccccad6a0000186fcaeb8383180001800038e3cff844707063c3c301c0071c79ffcfcff1c37fe657f5ff000ff87f9e38386fffff001fffff96fffc07c7cf9f9f7bdf3061b2df95d707fe00000000787fc7ffc000
  | 3, 3 => 0xfffff80000000fffffffffffe00000fffff001e1ff0000ffc0007c0001e001bc0703f01f87807f9c03fcc1f787e3fe33f2fe0e0c787fff3f00e38f3ff9f8000000000000067cf26903517fffffff995fd400000000000000003ffffc007ffff80032b0
  | 3, 4 => 0xe0e0c7878673900e38f3fe1703e3e70f0f318dfffffffffffc0000001ffe0fffffffffffff800003fffffff800000000000000007ffff800fffff0007e41c1c18fffff001fffffe7fffc07c7ce000003180000030000180000003000180000061bf028
  | 3, 5 => 0xff1c70c00607fe3e7ff0f3f8dfe38fff0ff3c7070d9f9f7bdf3061b2df9dd800003ffffc007ffff8003cf0e0e0c0000073900e38f3f801800000fffffe7200000000fff003ff001ff80fc03fe001e0187ffffc3c3cc637fffffffc303
  | 3, 6 => 0x1f1f3fffff8c6fffff0c07fe6000000f0f3001fe38e0000c03ffffe00000003ff8e3ffe00000000003fc01f780007e03f2f000007878663100e3800079e1fe000ff000f81fe30dffffffffc00000000003ffffffe000000000000000007fffffffc000
  | 3, 7 => 0xff000000007c000000ff8001e01fe000ff007dfff81ffcffbffc00dfe015f043c0180e6068000003f3f38007ffff8003ef000ff0007f803efffffffffe5e3838600000d6b9830d96f002b83831e1e19c00038e3cffe7e71f1e4cccd4a50071c1840c44
  | 3, 8 => 0xfffffffffffff000000007ffffe000ff00ff801e07e0700343fc03ffe01ff043c0000e00600e0e1b3332b5ae60c37fff2bf1cff3667fd6bffcfc6ff7ff7e38386fcfcef7b9830d96ffbf8000000000000000000001fff800003ffffc007ffff8003fc0
  | 3, 9 => 0xfffff8000003e00000fff801fc600033000280660006903517ffffffffffffc000000000180f8f9c3c3cc637f8e380003000000060604631cc186cb7e575fffff00000001fffff96f00038f8f26666a000cf9e4d206a000000303023188071c79ffcfc
  | 3, 10 => 0xe0e0c7878673900e38f3ff99801fe000ff007de1ff1ffffffffc001fe001f03fc71ffe1fe7807ffc03fc01f787fffe3ff2f000007ffff8c6fffff0007fe63e3e70000018dfe38e1800c0c03fc001ffe0ffc3f03f19f9f8e0e183c3cc427f8e38400302
  | 3, 11 => 0xff0007ff83ef0ffffc67e7fffc18fffffff200000000000003801e1e198e4038e3cdfe7e007003c3c301c0071c7833cfc000007ffff800fffffffffffe0000000000001ffffe000ffc3ffffe00001ad400003ffe0057f8003ff32be07f8c37fc3fff
  | 3, 12 => 0xe3e3cf9f9ef7b00e38f3ff9f801fe000ff007dfff8ff8cfcbc00001fe000003ffffc000000007f8003fc01f787fffe3ff3f00fff807f803ff0fc0fc7fe5fffffffffff001ffffe000ffc003fc001fe00fbc07003001818f8e183c308627f8c30600303
  | 3, 13 => 0xe0e0c7fffff39fffff0007fe1ffffff0f0c001fffffffff3c003ff001ff80ffc3fe3f1ff9f800003fffff18fffffe1bfff8000000000000000e38f3ff9f9fe01fff000f801e07e073030000001fffffad7ffffc001ffd0000000300018780007e33f2f
  | 3, 14 => 0xff00fff807fc1ff000ff87f9e01fe000ff007de7ff3f9cfdbfffffffffffffc000000000687ffffc00003ff800007fffffffffff80000000cc186cb7800000000fffff001ffffe000fffc00001e1ff8003ffffc001ff8000003ffffc007ffff8603ff3
  | 3, 15 => 0xff00c7f8067c10f03803981a000000cc000001ffffe000ca0383ff1e1ff9cffc3fe3ffffff8f8f9c3c000607f8e38600303fffffffff87fe000000000001fffffff000f81ffffffff0003ffffe1e1e673bfc71cf20183f0706303023188071c79fc000
  | 4, 0 => 0xff00fff807fc10003803981a1fffff00000001ffffff8c000380001e1e19cc4038e3cffe7e007ffc03fc01f007ff803c020ffffff878673900e38f3ff9f838386fffffd6b9830d96fffe8007ce001e60180071c0000007e7e7800000007fffffdfc000
  | 4, 1 => 0xfff8000000000fff007800001fff0000007e0000000f00038383181e118e4038e3cffe5e7ffffffffffffe67df7dffefee0e0c7878073800e38f3ff9d9c1c18fff0fff201c71e7ff3f3fffff99995ad4000000000000f8f9cfcfdce77f8e38600f47
  | 4, 2 => 0xe0e0c7860473100e38f3ff9f80000033335294000000003517fffff99994003ffffffff9580e0e1800000007ffff8000000fffff8000014affffffff800a38386fcfced6b99f7d96ffbeb8f83066608520cf8e0d206a2f1f1e7c3c33bd8071c7bffcfd
  | 4, 3 => 0x7ffffffffffff0007fe1fffffffffffff9830d96f0003fc001fe001f03ffffffffffff07063fffffff8071c79ffcfcff0007f8007c0ff000fffff9ffffffccccafff9830dfffcafc7070c00001ad4000032de005000003c000000000000003cc0
  | 4, 4 => 0x1f1f3fffff8c6ff1c70c00607c1c18f0f0ce7201c71e0cf3f3fc001fe001f03fc003fe1fff800003f3f3800667df0003ef0000007fffff39fffff0007ff801fe000ff007c00000000fcbc00001e1e19ce400000001e7e7ffffc00000007fffff9fc000
  | 4, 5 => 0xff0007f803ef0fc0fc67fffc7c793333529467cf269000007070d99995fff3061b2df95ffffffc0000000787fc7ffc000fcfcf78786739ccfbefbff9f838386ffffffff9830d96fcae87070d99995ad7fc71f3df9ddff8e1800000007fffffffc000
  | 4, 6 => 0xfff807ff83f00fff0000061c1c18f0f0cffe01c71e7ff3fc00001ffe18003ffffc001ff87fffffc3ff39f8000000000001c1f3e667deb7cc1c7cb7e57400000fffff001ffc70000ffc07c7cffe1fff1ffc71c3001e9ffffffffc33fc800000000000
  | 4, 7 => 0x1f1f386061084ff1c70c00405fffffff000001ffffffffff0003fc0000000fbc0003f19f87f071e7c3cf79d8073cf9ffcfcfffffffffffc0000000000001fffff00000fffffffffffffff8383000001ce4038e3cffe7e71f1e4c0c108419f3c9a40c44
  | 4, 8 => 0xff0007f803ef0fc0ffffe5e39fe6fffffd7e000000000003838f060668428c39e0d206a2f07063c0003800071c79fc0001f1f3878798c6ff1c70c0000000000fffffd6a00000000ffe800001818118c4000030de000007ffc03ffc1f8071c003c030
  | 4, 9 => 0x7ff83f0000000000603e387cfccbdeb9e30f96fcaebffffe0000031bfffffffe001800003ffffca57ffff8003ff500000078798c6000000000607c1c18f0f0ce73fffffffffffffffffffffe003fffffffe0000e0e1b3332b5ae60c365bffff
  | 4, 10 => 0xfff807ff83f00fff0078001c1c18f0f0ce7201c71e7ff3c3ffffffe01fffc00003ffe06f807f8003fc01f000007e3000f000007ffff800ff0000007f8000000c0c08c6200000000c2c3fffffe1e19ce7fffffffe0000000000000000000007ffc00f
  | 4, 11 => 0xe00007878670000e38f3879f9fe007ff003f81fe00fff0ff3c0000199994003ffffc000000000003fc03fe0fffffffffffffffff800007ff00000f3f8019fffff00000001ffffffff0c0c0000000000003fffffffffe7fffffc00003ff800007ffc000
  | 4, 12 => 0x1c1c3667ffebfcc186cb7e5743e386cfccadebfe30d9efceec7c7ce001e001bfc71c300181800003fc003e0000000003fcf000007878663100000c37e1703e3e70f0f318c000000000003ffffffffffffffc003fe00007f8003fc03fe0ff8007fc3fdf
  | 4, 13 => 0xfffff800007ff0000000000000000000000001e1f81f8cfcbc7c7cf99995bdf3061b3df95df07063ffc33fc8071c79fffff00000000007ff00000000001fc7c793333529467cf2000350003ff201fea0fbc3fe7f19f97fffffffffffffff8000003fc0
  | 4, 14 => 0xe0ffc787fe73ff0fc0fc67e5fffffffcfcef7bfffffffffbfb83831f9f9dce733efbcfff7e7fffe3ffff3ffffffc7fffffffce0c7e7867b9cce38fbffdfc38000fffffd01fffff960ffeb83ff1fffffcfc000000000007ffffffffffff800007ffc00f
  | 4, 15 => 0x787fe000f0ff80007fe1c7c793333529400000000000003fc181ff18ffc3f03fdffdfff8e1bff32bfa800000000000fffff807f87fff0fc0ffffe5fffc18fff0cff200000000000000001fe01ff04000000000687ff063ffffffcffffffffffff
  | 5, 0 => 0xff0007ffff800fffffff87fe1fff9efffceffbfff7dffffffffc03e00001f04000000e600000000000000000781f81cc0d000ff0787fe03ef0ff8fc67fffc1c18fff0ce73ffc71e7ffff3fc70dffffffd7fffffffffffffffffffffffffffffe5bfffa
  | 5, 1 => 0xfcfcf7e7e77bdcc186cb7e575ffffffffffffff9f8dfeffeffffffe01fe00fbc3f03f19f97fffffffffffff8000061bf0b8ffffffff867f9fffffffffffe00000fffff001e1f80000fc83ffffffffe1ffbffffffffff7807ffc03ffc1f800000000000
  | 5, 2 => 0xffffffffffeb5fffffffffff43e0070f0031801e00e00000000070c019940d40061801e0187ffffffffffffffffffffff2ffffffffffffffffffffffff9fc601933005280060720100103f3ffdf9ffdefff3ffbffffffffffff30003407ffffffff28a
  | 5, 3 => 0x667fd000fcfc60007f61fffffffccafebfffffffffffffffff99ff5afffffffffffdfff8003fffffe0000000000000fffffe66656b5ffffffff8001f9f9efcfcef7a00000000000383ff1fffffcffffffffffffffffffffffff9cfffffffffffc
  | 5, 4 => 0xfffffffffffc0fffffffffffe39fe6ccffad7e000000000003fc001ffffff03ffffc001ff80e7f9bfffff5ffffffffbfffffffffffffffffffffffffe575ffffffffffffffffffe7ffff003fc199ff40fbf3f1bf19fdfffffffffffffff87fc7ffffff
  | 5, 5 => 0xfffffffffffffcc000cb0651401fe0ffffffffe1f81f8cfffc7ffce1ffe63fbfff1ff19f97ffff83fffffff7fffffff3fffff0007ff867c0ffe38ff87ffe38386fffffd6bffffe000ffc383831e1e19ce403803c19e167fffffffffffffff1c7ffffff
  | 5, 6 => 0xfffffe66656b5cc186cb7e575ffffffffffffffff81ffcffbffffffffffffffffffffffff87e7e7bfffffdeffffffdffffe1cff3667fd6bff0fc0fc67e5fc0000fffffe01fffffe70fff3fffffffffffffffffff19fff800000cccd40019f3c8000d40
  | 5, 7 => 0xffff37fffd7fffffc6ffffffe01fe0fffff07de1f81f8cfcbc03fc1ffffe0f8000000000007ff063c3c339cfff1c7fffcfcffffff87fe73fffffffffffffc1ff8f0ffce7e000000000003fc70dff995fd73061b2df95d707063c3c339c8000061bf0b8
  | 5, 8 => 0x78786000000000000001ffffffffffffffffffffff3f00380181e118e403803cdfe5e7ffffffffffffe60c300032b0ffffffffffffffffffff87fffffffffffff07dfffffffffffff3f3df9f9def4038e3cffe7e000003ffc30007ff1c0003ff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x494902aaa83def0400fc07e1f4848aa0808842aad35a7f53c36d241feaa0f7bfd043f61fe7f2322a8202210aab4d79fd4f09292ad5557800fffff51aa9e1fedaaffd58ffffed35fffffff939354141908557aebcfea787ffffffffffffd54b2d72ab0f
  | 0, 1 => 0xfffffd5557c21ffffffffa9e125255fffff001ffffea35ffc290915e1a1108555a6b4ffe7872322bc34239caab4d79ffcfce44007828071855410f387999c9c9af0f0ce72abd75e7ff3f1b5b55abab1fffd1a2bfdffdff2200280002002aa0879c14c0
  | 0, 2 => 0x920007faa8000ff4105187f8093fe055ff07fde1f81f8cfcbffd241feaa1f7bfd043fe1fe792122a0202210a214561bd0b0fffffd5557c21aa965ae500007878eccccad6b9871d96fcaebffffffffffffeaa596b95587ffa483fd543ef7fa087fc3fcf
  | 0, 3 => 0x494902aaa83def5410fd87f9f8787133335294678e26903516f8f1dffbb5ad7fde7b6ffffd72322bc34239caab4d79ffcfc3c3c744445421cc38ecb7a160363650f0f318d5428a1800c0f25241eaaa0f7bd5043f61fe7ededd7ffffdef7fffffed7fff
  | 0, 4 => 0xa4a4d7878663155ebad3ff9f125255aaaaf001ffffea3553c0d0d1d1111508730e3b0de858490002a8000007fa0828c14c000000000000005569a51aa9e17c78eaa88a843fef3db7f53c393935e1e19ce557aebcffe7e7fbebbff76bffffbcf7ffffff
  | 0, 5 => 0xa4245786846315569ad3ff9f0363655f5f37bd5428a180ac3efafbf5555f087fffff6fea7872322bc34239caab4d79ffcfcff6d57feac7ffff69affffffedbfead5ff8fffe9f95feffefcf0f1d9999508730e3b2df9586da483fd541ef7fa087ec3fcf
  | 0, 6 => 0x24b6f80557c2100bef02780604848ac0c08c62aad35a7fd3e3919154101108555a6bcfea785f1e3bff76a10ffbcf6dffff0e4e4d7878642155ebaf3ff9e0dadaa55550ffe000015caac3c90915818118c510a2b0df85c490813ff768007fbcf28d7ff0
  | 0, 7 => 0x2aaa83de00000000561ffefaeaa88a843fef3dfff53c30f0e2eeeeaf78cf1c4d217a7df1e3bbb32b5affbcf6dff6fa6d6d5000007ff00000ae5001ec8c8ad0d08e72aad35e7ff3f391915e1a11ce555a6bcffe7e52122b8302318aab4d69ff4f8
  | 0, 8 => 0x808087878600055eba51af9e125255fffff001ffffea35ffc3fd241feaa1f7bfd043fe1fe7adedd43cbdce7554b29600307ff4907faa87deff410ff87f9f7d7dfaaaaf843fffffb7f53c0f0f1d99995ad730e3b2df95d7fbebbff76bffffbcf7ffffff
  | 0, 9 => 0xf6f6ffd7d7f39ffffff3ff9f9ffb75ffffffbdffaebff0ff3ed803f5401f0043c0fc0e60681a1a3b3332b18e61c761bf2b8db4907faa83deff410fd87f9fc8a45f05a3e30aaaabe70f3336ffebffffeffbffffff7bffffb7b7eaaabe10ffffff9fd4f0
  | 0, 10 => 0x9292afffff800fffff51affe1ededfaaaaf843fffffe7f53c24a4ab5555e003ffffd46aa787ffffeaaabe10ffffffffd4f049ff02aff83fea0940ac4561e7878ecccca8439871d96fcac06c6cab4b46c62a851430140672726bc3c339caaf5d79ffcfc
  | 0, 11 => 0xff5927feed7deff79effafffffefaeffddaffffef3dffffffcf020198881a53300032c19451e1e3a3232a52e61c765bd2b249ff02aff83fef0fc0fc67e5fb7ff5fffff7fdffffffbdfffd25b40aaaa0ff800002b115879e162b331235ae614565bf2ba
  | 0, 12 => 0xe4e4d7878673955ebaf3ff9f96d6dfaaaaf843fffffa7f53c393935e1e19ce557aebcffe7e005b7c02abc10805f7803c0301b1b287879bdeaa1450c0061f4949af0f0cc62abd75a7ff3e24a4abffffe003bafbd04bdd8494957ffffc007ffffa8d7ff0
  | 0, 13 => 0xe4e4d7878673955ebaf3ff9f901010a0a0c000abd74a3553c3fd24154001003fd043fe0a6024ff8157fc1ff787e07e33f2f3f3f7c5455c21ee3cfcf7a161c9c9af0f0ce720104144aa03127fc0abfe0ffbc3f03f19f97a4ff8157fc1ff787e07e33f2f
  | 0, 14 => 0xfcfcf767676b5ddfbefbfedf5c9c9af0f0ce72ab861e7af3306c6ca14146002a85143000002cff9377fe9ff7e7e77eb7fbffffffffffffffaa965ae5561e93fe055ff07fdebfb5fbdfffcf0f1d1111508730e3b2de8585b5b7eaaabe10855f7813c030
  | 0, 15 => 0xf6f6fffffff39aa965a255618dadaa05050ffe000015ca0c3ffffff5555f087fffffffea78494957ffffc00554b28002b00f6f6fffffff39ffffff3ffff9ffffffffffffffffffffffffe929354141908557aeb4fea7812122b0302210a214561bf0b0
  | 1, 0 => 0xff4907faa87deff410ff87f9e7878eccccad6b9871d96fcae8fcfdf1f1f739fb8f3f3de9d9f6a483d5543ef7aa087fc3fcf49db02aff83def0fc0fc27e5f25255fafaf001ffffea35f3c3fffff5555f087ff5d7ff4a607fa483fd543ef550005702b0f
  | 1, 1 => 0x3c3c764645631cc38ecb7e17125255fffff001ffffea35ffc0f22a398ccba53321872c19457ffffeaaabe10ffffffffd4f0c3c389111280033c713480881fe920ff550fbdfe821ff0ff3dd9d9e1e1e7ce6a85168941867fa483fd543ef7fa087fc3fcf
  | 1, 2 => 0xfffffffffffffeebefef7f77e7878eccccad6b1020914a882a4a4abffffe002aa5940015805b007ea803e00850128108000e4e4d7878642155ebaf3ff9e092fa055dd07fde0f01f8cfcbf6ffebffffeffaaa596b11587a4f68157d41ff787407e33f2f
  | 1, 3 => 0x9292afffff800fffff51affe020204cccca0019871c825cac3f3f3d5151d08777efbefea781a1a3b2322b18e61c761bf0b8494902aaa83def5410fd87f9fffffffafafe73552cb5caa033fd241feaa1f7bfd043fe1fe7f2726bc3c339caaf5d79ffcfc
  | 1, 4 => 0x2c3c540444421c438acb7a16125255eaeaf001ffffea35d3c0f0f1d1111508730e3b2de8580dcdd43cbdc63554b286003033f3f7efefdfffee3cfcf7f77fffffffffffffffffffffffffc00000aaaa0f78000000015879e1e3b3332b5ae61c765bf2ba
  | 1, 5 => 0x3c3c7666656b5cc38ecb7e5754949af0f0c842abd75a7ff3c393935c1c1908557aebcffa785b5b7ffffff18f75f7e1bfbb8ff7d755445421ff79efffa9e1c9c9aa0a0c842abd75e7f53c3fd24154001003fd043fe0a607ffffffffffffd54b2d72ab0f
  | 1, 6 => 0x49ff02aff83fef0fc0fc67e5e7878eccccad6bbaf3db7fdbea4a4abf5f5e003ffffd46be7800000155541ef2ab4d28d7fffbebeffffffeb5eebefcb7f7757d7dffffff843dd7df96feec090915abab1ffd10a2b0dfddf9e1e3b3332a10e61c765bf2b0
  | 1, 7 => 0xc9ff87affe3fef5ffafdeffffededffafafe73fffffe7ff3f3fffff5555f087fffffffea781a1a3b3332a10e61c761bf2b0e4e4d7878642155ebaf3ff9e1c9c9aa0a0c8420104144a000393935e1e1908557aebcffe781e1e3a6666ab5e61c765bd9b5
  | 1, 8 => 0x7d7d76eeed7fffd79efffffff8181030304210238606103110f0f1d99995ad730e3b2df95d72726a8283210aaf5d79fd4f024005000004010000002100006868eccccac639871d86fcae1fdfde1e1e7ffea8516b941879e1e3b2322a10e61c765bf0b0
  | 1, 9 => 0x6d6d52aaa842100000ae55601c8c8ae0c08c62aad35e7fd3e3fffffffffffffff5d7ff5fe7ffffffffffe10d54b2d72ab00dbdba9f9fb9cebbd753c81e8e6868e8888a8439871d86f42c24a4abdddde003ffffd46bb787fbebbff76bffffbcf7ffffff
  | 1, 10 => 0x89898787860c655eba5daf9e67878ecccca8439871d96fcac3fffff5555f087fffffffea7824a48155541ef7ab4d7ed7fff0000000000000554105182981da920f5550fbdea821ff0ff3f6f6eafefeef7aef5d4f217a7a4a48155541ef7aa087ec3fcf
  | 1, 11 => 0x3f3f7e7e7def7ee3cfcf7e777ffffffffff843ffffffffffc0f0f1d99995ad730e3b2df95d005b7c02abc10805f7803c030fffffffffffffffffffffffff25255aaaaf001552ca000000127fc0abfe0ffbc3503f11f87a4ff8157fc1ff787e07e33f2f
  | 1, 12 => 0x9292ad5557bdefffff51aa9fedadaa11110ffe000015ca243cf0f1d99995ad6654526b53257ff6ebffd73fffff5d7ffffff414102aaa83de00000240561ff8900fc540f39ba821f70fb3b6ffebffffeffbebf97f19f97df5f7ffffff5afffffedffffa
  | 1, 13 => 0x494902aaa83def5410fd87f9e7878eccccad6b9871d96fcae8f0f1dbbbb5fff30e3b2dfddfdb122bff56318ffb4d69ffff8f6f6fd5557c21ffffff3fa9e1ffffffffffffffffffffffffd27ffeabffefffc3fbff1ff9fedff83fffc1ff7ffe87ef3fef
  | 1, 14 => 0x49ed02afa83fef0e80fc67e5fc9c9af0f0ce720104144aa032d8001540010003c0400e0060161e2b133235ae21c565bf2bafc7c77e6e57bddd79efbffdfc12120555507bc00000180ac3f93935c1c198c557aebcffa7c1e162a2202210e614565bd0b0
  | 1, 15 => 0x49db02aff83def0fc0fc27e5e93fe055ff07fdc1781d8cecbffd241feaa1f7aa8a2ab8b59f80000155541ef2ab4d28d7fff3c3c744445421cc38ecb7a16125255fafaf001ffffea35f3c30f0e26666af78cf1c4d206a7ededd4a8a9c005deba9e40440
  | 2, 0 => 0x9292afd7d7800fffff51af9e1c9c9aa5a5c9ceabd75e7f5fcefafbfddddfad7fffff6ffb7d0808122222800661c720950b01b1b2878798c6ff7df5daafe64e4ebc3c39ce6cc5978efc6e6fafbf5555f087bafbf2de858494957ffffc007ffffa8d7ff0
  | 2, 1 => 0x49ff02aff83fee0bc0ec6765e92fa055dd07fde0f01f8cfcbdb5b5400001ffc00002b94007ffedd7fffffef7ffffffd7ffffffffffffffffffd75ffd7f9f7d7dffffffd6bfffffb7fffeb6ffeb5555e083ffffff7aa787ffffffffffffffffffffffff
  | 2, 2 => 0x922457faa8021ff41051d7f8092920555507bd40001580ac3e4a4abffffe003ffffd46bff81e1e3b3332b5ae61c765bf2ba090902aaa83de000000c0561ffffffaaaaf843552cb5ca0003ffb75ffeb9fffffaebffffffffa483fd543ef7fa087fc3fcf
  | 2, 3 => 0x2c3c5626646b5c438acb7e5757d7dfeeeefd6bdd7df96fcae9b5b5400001ffd55a6bffea7fa0e1c400894a5004309200005e4e4d7878673955ebaf3ff9f892920555507bde0801f80fc3e92935c1c198c557aeb4ffa7c7ffffffffffffffffffffffff
  | 2, 4 => 0xffffff7777eb5ffffffffedf5fffffffffffffffffffffffffdbdbffffff087fffffcffff828a89333328a5661c732972b53c2c5666246b5cc28acb7e575c9c9af5f5cffeabd75e7fffff03020e0e08c60470c0c21626606040808100008e181840440
  | 2, 5 => 0xfffffffffffffaa965ae5561e93fff55fff7ff412cb58aac3e4a4ab5f5fe003ffffd46abf8494957ffffdef7ffffa8d7fffffdbaffffffdeffd75ff87f9f6c01faa00f8021c05e063024393935e1e198c557aebcffe7c72726bc3c339caaf5d79ffcfc
  | 2, 6 => 0x3c3c7666656b5cc38ecb7e575ffb75ffffffbdfffffff5ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd5557c21ffffffffa9e1dbffaf5ffcfffebff5fffffff93915e1e11ce557a6bcffe7e0000015554000000000002b00
  | 2, 7 => 0x24245686847394428ac37f178dadaa00000e72000015ca003393935e1e19ce557aebcffe7e16162b030235aa214565bf0ba3c3c76eeed7ffcc38ecb7f77e363650f0f30015428a1800c03f3f3df9f9def777efbefff7f7fb6abff563ffffb4d7ffffff
  | 2, 8 => 0xff7d7776656b5ff79efffedf47e7efcecebd6bdc79f9efcaebdbdbffffffce7fffffcffffe72726bd3d33deaaf5d79ffefebcbcf7e7e76b5ccbaecb7f5740125500aaf000017de00500c3fffffffffffffff5d7ff5fe7f2726bd7d739caaf5d79ffffc
  | 2, 9 => 0xb600fd5007c010f03f03981a125255fffff7bdffffea35fffc606081818421220410200101000001111014a00000000220affffffd7d7f39fffffffff9f8363650f0f318d5428a1800c0fffb75ffeb9fffffaebffffffb6b6a80000210800005728000
  | 2, 10 => 0xfffffffffffffaa965ae5561fffffffffffffffffffffffffffd255feaa1f7ffd043fe5fe7fffffeaaabe10ffffffffd4f0e4e4d7878673955ebaf3ff9f9fffffaaaaf843f5fcbfce5083b7b75e1e19ffd57aebfffe7fb23228000039c80000512800c
  | 2, 11 => 0xfffffd5557c21ffffffffa9e0dadaa00000ffe000015ca003e4a4abffffe003ffffd46bff81e1e3a2222a10c4082452800000000000000005569a51aa9e0363650f0f318d5428a1800c0e4a4abffffe003ffffd46bff81f1f3f3f3ef5af71e7e5bf3ba
  | 2, 12 => 0xff4907faa87deff410ff87f9e00000555507bc00000000ac3df7fdd11555087f3f3bfdea580d84803c1406355000060030349ff02aff83fee0bc0ec6765e0105100225000010c2000000127fc0abfe0ffbd7f6bf7bfffffb6abfd543ffffa087febfcf
  | 2, 13 => 0xe4e4d78f8e77b55ebaf3ffbfbffdbafff5cfffff861ffaff3df7fddbbff5ffff3f3bfdffdf92122b0302318a214561bf0b8ffff07fff87fefffd0ffe7fdedadaa00000ffe000015ca003f0b0a26666a420cf1c4c206a27fffffffffffffd7f2ff3bf2f
  | 2, 14 => 0xfffffffffffffaa965ae5561e06061030310844408208004070f0e26666a528cf1c4d206a2805268028301080555003c03049fffaafffbfff0fe5fc77e5f6c01faa00f8021e07e0730340f0f1d99995ad775e7b6ffb7d00000000000002214520950b0
  | 2, 15 => 0x2aaa83de00000000561e828200000029400000480001527fc0abfe0ffbd3f2bf5bfdfffffffababf18fffffffff4f8e4e4d7878673955ebaf3ff9f9ffdbaaaa0c843ffd75fff53c0000000000000000a2800a01824ff8157fc1ff504a05622b0f
  | 3, 0 => 0xffffffd7d7f39fffffffff9f8016d500aaf040017de00d00c1050400000052845040d20222f2726bc3c339caaf5d79ffcfc49ff72affd3fff0fcefc7fe7f7d7dffffffd6b552cb14aac2b6ffebffffeffbffffff7bfffe1e1c4cccd4a519e389a40d45
  | 3, 1 => 0x9292afffff800fffff51affe1fffffaaaaffffffffffff53ffffffffffffffeaa596b95587c94957ffffc007ffffa8d7ff0000002aaa83de00000000561e363650f0f318d5428a1800c0ffffff5555f087fffffffea787ffffeaaabe10ffffffffd4f0
  | 3, 2 => 0x9292afffff800fffff51affe04848ac4c48d6a8851586fcaeb93935c1c198c557aebcffa7c72726bc3c339caaf5d79ffcfcff7d77feed7ffff514ffd7f9f7d7dffffff843fffffb7fffc0fcfdf9f9f7bdfb8f3f3df9ddf6ffea82ab210faffd7ffd4f0
  | 3, 3 => 0xfffffd5557c21ffffffffa9e125255fffff001ffffea35ffc1256c0aabe0f7bc1503f01f87a4ff9557fcdff787e2fe33f2fe4e4d7878673955ebaf3ff9f80000000000000228202101103ffffffffffffeaa596b95587c94957ffffc007ffffa8d7ff0
  | 3, 4 => 0xe4e4d7878673955ebaf3ff9f8363650f0f318dfefbebb55fcc000000000000155a6946aa7800000155541ef000000002b0f9292afffff800fffff51affe1ededffffff843fffffe7fffc024240000003180000030000192122b0302318a214561bf0b8
  | 3, 5 => 0x1feb65ff5f3fbdfeaabff0ff3cf0f1d9b9b5bdf30e3b2df9ddc94957ffffc007ffffa8d7ff0e4e4d5050673955ebaf3fa9f8000005555063000000000ac3002db40155808402fa801e0187ffffebebfe73ffffffffd7f3
  | 3, 6 => 0x9b9bafffff8c6fffff5daffe6242450f0f30015428a0000c03fffff5555f087fffffffea7824a48155541ef782007e03f0fa4a4d7878663155ebad3ff9f1fe920ff550fbdfed35ff5ffffff6eb5555f003ffffffeaa7800000000000002ab4d28d54f0
  | 3, 7 => 0x6d490000007de00000ae0001e93fe055ff07fdebfa1fbcffbed801d540150043c0780e6068494957fbfbc007ffffa8d7ef049ff02aff83fef5fdafdefffe7878e8888ad6b9871d96f42eb93935e1e19ce557aebcffe7e61e1c4cccd4a519e389a40d45
  | 3, 8 => 0xfffffffffffffaa965ae5561f6c015aa00f8001e07e0710342d803f5401f0043c0d40e40601e1e3b3332b5ae61c765bf2ba7dff76effd7fffcfceff7ff7e7878edcdcaf7b9871d96feaf8000000000000000000000000494957ffffc007ffffa8d7ff0
  | 3, 9 => 0x6d6d5000007ff00000ae5001f8682033110294668206903517ffffffffffffeaa596b955878d8d943c3cc63550a2860030324245606046314428ac37e171fffffaaaaf843ffffffff53c30f0e26666a000cf1c4d206a012122b0302318aab4d69ff4f8
  | 3, 10 => 0xe4e4d7878673955ebaf3ff9f893fe055ff07fdebfb5fbdfffffd241feaa1f7bfd043fe1fe7a4fffd57ffdfff87f7fe3ff3f9292afffff8c6fffff51affe6121200000018c00000180000d27fc0abfe0ffbc3f03f19f978d0d143c3cc42550a28400302
  | 3, 11 => 0x49ffaaafffbfef0feffc6fe7ffffffffffffff552cb5caac3f93935e1e19ce557aebcffe7e607243c3c319c2af5d78f7cfc9292afffff800fffff51affe00000000000000aad34a3553c1b5b5400001ad400002b940057fac93ff76bef7fbcf7fd7fff
  | 3, 12 => 0xe7e7df9f9ef7b77efbf7ffbfa93fe055ff07fde1f81f8cfcbe4a4abffffe003ffffd46bff824ff8157fc1ff787e57e37f3f49ff52aff83fff0fc0fc77e5fffffffffff843ffffffffffc127fc0abfe0ffa82502b115878d8c903c34863550820600303
  | 3, 13 => 0xf6f6fffffff39ffffff3ffff9ffffffafaf843fffffffff3c127ff4abff8fffc3fabf1ff9fdb5b7ffffff18fffffe9ffff800000000000005569a51aa9e16c01faa00f8021e07e07303424a4abffffea53ffffd46bffd24b68157541ff783407e33f2f
  | 3, 14 => 0xff49fffaaffdfff435ff97f9e93fe055ff07fde3fa1f9cfdbfffffffffffffeaa596b95587b6b6a800003ff80000572800ffffffd5557c21eebefef7a16125255fffff001ffffea35ffc24a4abffffe003ffffd46bff8494957ffffc007ffffa8d7ff0
  | 3, 15 => 0xb600d550064010f03a03981a125255eeeef001ffffea35dbc3b7ff5ebff9fffd7febffffff8d8d943c3cc63550a28600303fffffffffffffaa965ae5561fffffffffffffffffffffffffd6d6ca1e1e673aa8514b00183f2726b8383318aaf5d79ff4f8
  | 4, 0 => 0xb600fd5007c010f03f03981a1fffffaaaaf843ffffffff53c393935e1e19ce557aebcffe7e005b7c02abc10805f7803c030ffffffd7d7f39fffffffff9f87878eddddad6b9871d96feee80048a00146000005140000007f7f7eaaabe10ffffffdfd4f0
  | 4, 1 => 0xb6f8055782100bef00780600048a000000420000000a000393935e1e19ce557aebcffe7e7ffffffffffffffffffffffffe4e4d7878673955ebaf3ff9f9c9c9af0f0ce72abd75e7ff3f3fffffddddfad6aa596b951050d8d947c7cce7550a28600b07
  | 4, 2 => 0xe4e4d7878673955ebaf3ff9f80000011110294000000002417fffffddddf087ffffffffb785f5f7eaaabe10fffffedfd4f0fffffd5557d6bffffffffa9eb7979efcfced6bbbf7db7ffbeb0f06066628528cf0c0d206a2f2f2ebc3c33bdaaf5d7bffcfd
  | 4, 3 => 0x9292afffffbdefffff51afffffffffffffffffdd7dfdefeefffd241feaa1f7bfda6bfebffff2726bd7d73ffaaf5d79fffffff4907faa87deff410ff87f9efafaeccccafff9871ddefcafcb0b1400001ad400002294005400003c1400002aa0828c3cc0
  | 4, 4 => 0x9b9bafffff8c6aa9650c05607c9c9af0f0ce72abd75e7ff3f3fd241feaa1f7bfd043fe1fe7c84853f3f38006efdf28d7ef09292afffffb18fffff51afff893fe055ff07fd41281588ac3c00000a0a00c60000000014067ffffeaaabe10ffffffffd4f0
  | 4, 5 => 0x49ff02aff83fef0fc0fc67e5f8787133335294678e26903514f0f1d99995fff30e3b2df95ffffffeaaabe10ffffffffd4f0fcfcf7c7c7739ddfbefbff9f87878eddddafff9871d96feefcf0f1d99995ad730e3b2df95d7ffffeaaabe10ffffffffd4f0
  | 4, 6 => 0xb6f8055782100bef0078061c9c9af0f0cffeabd75e7ff3fe4a4abffffe003ffffd46bff87ffffffffffffd54b2d72ab0f3c3e7e6675eb5cc3cfcb7e57525255fffff001ffffea35ffc06c6ca1e1e631aa8514300181fffffffffffffd54b2d72ab0f
  | 4, 7 => 0x1b1b287071884aa1450c00405ffffffffff843ffffffffffc125b40aaaa0ffbc1003f11f87f2736fc3cb79caaf7df9ffcfcfffffffffffffaa965ae5561edadaa00000ffeaad35fff53fd9191400001ce555a6bcfea7e61e1c4c8c948419e389a40c44
  | 4, 8 => 0x49ff02aff83fef0fc0fc67e5ffffffffffffff552cb5caac3f070e062668528c71c0d206a2f2726bc3c339caaf5d79ffcfc1b1b2878798c6aa1450c00606000005555052800000000ac2890915818118c510a2b0df85c005b7c02abc10805f7803c030
  | 4, 9 => 0x7c78fceccbd6b9c71f96fcaebfffff5555f39ffffffffea79c94957ffffca57ffffa8d7ff500000028280c6000000000607c9c9af0f0ce72abd75e7ff3f3ffffffffff087ffffffffff81e1e3b3332b5ae61c765bf2ba
  | 4, 10 => 0xb6f8055782100bef0078061c9c9af0f0ce72abd75e7ff3f1b5b5400001ffc00002b94007a4ff8157fc1ff504a05622b0f9292afffff800ffd755187f804848ac0c08c628851586fc2e3ffffff5f5fce7ffffffffe7e0000000000000000000000000
  | 4, 11 => 0xe4c087878671855ebaf3af9f9fe925ff553fbdfe82bff0ff3e4a4abdddde003ffffd46bb7800000000000002ab4d28d54f06d6d5000007ff00000ae5001ffffffaaaaf843ffffffff53c0000000000000155a6946aa7836b6a800003ff80000572800f
  | 4, 12 => 0x3c3c7666656b5cc38ecb7e5747e7aecfcdadefdc71d9efceec6c6ca1e1e631aa851430018180000155541ef000000002b0fa4a4d7878663144aaac37f170363650f0f318d5428a1800c0ffffffffffffffff5d7ff5fe7ffa483fd543ef7fa087fc3fcf
  | 4, 13 => 0x6d6d5000007ff00000ae5001e92920555507bde0d01f84fcbcf4f5d99995bdf30e3b3df95df2726bd7d73ffaaf5d79fffff00000000003de00000000001f8787133335294678e2690351527fe2abfeaffbc3f87f19f97fffffffffffffffebaffebfcf
  | 4, 14 => 0xedffd7affe7fff0fe0fe77e5fffffffefeff7bfffffffffbfbd3d3df9f9dce777efbcfff7e7fffebffff3ffffffd7fffffffcecd7e7a67bdddebafbffdfd7d355fffffd29fffffb75ffebffffffffffffeaa596b95587fffffffffffffd54b2d72ab0f
  | 4, 15 => 0x809287affe000f5ffa51affe18787133335294450c24802415b7fd5abff1fffd3f2bfdffdfffbebbff76bffd5082572ab0f6dff52aff87fff0fc0fe77e5fffdbafff5cfff550415caac3c0000000000000000000000007ffffffffffffffffffffffff
  | 5, 0 => 0xffdbafffffc00fffffffaffe1fffbefffdeffffff7dffffffc90014000010040000008400000000000000000280d00c40d0c9ff87affe3fef5ffafdeffffedc9afff5ce73ffd75e7ffff3fffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 1 => 0xfcfcf7e7e77bdccbaeeb7f57dffffffffffffffdfdffeffefffffffffffffffebf97f9df97ffffffffffffff75f7f7bfbbffffffffffffffffffffffffff25255fffff001f5fcaa04fc83ffffffffffffffffffffffff805b7c02abc10804b28028000
  | 5, 2 => 0xffffffffffeb5fffffffffff4240050a0030001400a000000000d1c0111408400e3801e0187fffffffffffffffffffffffffffffffffffffffffffffffff0401122005000060620100103f7ffdfbffdffff7ffbffffffffffffbbbbf5afffffffff6fa
  | 5, 3 => 0x109226effd000fcfce512ff61fffffffffffffffffffffffffffffffffffffffffffffffffffedd7fffffef554b2d702b0fffffff7777eb5ffffffffedf5f9f9efcfcef7b1124954aa83bfffffffffffffffffffffffffffffffffff9cfffffffffffc
  | 5, 4 => 0xffffffffffffffffffffffffefbfeeddffafff512895caac3fff6ebffffff7bffffffebfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd67fc9bbff4ffbf3f3bf5bfdffffffffffffffffffffffffff
  | 5, 5 => 0xfffffffffffffee965ef5771e93fe055ff07fde1f81f8cfcbd6ffcabffe6ffbebf17f19f97ffffd7fffffff7fffffff7fffffc987ffae7deffebaffaffff7d7dffffffd6bfffffb7fffeb93935e1e19ce543a83c9de167ffffffffffffffffffffffff
  | 5, 6 => 0xffffff7777eb5eebefef7e575ffffffffffffffffebffeffbfffffffffffffffffffffffffff7f7ffffffdeffffffdffffe7dff76effd7fff8fc4fe77e5feda55fffffe31fffffe75fff3ffffffffffffffffffffffffc14144cccd40019e388840d40
  | 5, 7 => 0xffff77fffd7fffffdefffffffb7ff5fffff7fdf5fcbf8cfcbf6ffebffffeffaaa596b11587fff6ebebc339cfff5d7fffcfcfffffffffffffffffffffffffdbffaf5ffcfff412c15caac3ffdf5dffbb5fffb8e3bbdfddff2726bc3c339ca255571bf8bc
  | 5, 8 => 0x8080878786000008200005001ffffffffffffffffffffffffd93915a1e11ce553a2bcdfe5e7fffffffffffff75f7f7bfbbffffffffffffffffffffffffffffffffffffffffffffffffffff3f3df9f9def777efbefff7f494043ffd70007ff5d28d7ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 712 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 712 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 712 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 712 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 2
  | 6 => 100
  | 7 => 601
  | 8 => 393
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa132d8640ebafbcf
  | 6, 0 => 0xb9187551b82c8f8bb37ba437b036438bae9645edabfea885aad1db38aa733192a93b089ba8f6f390a3db27079dc38ea29aa7fc97973f0eba91c41ad08a8d7b978033ecc07cf5439179868e4e79758934794b58b6788fdf3874861e4673980700715719e3715454586b9b492b6682df9565f606df644097ae5cb52d155a9ac61c56dbad7055f1f0d7555d4c1f528a17924ac4ddb04ac218254aa46c2046dec34a425148363d9ae2713afd39fb378053da34f46af7343ff04e3388d8142e7857562c29ce802afb2aa82999f7d3297d09ae28d42da221bc6efc1c8bfb3f12d9c2210f1cb7330e9fff400e11a5d50cf95e9b0723746a04c732250250307d00df15f5
  | 6, 1 => 0xfe80fb11fe7e3586fe1534b5fe1325c0fa9d3f33f9b2cffef521850bf075c9a1e8016308e6950ef5e6921623e5033277e2747bfee179280fdebecbbedd78f177d788b847d448a01cd40b0300d3aa2fe6d35e0176d3409593d1c69a1fcd958820cd92c295cc600834cc22ef93ca74b962c6960889c5143fbfc13395f0bfb99a7cbc49cdf3bc122ef0bb179177b91b3adc
  | 7, 0 => 0x190c087619011df91883f6f61838238b17f7ded317d2649717115e69161db57d15e7beba1565edc3148bcc921399e5af12373fbc12344f2212244500122108601195832f1192bda41184775f111afa521100ace410e585b11019c3b41002ae950fba4e5f0f6b8a3d0cbe7aec0c51f0e90c24ca510c2204c60c1e96be0ba0536c0b9cd77b0b9916730b20270b0aaacedd0aa809520a6f5a300a04f8520975d7d2091783d6080ed28007c4f17b068504fc06702c4b064302cb0630f1ee0625404d061b55f7060a6a3f05809f57053fd13904c274a204bc78390409a9b2031afe6102d6b59702451e7e0217769f01c0a2e700e3454100ddacaa00ab292d002bd691
  | 7, 1 => 0x30a6a31f305488602ff1a14d2fa1bc442f4f3ae72e44bd4a2db8c1c32d8fa4172d65b05f2d62ead42d2626e52cf96dc72c6796e52c5edd722bc6852c2bb7946e2ba14e5f2b4011342aeab0122aafe87f29ad3a9428dfbbe028b5cf0b279a935827531fb92699e792267858ab266ee026265d76572650a4c826279be2260f2fa52592bbe8254d36b023bcf2c123981680231151c2220049b521b596db21833ea120e5525020dc0ae720d7c66920cdd00120bf63c9208cecac2086e9f02014f6c61f370ef21efc37611ef971d61ec5cdd51dd37b561d5ce7251ceb37d71cbc460c1bf5e1041ae869901abfa9ea19f6988819cc54171931313f1923326719230430
  | 7, 2 => 0x53e2c52953c2497f53ba0d8352bede435105728150d1a3e0507eb23f5048b8cf4ff74e764e6f646e4deb8f024ddd2f934bb054c54b49022a4982a83a496f69e748e27d6447a4f8a1458e7394458bae09458405e84552fee7452fd3f844e89d09449cab7f44199053421dfd19420439e541c9edef407c88213f3526313f22e9563e29e5f33e16d9033d7fd1de3d79f0be3caadeff3c9cdd8f3c5a87423c1464d73bdd40a63abf5c353a841f123a7904663a6460413a5a8dcf3a3aec3a39b588833945fdac37e3d60a37230fee36fff84635ab76f5341521d833a2557d335a973e32f2976932efd1de32b0d2f1327e91ab3272b14031837dcb30e893b330c0c03f
  | 7, 3 => 0x6f9f9a0a6f6e1e206f63ad416dd75a706da735336d9071996cf6ca2c6cf2dada6caaddd26c15e9156bdbbe3f6ba464f66b181bb969da8a6469cebe9e68f762776889e073685f1858679e9220679d2e7c65cee4de65a07173659035e7655ad61764e4a61b64b2fce3647e4f7463e0daa3639973c262ccf2c462c373396213a720617e618d610b409960b1a4a15ff803c85fe8db155fd8f5d75f58cc9f5f57bf115e21f32a5e1458e55dfc1d035d2738d75cc839fb5cc82cfa5ca815a85c35b7855c09abb45b4e31865af582115a659f5159b50b98588dd5fc585f81d5581f726857896fd055e5f96d556324d5548979ee5476faa35406d71e53fe502253f4d428
  | 7, 4 => 0x8861bad68850a22587e64047876543ae8698f625868e905286798d9d85eba8d185d32e13857a9b808576cc738549693684f56da284f1a8d8846045eb840eb8c683b3d1098395fa1282af60f18196be4080685adb7fcc1aaf7efd350a7e36f1407e09bf007e0913087de662fe7ddf8e827d89fc987d6d98b07d58310d7c6f5e147b8cc1427b35cfc17b2df68d7a12c5ce79cee84b79a807f87966c62c7929a614790c87ae78a6ad70782b518077951792778082467640231675ec5f0975d6697375d65ac475ae762f754a76b3746f70fc744b2fc6734e1a33731dec597318b350726aa55e725cb8017205036b719899b970c409cc709007b3705cbe757059f8ea
  | 7, 5 => 0xa1e27e3aa1cce1d1a1ca1c46a13bc272a11191f49f9aa2089f473ef19f1a8dee9ee8402f9edafe179eb04ee49e9673539e57715f9df5cf459dbfc3e49d1ccf2c9c542b6c9bdba5659bc7547d9b1fd6049adba87f9a8f70539a5a1d339a3a2cdd9a1f04419946d62698a1d40c97acbdb197047a5c96c92414969f2afe9631d63d95c5ea9c9592daf693e0da4193dbff4a93cfc4f89303171f90faa97290c31ddf90b432ed9058f42f8faa386b8f7a7b728eef412e8eac1c1c8e70a8f48e1b17ed8e112fb38deb1aab8dbee48b8d6196138cf059758cd57b3f8b7973b78b313f378b2c5d868aefea2b8a6c67b389a8159289602e0788d0d839888c16d288895147
  | 7, 6 => 0xc1816788c16ce0f6c1609695c0ad0e6bc03691f8bfd91259be59c74bbe31eb63be1065d6bdb64b1ebd816734bd49aed6bd18fb95bc4588b9bbec0b8abbacd4a2bb3418a8bb33d263ba7e2584b98de3f4b9375b9fb9012b50b8c50f40b8853853b7a1f54db7a087e6b78e6097b777c4cfb7599c14b634cf56b5f8e53db5c10d88b5a4d64fb28eac9cb2846bcbb2547671b1c24a7fb1bad7c1b17413f6b1714e6bb14d27d4b123c7cdb076beafb044a1abaf31cc0faf2f0684af18598aaf12edf9aea20834ae500f21ad87244fab8d39dcab825a3bab658904ab3a1dbdaafa63baa9b9bcbfa890d603a86f5cd3a78d6583a6971700a5131d6fa4bc5e18a408e3d7
  | 7, 7 => 0xde745541de6f68a2de2863bfddd94bbddd143a1cdc9f5b07dc53bb0bdc1e7956db57c61adb4e918ddb2c0f0edb126aabdaf427ebdaeafa2fda7cd10ada706628d9c529f5d9bea2ced9a827dbd92f797bd8c49050d8c02ba6d8bcdf0bd739dc77d72631afd70629ebd6cee20ad61d082dd6037abbd600ba5dd4faffb6d3bef083d120e6c4cf1008b0ce2a00c4ce229952cded8847cdb430fbcd679067cd3d5fe9cd221a8cccf611f9ccf0e0fbcca371dacba16045cb9c7c50c9544dabc88e6ccdc85d960dc7e3b267c639282cc62dc337c490a242c463f80ac439c78cc4308c9bc3e8b2adc36bd8f8c3569fdbc3455f8dc3418c63c25b691bc24e5a2fc1fad848
  | 7, 8 => 0xf78849f3f6819ca5f658fba4f55246cef477ebd1f473714bf4216b0bf3e928d1f3d18757f3cf99bdf3b14701f3709640f3412ecff3034888f2eaf353f287ca2ff279cc43f270447af264f621f22ac0b5f1ee5b8bf1558e16f0efa983f0b3b958f0a4b23ff09c7637ef728f91eefdf988eec995ddee9f484bee936416ee5c41c7ee587d50edb5ee6ded543e1aeb5b6847ea43a18aea27aeb4ea03d252ea010cc7e9615dc4e8d49d57e888e5d8e7aefbcee7889a4fe69c1567e603d098e5ba54d6e3818e94e36622a8e353018ae2e25028e29823c2e13c4d92e123dac1e0943642e045310adff2c8c9dfdf8bdfdfc005fcdfa25f33df9f142bdf752a01debad3e1
  | 7, 9 => 0xffd52eb8ff76e918ff27f417feff169ffe3a0db3fe2600bafdd7a6affcef2995fc86c718fbfa40a1fbc1fe0ffbb3eaeffb97cd91fb7b65c8faa3dbfefa0eb0fff9d7a988f9b23920f9ac929ff94729aef8aa079bf87c35dcf8534844f8458c3cf7cd2e3a
  | 8, 0 => 0x2e5ad0f42dbc729b2d8692982b745f432b6edaf12b44983c2aa02e0c29d9da5e298a64c92946da2728ca801e28c7ba93281f54352592bbe824ebbc0223c8f7f122a83ace227957f721bca9591f233dd11ec5cdd51dedaf2f1d29cf891c4397801b23c1681aea0a4d1a512f1a194af0fa17beeb92165c071915ecdf7b15d59321143b447a13753dcd134c04e312859ef011f2fca41133706110fb98ac0f1efb710ebf39420e5d0d590e5a47ce0e0815b50dd52f760ce9471e0c51f0e90bb5404509d68ccf08132e7707db97c805dedabf0542e9eb053879fc04c063540449746d03b7b6530373a729034fb32f0149a9e500e490f200e34df100274461000825aa
  | 8, 1 => 0x56f6dacc563eb45255eec6f453064a7252d9dbb3526dcb4f5169f3c250cbe84550a5f51e4f47666b4d8b8bdc4d654bd94d625a1e4c976bcf4b68370a4a46c8134999d4f8475dbbe84745eed14719203d462e36a1455186bb4518904744fac76444bce07c44474d2343007ac441063c8740fbaa5140c7e70740656172404f1c0b3ff68f7c3ef803273ebff62d3e95daab3dd234a33d5b38783d421e443d156d413cecc7523c82caf53ad1ad2e3a5d6d8d3958a0f3394f0793392c4c5d38e13390378e462f375cae673674907336703f89360b263135758c3a353ad8eb3539ee0d34f24128346df122343d60ba32f7a62631caa44b315793512fd2b83c2eaf1240
  | 8, 2 => 0x77666fac775fe21d762e800a76104223758352767506df3b748f851c7432ac4a73ce2ab673c806ee723112c270abdb206ffb47d66ffad12e6fe334a96fdeeb236dc9ac696d9049156ce1db266be59fe46bdfc9916ab65cf36a865dcd6992b6f7698745fb696c7d4d687be4eb686b79bd67fd978d67d1ec95679d2e7c6673a3f3661c891c65a9e55465a071736589e6d0657e3cb1653f8376650d018564fe0ced640b0b2163e0daa362c0d36d628e8b8f615fcb716119ebcc60e283725faa0f485f0070025ecd2f0b5dfdfb1f5d9313835c83f2055c5a729c5c4f4d0e5c0969285abc8ed05ab1743c5aa50f2359ae262458d9d417586cdc5d57897d1857273c37
  | 8, 3 => 0x9eb37de09eb0b8559e7fde839e6b37349e57715f9d7dd3be9d1ccf2c9be8037b9b53d3019af4a6149a6fb1559a24df759a1f044199b0d3c299a889eb980b9786973e1753971576b396d0746a95f6170295cf9faa95beaa369575775e93676f2d92e93b1e92962d029222e7708feaa4688f07ff298e70a8f48e6174548c564a1f8bd5dd3d8bbd1c568a80765f890870db87d44ae686df1b5f86ca8c4985e9baae85618e778552cf1785096e75848e7339847d64f584515c6282d244e08245fc6c81a96b4a7e66cd0b7df89e587d7af2fe7c5cd0ed7b9511f57b560a617b4906297b42f7367a73dcc5796de2c779413ee2781b5a2d77f911f877eaa22877e7dc9d
  | 8, 4 => 0xc666052ec3c94e1ec397e1d1c3951c46c319c056c28895cfc2838668c1c2c016bf932072bf203be4bf043721beaa9bedbe46a967bd29a123bc493651bbec2fc5bb73ec4ebb4b2d4bbaf6b536bac7e909ba6412eaba304ae5b94a71c2b91526ddb8d96746b8c5c946b7304f88b6b87180b5f3d32ab359fd8cb2fefee4b2f317fab1c03c6db12b8a76b0ba412eb07988ffafa9f389aec60e88ae13f666adeac070adb40031ad8c860fad2b887fac905a35ab8343f3ab2c30bbaae93829aae6729ea9dcb0daa873edcca7b6a8d1a787170ba6c36e48a58c2264a54897d8a5131d6fa503ab16a4df6420a4bc5e18a31aba40a2c21178a2b5914ca02f27be9f665d63
  | 8, 5 => 0xf9305a69f6ba45b7f65a6128f6288c93f5fca222f589f083f4d53b27f4062968f3b5d1abf27bd459f1b3c92ff110d2ecf0cb414af08bbb4af023cf4bef56e089eb937f53eb5d2db6ea6b2033ea52f08fe9c11186e98d012ee90c618ae5ccdce0e5ca1755e5b9d19ce5b3348ae48b24f7e39c45fae3693597e1daa23be1b418c1e04b7191e02ff8c6dfdc66f4df14aed6def13f23dcdb46dbdccf8335dcae7700da3e4308da3bba91d9ce1a0cd8a178c2d8a058a1d85ec19bd6d9413cd3360f72d2ef3c3dd12c9509d0cad57cd0a58c92d0a04b2cd037d80ccf539ec1ce88a557ccaea0ebcad798a1c9eba3e0c9544dabc8d4d1d4c88e04d1c78ef939c6961c3b
  | 8, 6 => 0xff42f187ff27f417fdcbb131fc481500fbb07c3ffb8c9ad2fb7f6cb6fa551912fa15893b
  | 9, 0 => 0xfbb07c3fac905a359222e7706992b6f7475dbbe82eaf1240227957f7
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x388c0990601c4604c8300
  | 6, 0 => 0x21882100000841008000000218204000010c1020022886100001044508000086200400000010c10200000860810010443080000802184000000040101000008608100000100404000000000200431042000000002080801044308000000000002000010c10200000200808010c400800008222840000610812000021880100000001004040000000002004510c2000000000000801813208000000000002000010c102
  | 6, 1 => 0x2288210000100430800000000000200000000010020086100000004304080000000002006108120000000020808000010040400862004000000004101e230264180001813208000000218204000010c1020000002080801004308000000218204004310020000218801000018420480000000000020000000001002188a100001044508000042080400004110c20000000200808010c41080000000082020000040101
  | 6, 2 => 0x20886100000004304080000218204000000000100218821000010c4008000000000002000010c102002088610000000430408008620040000604c82000000086081000004304080082218400002104020000000000008018420480000c2102400004510c200002088a10000000010404008620040000431042000020086100000004304080082218400004110c2000000020080800841008000000008202004510c200
  | 6, 3 => 0x228861000011441080000000082020021040200
  | 7, 0 => 0x1000000000080000000004000010c10000000820800000000000400000000020000000000000000000100000410400000000000400000021000000003080000002104000000228200000000000100000200808000000000800000802000000104100000000508000000000008000022820000001001000000000000800000000000000024200000000000100000030800000000000800000000000000000002
  | 7, 1 => 0x308000000000004000022820000000000020000020080800004304080000200200000000000100000000008000043040000002002000000000000000000708000000000008000000000000000000020022886100001144108000000200200004010c2000000000000800002044000000228200000000000200000840800000020440000000000040000000000000008608000000410400000002c2000000000002
  | 7, 2 => 0x8400000010220000000000020000007080000000000080000000002000010c100000000000100000254400000000000000000000020000020080000000000000000000002000001610000000000010000043040000002082000000000000000000000100000000008000001420000000000010000007080000000000040000000002000000000100000000008000000000000002182000000000001
  | 7, 3 => 0x860810000043040800000000040000108100000000000080000000000000000000400000000010000086080000004104000000000004004310420000000000010000000000400802184000000000002000000000080000430408000000000000000000010000080080000004304080000208200000000410100000000010000000000000000000020000000001000000b0800000010040000000802000000000002
  | 7, 4 => 0x1000000384000000000004000000000200000000010000003840000000000040000006100000000000080000000000000000000200000401000000086081000003204000000000002000000000200000000008010c4008000000000004000000000200000000000000001840000000000020000000000000008608000000410400000002c200000000000200000000010000040040000000242000000114100
  | 7, 5 => 0x8010c4108000000000002000000000100000000010000042040000001022000000108100000000000100000100400000000000200000000020000000000800000000040000004200000011410000000200800010c41080000002182000000104100000000000080000000004000000000000000000010000000001001004308000000000004000000000000000000010000000000400000000020000000002
  | 7, 6 => 0x100000100400000000000200431042000000005080000000000000000000004000000e100000000000080000320400000010820000000000020020086100000000484000000000002000000000200000030800000004840000000802020000000001000000000100000000008000000000200000000010000080080000000484000000108200000000000200000000008000043040000000000020000000002
  | 7, 7 => 0x9080000002544000000000004000010c10200000000010000000000800000000040000000001000008008000000000000000000000000001141000000000000000001004040000000002000010810000000000010000000000400000000000000000000000000000100000000000000010820000000000000000007080000000000080000000000000000000000000820800000000000800000042000000000000
  | 7, 8 => 0x4a88000000000000000000000400000951000000000000800000000040000208200000000a10000000000008010c4108000000218204000010c10200000070800000000000400002182000000000000000000000080000058400000000c20000000000010000000000800000000040000000000000000e10000000010800000000000400c2102400000000000000000000010000000000400002182000000104100
  | 7, 9 => 0x420800000000000400000000020000000001000000000080000028400000000000200001001000000000001000000000040000228200004010c20000000000008000001840000000000040000040101000000000080000048400000000c2000000040100000000000000000210400008021840000000000000000020080000000484000000218204000004010000000200808000000000800001902000000000002
  | 7, 10 => 0x100000400400000000000000000000010000000000800000000040000024200000000000200302641000000000000400000000040000040101000000b080000000000080000000000000008110000000000008000000000000000000040000000002000000000000000000008000000000400000000010000084080000001004000000000004000000000200000000000000002840000002182000000104100
  | 7, 11 => 0x10800000043040000002082000000002100000000108000000000008000000000200000000010000000001000000000040000000000000001610000000000000000000000400000000020000000000000000b0800000000000000000000000000000001002188210000000000008000000000200000000020000000000000000000040000000004000000000200000860800000032040000000000000000012100
  | 7, 12 => 0x8000041040000000802020000000002000000000080000000008000021820000001041000000000001000000000040000000004000000000100000860800000041040000002002000000000002000008a0800000000000400000000020000000001000008408000000000008000021820400000021000000000000800000000080000080200004010c20000000820800000000000000000000000000040100
  | 7, 13 => 0x1000000000000000014200000000000000000000010000000000400002102000000000002000000508000000000008000000c200000004010000000000000000045040000000000040000000002000000000080000100404000001c20000000000020000000000800004004000000190200000010c1020000005080000000000080000000002000000a10000000000010000020440000000000020000000001
  | 7, 14 => 0x200808000000000000002102000000100100000000000080000000008000002c20000000161000000000001000000000080000080200000000000100000010800000032040000000000000000000001000008608100000400400000000420000000000020000000000800004004000000200200000010c10200000000008010c41080000000000000000084100000000b080000000000000000000002004010c200
  | 7, 15 => 0x100000000000000000c2000043104200000002008080000028400000000000200000000020000000000800000000080000000000000000000200000000010000000000800001082000000000001000000b080000000000040000200200000001210000000000008000001840000000000040000000001000000b08000000000008000000000200000000010000000000800000000040000000004000000e100
  | 7, 16 => 0x80000000004000010820000000000020000000001000004004000000218200000010410000000800800000000000000000000040000000001000008a080000000000040000000002000000000000000050800000003840000000802000000000000000008608100000000008000001c20000000000020000086080000000084000000000002000001210000000030800000000000800000000040000000002
  | 7, 17 => 0x108201000000000000000000142000000000001000000000100000000008000000000200000021000021882100000000000080000080200000000000000000640800000000000800000802000000000000000000308000000048400000002c2000000000001000000000080000000000000000000400000000010000000000800000000040000000002000000000000000800800000000000400002182000000002100
  | 7, 18 => 0x121000000064080000000000000000000002000010c102000008208000000000000000000000400000000000000000000000001004000000000000000000000200000000000000010040400001902000000000000000000000000000430408000002c200000000000100000860800000000000400000000020000016100
  | 8, 0 => 0x9080000000000080000000004000000000100000000000000000000400000000020000000002000000000000000430400000020820000000000000000000001000004004000000000000000000000000000000000000000000000000000000000000000000000000080000000008000000000000000000000000000000000000000080000000000000004010000000000000000000000800000142000000000000
  | 8, 1 => 0x8000000000400000000000000000000800000000000000080200000004010000000000010000000000000002182000000104100000000000100000000000000000000400000000010000000000000000000000000000000000000000100000000000000000000000000000020000000000000000000000000000008000012a2000000000001000000708000000000000000002c2000000000002
  | 8, 2 => 0x80000208200000000000000000000000000000000000000000020000000001000000000080000000000000000000400000000000000000000800000000000000000002000000210000000000008000000000800000000000000012100000000b08000000000008000000000400000000000000000000000000000000000000002000000000000000000008000000000400000000020000000000
  | 8, 3 => 0x400000000020000000000800000000040000000000000000000000000000010000002840000000000000000000001000000000080000038400000000c20000001081000000000001000000000000000000000000000000000000000008000000000000000000040000000000000000000100000100400000000000000000000020000000000000000000080000000002000000e100
  | 8, 4 => 0x8000000000400000000000000000001000000000080000000004000002c2000000000000000000000000000000000000000000400000000020000000000800000000000000000004000000210000000090800000000000400000000020000000002000008a08000000000004000000000000001001000000007080000000000040000000002000000000000000000008000000000800001902000000000000
  | 8, 5 => 0x40000000004000000a10000000000010000000000400000000040000000000000000000100000000000000000c20000000000010000000000800000000080000000000000000000000000000000000000000000000000020000000000000000108000000000004000000000000000000000000000000000000000040000000004000000000000000000000000000000400000000000000000002
  | 8, 6 => 0xb080000000000080000000002000000000000000000008000000000000000000040000000000000000000080000000008000000000000000021000000000001000000000080000200200000000a10000000000008000001840000000000040000000000000000000080000000008000000000200000000010000000001000000000000000024200000008410000000000000000000000400002182000000104100
  | 8, 7 => 0x86080000004104000000000002000000000000000000000000004840000000000000000000000000000000100000028400000000000200000000000000000000000000000040000000000000001610000000000008000001840000000000040000000001000000000100000000004000000000200000401000000000000000004304000000000000000000000000000800800000000000000000000040000000002
  | 8, 8 => 0x100000000000000002c200000000000000000408800000000000800000000000000000001000000000080000000008000000000400000000000000000000800000000080000218200000010410000000070800000000000000002002000000000000000000108000000000008000000000200000000000000000000000000000000000000000000000000200000000000000000000400000000020000000000
  | 8, 9 => 0x20080000000000000000218200000010410000000000010000000000000000000040000000000000000000080000000008000000000000000000020000000000800000284000000000000000000000100000000008000000000000000000020000000001000000000000000100400000000c20000000000010000000000000000000080000000000000000000000000000000000000000400000000000000000002
  | 8, 10 => 0x10000000000400000000020000040100000000000100000038400000000000400000000010000000000000000000040000000004000000000200000050800000000000000000042000000000000000000b080000000000000000000002000000e100000000000000000400400000000420000000000010000000000000000000080000200200000000000000000000010000004840000000000000000000002
  | 8, 11 => 0x8000000000400000000020000000002000000000000000038400000000000400000000020000000001000004004000000000000000000000200000000000000000000800000000040000012100000000000080000000000000000000400000000000000001080000000000040000000002000010c10000000820800000002840000000000020000000000000000000080000000000000000c2000000000001
  | 8, 12 => 0x1000000000000000018400000000c200000000000000000090800000005840000000000020000000001
  | 9, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 1 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 74 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 74 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_688 : ∀ i, 688 ≤ i → i < 703 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 688 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 703 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))) (range_split (range_split z6_608 (range_split z6_624 z6_640)) (range_split z6_656 (range_split z6_672 z6_688))))))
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
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2209 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 2208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2209 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384))) (range_split (range_split (range_split z7_400 z7_416) (range_split z7_432 z7_448)) (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528)))))) (range_split (range_split (range_split (range_split (range_split z7_544 z7_560) (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656))) (range_split (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720)) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))))) (range_split (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 z7_864)) (range_split (range_split z7_880 z7_896) (range_split z7_912 (range_split z7_928 z7_944)))) (range_split (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 z7_1152)) (range_split (range_split z7_1168 z7_1184) (range_split z7_1200 z7_1216))) (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360))))) (range_split (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 z7_1424)) (range_split (range_split z7_1440 z7_1456) (range_split z7_1472 (range_split z7_1488 z7_1504)))) (range_split (range_split (range_split z7_1520 z7_1536) (range_split z7_1552 z7_1568)) (range_split (range_split z7_1584 z7_1600) (range_split z7_1616 (range_split z7_1632 z7_1648)))))) (range_split (range_split (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 (range_split z7_1904 z7_1920))))) (range_split (range_split (range_split (range_split z7_1936 z7_1952) (range_split z7_1968 z7_1984)) (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064)))) (range_split (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 z7_2128)) (range_split (range_split z7_2144 z7_2160) (range_split z7_2176 (range_split z7_2192 z7_2208))))))))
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
private theorem z8_544 : ∀ i, 544 ≤ i → i < 560 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_560 : ∀ i, 560 ≤ i → i < 576 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_576 : ∀ i, 576 ≤ i → i < 592 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_592 : ∀ i, 592 ≤ i → i < 608 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_608 : ∀ i, 608 ≤ i → i < 624 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_624 : ∀ i, 624 ≤ i → i < 640 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_640 : ∀ i, 640 ≤ i → i < 656 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_656 : ∀ i, 656 ≤ i → i < 672 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_672 : ∀ i, 672 ≤ i → i < 688 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_688 : ∀ i, 688 ≤ i → i < 704 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_704 : ∀ i, 704 ≤ i → i < 720 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_720 : ∀ i, 720 ≤ i → i < 736 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_736 : ∀ i, 736 ≤ i → i < 752 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_752 : ∀ i, 752 ≤ i → i < 768 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_768 : ∀ i, 768 ≤ i → i < 784 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_784 : ∀ i, 784 ≤ i → i < 800 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_800 : ∀ i, 800 ≤ i → i < 816 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_816 : ∀ i, 816 ≤ i → i < 832 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_832 : ∀ i, 832 ≤ i → i < 848 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1085 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 1072 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1085 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384))) (range_split (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)) (range_split (range_split z8_464 z8_480) (range_split z8_496 (range_split z8_512 z8_528)))))) (range_split (range_split (range_split (range_split (range_split z8_544 z8_560) (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656))) (range_split (range_split (range_split z8_672 z8_688) (range_split z8_704 z8_720)) (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800))))) (range_split (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 z8_864)) (range_split (range_split z8_880 z8_896) (range_split z8_912 z8_928))) (range_split (range_split (range_split z8_944 z8_960) (range_split z8_976 z8_992)) (range_split (range_split z8_1008 z8_1024) (range_split z8_1040 (range_split z8_1056 z8_1072)))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282215510969271929777863565103857664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101444__k11_aux

theorem PEqualNP.Outside.V_meta_101444__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282215510969271929777863565103857664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282215510969271929777863565103857664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101444__k11_aux.upper, PEqualNP.Outside.V_meta_101444__k11_aux.lower⟩
