import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101428__k11_aux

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

def dom_112 : Nat := 0x10001000100010001000100010001
def goal_112 : Nat := 0xffffffffffff0000ffff000000000000ffffffffffff0000ffff000000000000
def roots_112 : List Nat := [xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_106 : Nat := 0x505000005050000050500000505
def goal_106 : Nat := 0xffffffffff00ff00cc00cc0000000000ffffffffff00ff00cc00cc0000000000
def roots_106 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffffffff00ffff000000000000ffffffffffffff00ffff000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xeca0eca0c000c000eca0eca0c000c000eca0eca0c000c000eca0eca0c000c000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffff00ff00cc00cc00c000c000ffffffffff00ff00cc00cc00c000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffffff0000ffffa0a000000000ffffffffffff0000ffffa0a000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffffffffffff00ffffcc0000000000ffffffffffffff00ffffcc0000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffffeca0c000c000ffffeca0c000c000ffffeca0c000c000ffffeca0c000c000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xffffffffff00ff00eca0eca0c000c000ffffffffff00ff00eca0eca0c000c000
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffffff00ffffa0a000000000ffffffffffffff00ffffa0a000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffff00ffffcc00c000c000ffffffffffffff00ffffcc00c000c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffff00ffffeca0c000c000ffffffffffffff00ffffeca0c000c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_112
def pairsG : List (Nat × Nat) := [(16, 48), (16, 80), (32, 48), (32, 96), (64, 80), (64, 96)]
def r1sG : List Nat := [16, 16, 32, 32, 64, 64]
def r2sG : List Nat := [48, 80, 48, 96, 80, 96]
def mpG : Nat := 0x3f
def pool6G : List Nat := [35254171619376]
def xsM : List Nat := roots_112.map (· &&& dom_112)
def goalM : Nat := goal_112 &&& dom_112
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xca5d4b37
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4000400000000000400040000000200000002000000020000000200010001000100010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 113 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc0f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d5fa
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_112 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_112 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_112 == dom_112) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_112 goalM u ys) : RunD dom_112 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_112 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_112 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_112 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_112 roots_112 goal_112 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_112 goal_112 := by
    have h0 : isConstB dom_112 goal_112 = false := by decide +kernel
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

end S_112

theorem low_112 : Lower dom_112 roots_112 goal_112 4 := S_112.noCircuit

namespace S_106
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (32, 96), (34, 42), (34, 98), (40, 42), (40, 104), (64, 72), (64, 96), (66, 74), (66, 98)]
def r1sG : List Nat := [8, 10, 10, 32, 34, 34, 40, 40, 64, 64, 66, 66]
def r2sG : List Nat := [72, 42, 74, 96, 42, 98, 42, 104, 72, 96, 74, 98]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72611290308680, 72713966864480]
def xsM : List Nat := roots_106.map (· &&& dom_106)
def goalM : Nat := goal_106 &&& dom_106
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x52bf0afa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0000000000000a0a0000000140000001400000014000000140202000002020000020200000202505000005050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 107 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_106 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_106 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_106 == dom_106) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_106 goalM u ys) : RunD dom_106 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_106 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_106 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_106 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_106 roots_106 goal_106 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_106 goal_106 := by
    have h0 : isConstB dom_106 goal_106 = false := by decide +kernel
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

end S_106

theorem low_106 : Lower dom_106 roots_106 goal_106 5 := S_106.noCircuit

theorem low_120 : Lower dom_120 roots_120 goal_120 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1000100010001000100010001000100, 64, 72)] (by decide +kernel) (by decide +kernel) low_112

namespace S_47
def pairsG : List (Nat × Nat) := [(5, 37), (6, 14), (7, 15), (7, 39), (10, 14), (10, 42), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (33, 37), (34, 42), (35, 39), (35, 43), (36, 37), (38, 39), (38, 46), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46)]
def r1sG : List Nat := [5, 6, 7, 7, 10, 10, 11, 11, 12, 13, 13, 33, 34, 35, 35, 36, 38, 38, 40, 41, 41, 44, 44]
def r2sG : List Nat := [37, 14, 15, 39, 14, 42, 15, 43, 14, 15, 45, 37, 42, 39, 43, 37, 39, 46, 42, 43, 45, 45, 46]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [12125282641166, 38530271481386, 14341586429198]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xca65efb4
  | 5, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff00cccc0000ccccffff00000000f0f00000f0f0cc000000cc00aaaa0000aaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3aa05
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e03f80370fefff0018e1c3c00078186ecd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3f2bfb4f73fefff953cebd7e729fb39eecd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 6 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 6 := S_47.noCircuit

theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050000050500000505000005050, 10, 14)] (by decide +kernel) (by decide +kernel) low_106

theorem low_117 : Lower dom_117 roots_117 goal_117 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x220022002200220022002200220022, 36, 37), (0x300030003000300030003000300030, 33, 37)] (by decide +kernel) (by decide +kernel) low_112

namespace S_122
def pairsG : List (Nat × Nat) := [(8, 72), (10, 42), (10, 74), (16, 48), (16, 80), (18, 50), (18, 82), (24, 56), (24, 88), (26, 58), (26, 90), (32, 48), (32, 96), (34, 42), (34, 50), (34, 98), (40, 42), (40, 56), (40, 104), (64, 72), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98)]
def r1sG : List Nat := [8, 10, 10, 16, 16, 18, 18, 24, 24, 26, 26, 32, 32, 34, 34, 34, 40, 40, 40, 64, 64, 64, 66, 66, 66]
def r2sG : List Nat := [72, 42, 74, 48, 80, 50, 82, 56, 88, 58, 90, 48, 96, 42, 50, 98, 42, 56, 104, 72, 80, 96, 74, 82, 98]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [37461818363952, 72680009785416, 72680112402512, 44084658065968, 37496178100266, 72740139327560, 72714237259872]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 3
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x95745bd494313c4030d05350
  | 6, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000000000a0a0a0a00000000000000014141414141414160202020202020202020202020202025050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014028282828282828282020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xd5e1746aac6885
  | 6, 0, 0 => 0x46a85
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc03ff81fffff81cccc07f8000003fc01c1e1ff1cccdf80000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c02aa80daaab83cccd27faaa4927fc13c9e1ffbeeeffc9555
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x346a7805
  | 5, 0 => 0xfdd9de2ff849aa5689219d187b72b6706778345753eefe433175902124ac2c94
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x5a94
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 7 := S_122.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 32, 48)] (by decide +kernel) (by decide +kernel) low_47

namespace S_111
def pairsG : List (Nat × Nat) := [(5, 37), (6, 14), (7, 15), (7, 39), (8, 72), (9, 73), (10, 14), (10, 42), (10, 74), (11, 15), (11, 43), (11, 75), (12, 14), (12, 76), (13, 15), (13, 45), (13, 77), (32, 96), (33, 37), (33, 97), (34, 42), (34, 98), (35, 39), (35, 43), (35, 99), (36, 37), (36, 100), (38, 39), (38, 46), (38, 102), (40, 42), (40, 104), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (44, 108), (64, 72), (64, 96), (65, 73), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 76), (68, 100), (69, 77), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 32, 33, 33, 34, 34, 35, 35, 35, 36, 36, 38, 38, 38, 40, 40, 41, 41, 41, 44, 44, 44, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 69, 69, 70, 70, 71, 71]
def r2sG : List Nat := [37, 14, 15, 39, 72, 73, 14, 42, 74, 15, 43, 75, 14, 76, 15, 45, 77, 96, 37, 97, 42, 98, 39, 43, 99, 37, 100, 39, 46, 102, 42, 104, 43, 45, 105, 45, 46, 108, 72, 96, 73, 97, 74, 98, 75, 99, 76, 100, 77, 101, 78, 102, 79, 103]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [14341586429198, 12400160563272, 45385106737248, 77155382550856, 14599232315464]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb1606fc26bd497415857605d2c92a790
  | 7, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff000000ff000000ff000000ff00cc000000cc000000cc000000cc00ffff000000000000ffff00000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaa00ff000000ff000000ff000000ffffff0000ffff0000000000000000
  | 0, 1 => 0x333300003333000033330000333300000000ffff000000000000ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x5742906743280657462065432106
  | 7, 0, 0 => 0x5743206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 112 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0007ffc00000000000fc00000fffff80003fc0383e01f00ff0f000e7c03f3b3330701cdce2dffff00fff8003ffffc000000000
  | 0, 1 => 0xf0fff183fc0c7fffc00001ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5555ff4247ffd94141150905fc6aaaafffffa1227fc03a3e45f24ff0f045e7c17f3b3330f0bcdce2daaaa00bdb80027fffe4a52b2930
  | 0, 1 => 0xf0fba183e80c55554000017b76
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 6 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xc522ccacb0028674a3f1d6579fe18c578166842f7f2c8056722ec8545aa6019c1a971b4c
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x14502
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 2 => checkCutEntry dom_106 roots_106 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_111 goalM u ys) : RunD dom_111 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_111 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
  scr dom_111 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_111 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_111 roots_111 goal_111 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_111 goal_111 := by
    have h0 : isConstB dom_111 goal_111 = false := by decide +kernel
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

end S_111

theorem low_111 : Lower dom_111 roots_111 goal_111 8 := S_111.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 36, 37), (0x30303030303030303030303030303030, 33, 37)] (by decide +kernel) (by decide +kernel) low_120

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 14), (8, 72), (10, 14), (10, 42), (10, 74), (12, 14), (12, 76), (16, 48), (16, 80), (18, 50), (18, 82), (20, 52), (20, 84), (22, 30), (22, 54), (22, 86), (24, 56), (24, 88), (26, 30), (26, 58), (26, 90), (28, 30), (28, 60), (28, 92), (32, 48), (32, 96), (34, 42), (34, 50), (34, 98), (36, 52), (36, 100), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (64, 96), (66, 74), (66, 82), (66, 98), (68, 76), (68, 84), (68, 100), (70, 78), (70, 86), (70, 102)]
def r1sG : List Nat := [6, 8, 10, 10, 10, 12, 12, 16, 16, 18, 18, 20, 20, 22, 22, 22, 24, 24, 26, 26, 26, 28, 28, 28, 32, 32, 34, 34, 34, 36, 36, 38, 38, 38, 40, 40, 40, 44, 44, 44, 64, 64, 64, 66, 66, 66, 68, 68, 68, 70, 70, 70]
def r2sG : List Nat := [14, 72, 14, 42, 74, 14, 76, 48, 80, 50, 82, 52, 84, 30, 54, 86, 56, 88, 30, 58, 90, 30, 60, 92, 48, 96, 42, 50, 98, 52, 100, 46, 54, 102, 42, 56, 104, 46, 60, 108, 72, 80, 96, 74, 82, 98, 76, 84, 100, 78, 86, 102]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [77129397055584, 48490651463722, 77077853130824, 77155430981704, 41877111070768, 77060947062864, 77129461680224, 37496245474352, 48499951555120, 77155432816712, 48491360838192]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 14
  | 6 => 49
  | 7 => 21
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf57e441fe5071ef8de18f8b8d2a60048ce31bc4fc6b798ffb29a85576cd465a85fc6331c56db9ac64d853df62e8c652a2814efa6257a5283
  | 6, 0 => 0xf77c9c79f3f499ffeb478e99e6d7f8b1dbd81d71d53f521ecf72ad4ac8311f92c5920f95c349234bbc4c7f38b8114d91adb1ba19abe7c392a408a560a3f439e9a0a3878da0902a049482782b93a27af19297435890c14e078ca359f98c759360812f92d37541fa40753dfea767d0031b6124e6985e2e1a3a5de930955204903b511fe7ae4c14425a4683e52e44f65daf3a9f44d4365b98902f2285752b9afc0527436743233de51b1ef64d291b5ec6e9162fb28f0e50945d0794ed70052925b20114de3f
  | 7, 0 => 0xfb022fceef1d8f74e20f5ce8dd5a9d66d37497c9ce5d6c26caad8994c4b9451aafb03a389f0900429ea5623e8ed5037683f0f7ea77c76deb63fab46e635d6ed1606222844900c2cb4121a4993b20f4e134e3af23
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaab11111111010101011111111101010102aaaaaaaaaaaaaaaaaaaaaaa8000000055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000154015401540154015401540154015402828282828282828282828282828282855555555555555554400440044004400
  | 0, 1 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a000015554000155540001555400015556aaaaaaaaaaaaaaaa8282828282828285500550055005500440044004400440000000000aaaaaaaa00000000aaaaaaab55555555555555551111111101010102aaaaaaaa8282828222222222020202055555555555555550000000000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a001540154015401540154015401540156aaaaaaaaaaaaaaaa22222222222222211111111111111111111111111111111000000000a0a0a0a000000000a0a0a0b55555554000000000000000000000002aaaaaaaaaaa80002aaa80002aaa800044444444444444444444444444444444
  | 0, 3 => 0xaaaaaaaaaa00aa00aa00aa00aa00aa01555555555401540155555555540154000000000000000000888888888888888d5555500555555005555550055555500aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000000000001414141414141414000000000000000222222222222222244004400440044004400440044004400
  | 0, 4 => 0x2aaaaaaaaaaa80002aaaaaaaaaaa800055555555555555555500550055005500aaaa8888aaaa8888aaaa8888aaaa888955555555555555555554000155540002aaaaaaaa22222222aaaaaaaa222222255555555444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x304c2c85005442050500f10330850040c23405004086388500710304c51440c1308600404c38850040cd30850030862c850040c228850040c2248500710308651440c20406
  | 6, 0, 0 => 0x40c154c21803c40d0588600308d40b21803c4090388600308150b21801c40c141660171030902180103055588600710205039803c40c2508600408154e21801c40c235060040c235521801c40c205460040c241321801430814126
  | 6, 0, 1 => 0x470305821801cf103090600444205021800040c130850040c26d021803c40c254860040c241a2180103081008600710308155803c40c218860071030816585103081548700408160e21800c14162c8600205038b218010308d6086
  | 6, 0, 2 => 0x10308621401037c1408600308160b21807840c1608600405058e21803c40c260860040cd4162180103081748600f0c240b21801023503886007103081618010205438860070c20502d800c20552c861440c205821c010308d5086
  | 6, 0, 3 => 0x1030818086
  | 7, 0, 0 => 0x10308155021c40c20502c871c40c205021c40c2050212710390205021de10308140871230c205021c0103081608600308140b2184883081408711c0c205021c03c40c24086007103081418010308154868440c205021c51030814087
  | 7, 0, 1 => 0x103050588600408140e218010308d40869440c205021c01030815086
  | 8, 0, 0 => 0x1030814086
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 40
  | 6 => 46
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffe00039c00e001fffffff000000000ffff0000000000000ffff80000fc00ff007efc0e3e0e0f861fff00001c001c
  | 0, 1 => 0xfc0ffffe0f861fffffff00007ffffe3e0e0f86100000001c001cfff0000fffffffff039c00e001fc0039c00e001fff0000000000
  | 0, 2 => 0xfffffffe0f861fff03ff00ff81fff039c1ce61d1c7fc63e319e203f00001f079e00000000000000000000ffff80e38039c1ce61d
  | 0, 3 => 0xfc00ff007e000ffffff007e000fc63e319e2000fc00fffffefc0e3e0e0f8610001c1f1f079e000039c1ce61d00000001c001c
  | 0, 4 => 0xffffffff80ffffc00ff007ee38039cffff9dfff0000ffff80e38ffff1ce61de38039c1ce61d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dad6d6aade20279c2ce22dfffffffdbdfda924ffff494a884924929ffff80249fc84ff207ffc0e3e0e4f865fffb6d6beb57f
  | 0, 1 => 0xfe4ffffedfaedb6db6d600007fffff3f2f6fd77249b484be207f6db0000b6b577fffb7debef77ffe4b7deacf26dfff9252929552
  | 0, 2 => 0xfffffffffffffdb6037b00df80fffb7debef77f1c7d863c319c201b00001205129249252000000db6db7bffff80e38279c3ce63d
  | 0, 3 => 0xb6dfed6ff207fb6dffffff6aff00048214108806dbfdadfffffffe4f3f2e4f8650000c0d090288000258c2c622d20824843c203d
  | 0, 4 => 0xdb6ffffffff88ffffed6ffb57feba6fbdffffbdfffdb7bffffd2f3cffff7deebdf3cb7de3ce63d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
  | 5 => 13
  | 6 => 62
  | 7 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc8c4b05e6728d6d7
  | 5, 0 => 0xe5a2be3dda165ca9cad836f19297435891e12b097d2ed8c46d92f8846d0b901f617257376089b816479397053056f0cd29f775de
  | 6, 0 => 0xfdfd1678f61df846efe33546eebc77dae42f692ee399ed5fe0379701df64ab5bdc71c598d7dcbb9cd3864eabcbfd79a1c47512ebb9965a73b6213bcdb05481f6affe837bae5a0ed7a8715d44a870030aa44baa91a419e321a1ca295c938cfe1e8eac80a88c63d7168bcd310f8870eb7687c660a68130618c7962983274da41bc721a0e6b6a12ba94672c3e1660d0e2175d9d2bf659c88df755be0dc454a758184d2160bd47d0e34d40b4aaa73f58c65f3c27046638ed4b973632302c33afad743238b51c2cc3c19825e0acf824038aed20b6c2f51fd30ae51e018ec61635a51414e06d2411d0d4880f9e98f90e5f896b0bd32a6303b9f89f
  | 7, 0 => 0xffa47019f1c05751ce630649c9dcc0d1be7047f6a95904f9a6db65159eb586be9629d1cc91edaff88a8e20287d931250743552236b3ea21160b05f565f44859745cf79b544996c48407e18382faee1db2ebb9d352cdfff61297cd64f27880699183a16db17d70c3014e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x4204004010200070810004840800222040081102000000100018408010a2040000003000508100000006a0224040000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x10022120100
  | 6, 0 => 0x92402ca49b700b2c227baa4098726543
  | 6, 1 => 0xa97207277023004d600073022b7dc2
  | 7, 0 => 0x7777404474777027774220770772
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 2 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 49 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 49 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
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
def pairsG : List (Nat × Nat) := [(5, 37), (6, 14), (7, 15), (7, 39), (8, 72), (9, 73), (10, 14), (10, 42), (10, 74), (11, 15), (11, 43), (11, 75), (12, 14), (12, 76), (13, 15), (13, 45), (13, 77), (16, 48), (16, 80), (17, 49), (17, 81), (18, 50), (18, 82), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 30), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (32, 48), (32, 96), (33, 37), (33, 49), (33, 97), (34, 42), (34, 50), (34, 98), (35, 39), (35, 43), (35, 51), (35, 99), (36, 37), (36, 52), (36, 100), (38, 39), (38, 46), (38, 54), (38, 102), (40, 42), (40, 56), (40, 104), (41, 43), (41, 45), (41, 57), (41, 105), (44, 45), (44, 46), (44, 60), (44, 108), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 74), (66, 82), (66, 98), (67, 75), (67, 83), (67, 99), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103)]
def r1sG : List Nat := [5, 6, 7, 7, 8, 9, 10, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 24, 25, 25, 26, 26, 26, 27, 27, 27, 28, 28, 28, 29, 29, 29, 32, 32, 33, 33, 33, 34, 34, 34, 35, 35, 35, 35, 36, 36, 36, 38, 38, 38, 38, 40, 40, 40, 41, 41, 41, 41, 44, 44, 44, 44, 64, 64, 64, 65, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71]
def r2sG : List Nat := [37, 14, 15, 39, 72, 73, 14, 42, 74, 15, 43, 75, 14, 76, 15, 45, 77, 48, 80, 49, 81, 50, 82, 51, 83, 52, 84, 53, 85, 30, 54, 86, 31, 55, 87, 56, 88, 57, 89, 30, 58, 90, 31, 59, 91, 30, 60, 92, 31, 61, 93, 48, 96, 37, 49, 97, 42, 50, 98, 39, 43, 51, 99, 37, 52, 100, 39, 46, 54, 102, 42, 56, 104, 43, 45, 57, 105, 45, 46, 60, 108, 72, 80, 96, 73, 81, 97, 74, 82, 98, 75, 83, 99, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [38607914938405, 42086775664736, 48495166366990, 48499967338288, 73783634562632, 78164753657936, 48684092776520, 36375275655728, 77060896797008, 32002491950350, 45196428324906, 77129413895520, 12400160548110, 75991450006096, 32002390974478, 38788338632800, 76042787238496, 77155382550856, 38600067786032, 77077869973832, 78181677551688]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 14
  | 6 => 119
  | 7 => 575
  | 8 => 416
  | 9 => 36
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb44519cd495cc30d26d1eaccde8b661cc66fc9dc0db97d8b3bbcab5ab57614ca8a674df9220ecd16eec1b6046ceff3c22d66e4b19cf1f7f
  | 6, 0 => 0x8447045781ecba5d7f74edd07d5be2df769f4c737625896d6fcef5866e773ab46bd2b1e16763a48e64ab84d06227d9f461b6f7205edfc95a5c6d7e335a12c2ce5925362b58fcb65056d2f9e654aa4c62533b6f2c4fbf36fe4eebb4084d5495724cfeefff4ab06efc4aa4021645de93a34451807343d3ab2943c917044179612f417084373ed12ad83df2c24f3bbe42da3ab204ad363171413448811928f3a10b28a4fc3727576fee26378fca23b0827820d76fcd2033376c1f6738dd1e13e50b1d0ceee31b7d3b7019dc789119dadf9318317ac717f6bf5a1745dcd015972d2214a81d8e143970d40e85ff8505eb5448058f961a05612b990468711400233967
  | 6, 1 => 0xff362bbdfe614312fd0449bafcb2cf27fca9b1dafc5a2541fa8213b1f9a938d4f69e6f86f6733dfef02f2415eddad37be3cdd53fdf4548b4de1d8934db638817d8c531edd83d3f8ed3c085c2d0c77dcdd0a8fd9eca9fc1dbc9e86c44c64746cac59decfdc405e489c260cca6c1bebd9cc0f996abbeed318fb96108cfb943e09ab481e292b26cb754b1c02771ad35643aac5f3ef6a8529053a64f53a0a4e31f6ea4dd3ab3a3af78afa09e0e549ded21e79ce60444977d4a6d9615ad5795b1c31293bb635d934d2c948c25ff838bc21f028b175b44895680c3862c00b3
  | 7, 0 => 0x1f3a81811efd96b61eeae19e1d5aa8681cfaceec1c9097a41bf0ceec1baa94c31b072cbb19ba782319a7c30b191b9f8b1917860918e5510c186ae17d174d7911173fb097163d2d171610978314bc4ede1479277d13feeb2a13608136134b066a130be62b130b2f4213093ac9122a507611cf74ed11925abc114000a210820ec2106f59aa1066cc861055792e0fc36dc60e632d390e150fb00e07e7d70df55ab60d1281590c902a490ae66ab50a8a9ccb0a35e04f09e8b8d708c5f60d089a90f10826637f07c28202079d593f06e51c2a06d0221406477c68054191a104cf7e76042626ef03afe7780390d2f9032b7c5c03179b7d0162624001520e140076f4bb
  | 7, 1 => 0x34dbcbf634c1eb7a34c1a39e34b07cb83498c8893384e0b7335465c8328181fc325632be31d426d33167acb731400f6730fc9c9530c187482fcc29482fca71a22fc6405a2ea2529b2e8cb5ee2e31ebd12e1cd4c82e0e63d32d926b132d054bb12cc663a72c9b14692c8f927f2c8ed7c32c8965cb2c4f33532c09cb8b2bba257a2ba205482b743f682b51879f2b03cfe62a6c56e029ffda8d29e34875293bf0c2293355a328e7344628a985ec2892993b27fd4f1127e7ade827daf619279510072757f5d6274327e32634f4c42604191425bb388b24d1ae5b23daaaca22ee870f227764612202999221d1bb3a2173a134207819f81fcad10f1f70d5fc1f3b386a
  | 7, 2 => 0x4bc468224b526d134b4d97c54afd6da54aa167104a77870c496638ed493c11254914379948dfe10848c3ef1c48471d1647c2e0ae47a0ee0a479248a746dbfe324546a410453e4e04449dfa5c442d49234409e929438943f4437e87c5433bbc60432f857d432590b9428bfec1428814b94286ca784243e0ac4234e402420f8a1b41ff797741ee1c4e417fc0944128b858405d4138405c40e34058f17e3fb540213f8e76613e466f023e0eeced3d45f12b3d1c2b093d0073ef3cdabede3cae30d83c5f2e903bb7bdcc3bac22e33b80d3a53b801cbc3b41eb9b3a53e6de3a04e49639fa21cc395d73d2392f979039023eba37dc438737dc1a5137ccf38235fecd08
  | 7, 3 => 0x6e81ef256e6c0d696cfe579d6cf2899a6cc13a4b6c64bf5c6c27a52b6b68de716b5c883c6b12ba756a09992e6937a9b7689745af6884795d67e462e867c2474e67828600676af8876747949566fe5d83665505fc63f7f807636865346354271c62aa45776204a61d60b4e2816024a0b25f8c3e265e9aeaa95e6694185dc52a045bf9ce315be1c1aa5bca7e095bc1c96e5b2f385c5ad2b60c5a9addfb5a7aa1765a75c153595449c559053ad558b6388d57b392b156f9ffcb56d9f2ca56cf2e8f5596417f5462dc165442928e52f406805171bdfd515f63465127d968510786b54f69438b4f2f8ef04e7144f74e2939474e070daf4d974eeb4d3e1ed84cb95b1f
  | 7, 4 => 0x8b5742728b1613538ad8f9228a61de7589ccbaf589b5f810897a6cf888b9864e88856b3a880948ff87de59af878a31d4875bae16868151188592eb8c8583aa29851d46a484a63bd98447fd4b834dc40282aa160b8215a080805082fa804fcc117eeb25197ebd748f7e8830077e1cc0b37dd505647dc679847b3cfa317ac5a4297a9564a57a5ea19079f31e1879945916796e8fa47904585c76f62297767f722f75ab53c2758f604375524612749bd89d73feef0e73c50db873c139c973803e2a7332ee9472b0edcf729e38b77284583b720702d171f2eda571d4fb0671bb6861716ac3be714e02a170e4d452708c04e07043eebd6fb0790f6ee0ba486ebf0956
  | 7, 5 => 0xa641fffca5ecd2b1a543d05ca500c3e0a4baddcea41d0bd9a323c780a2c6791ca225a5faa0c97d86a0c6f477a0a7792f9fe3b1b99f01d6f19f017de09f0120089e4b06549d29df2c9c5d576a9c2900d99a8db0ae99beb85e9950e78298dce2479871d7489831800497c254749736616197202e20971a6f7596c8486896c7a79696c5f8259678a54e9659883f96416d5295d7360a95d1348a9575ff7293ff3e45934d2c9492ee61719227995f91d10b0191a1805b9094177790864efd90660a7490243caa901c17b58fd751e68f4736618f0fd9888ef542b48ef38f198ec9f3768ec594d28e0bc07a8d38fc838d2195438d1a424e8cd964bb8c7a43848c27b243
  | 7, 6 => 0xcd7b9949cd0f4a0fcc057ca9cbbda1ebcb214f4fcb03894cca9d48a3c945605bc83dbdbfc7548f06c716a2d2c67ed741c66fa402c61e73d1c56630fac537b917c51195efc42598aac3377371c2ad4645c19019f2c138de42c09cab98bf87f530bf7ad17dbf4876f1be86551cbdd1ba64bc4a9cc8bc21c0afbba7e2a8bb34bab4bb144307baa00935b85cbcd7b7c8b347b7b5fe2fb59682bdb57cd63cb55bb435b36dc083b2c32d25b2b0923cb2ab907ab0d173beb0a89646b01a553baff5525caf750a15aeac7f4fae7097a9adf88a58ace5c93aacbd1471ac65e7a8ac523555ac1622fbaaca58e6aa393c06a9f41e6da9e134e3a97360fba92d2baba7ae4c6f
  | 7, 7 => 0xe6d22a40e69800b5e62ddff3e5b6d2d3e5abbc3ae58f2ec2e58477b0e570b930e485ba91e441dd62e3d9d697e31ab5a9e2c330a1e1e899f6e0d2663fe08e32fbe02ea024e01ff3dddfbe9c6fdf81b664dedefa8aded44c22de896138de75df9dde50faa1de096a95ddb4559edda7b50cdd5f9754dcc443b2dcc38cc9db4abb3edad3b4f7da89dfb6d93e9c4ed871370bd8603f6ed82b1f97d7ecf42ad7d8e921d7c0e84fd7a4e8f7d71006a7d5f3ecc5d4f3ebffd44bf036d40d082cd4035e0ad3e467f1d3e17c61d3c085c2d399a2cbd2a4f9e3d27dc9bcd2306997d1a91410d16d7dc2d15ac8aad140e82ed10f9955cf38cdaacf007eb0ce8fa418ce4da72f
  | 7, 8 => 0xff6375c0fd3d3e3efce2295cfcc07c0cfc821ce0fc304385fc160255fb86f4e9fb3400ebfb19e75dfaebec65fae590ccfae01976faa06856fa663212f9b12052f9573119f94dc031f93f3d9ef8b68fc1f874c9fbf85763bff783f96ff68a2321f5843789f5834414f5353541f4ba130ef4959a9af48dc47df4328f65f40fc289f3a53ff6f2c47e81f2b52e0af24af6c2f1b5788ff116c312f0c0c958f072fefdf05a6807f04bb18dedb1d2a7ed306d9fed07d82fecf1a046ebfa5a3aebe4d71debdb1f48ebbaf719eb477ce2eab159a1ea7f8132ea410402e9f0726be9d2a346e98a8d23e963a711e927ea22e8a85c02e7d97a98e7962871e75eab80
  | 8, 0 => 0x3415ef49333debc032d3b478316461b030ef0df92fed1c872ecb0af82dc2dfc42d9095e52d85324f2cfa0dc62b1fd4852a65718628e43b1e26c7b7642603f20d25eb3ab625d7a578256d6e3025050bbd24582c8423d4433c237cdf7522643afd20e76f1520d44a152073dbac202a4f9d1f074e8b1cf51ab41cad04911c92f1f71bcad3701a69146e19056fde175364fb1634e8be1526407d14e4c63813e03d4013b0aa6912034bf4100673930fe2df3e0f4b63b70ea2ab780dadfa5a0dac57240bfe0a830a1fa6d609362f25090539cd072f7f9a0703f3cf04e2615e04782a1604281831039fa6b502c61e3b0286ed470207384501701e9d01203cb5011ae94c
  | 8, 1 => 0x5e76f40d5e10b92b5d2251fb5d220a4f5cf92bd15ccd19515c84385a5c5e68305c2d37a15c09abb45bb510a95b104e755b0a368f5a7855765a659f515a3189ca58afec95582b812f52f4ce4052c74340528778155259d3f651b693ab4fd860234ef8d9b44dc8e0544c39fd774b9cd3284b7de22048c49ed047e21397479eb2bf4747e7a847311ff74729fcca454ab35b451c491b438943f44210a9cf41f8ce1441a5e610416b83fa416213764129e34b40bb73743fa2db913f236fb03ee651823edd560d3ea9d6383d4090303b6409d33b5e58883b20111c399a377a3969f3d638b598033842a06a37933a553758d8c136703943366502913532c13734ee810e
  | 8, 2 => 0x80761e00805cdfa17f4e6f717ee6df907eb1fcf27e439ce07e29b6107dc3de7e7dbe67387d8efbe07cc55b347c5b23ec7b6994847b4f81ea7b34b1e67ae03e117a7d51517a4a86af79fe75a078bbf1df789c2ad6781bbe8877a9b5ef7761408c7718055975f5044775ae762f7524f886749a9120744b2fc673e2a59b739aba4d737fb8a67168e670709f29e06ece9a516e9f6f316e6463096ddf9bf86ddf391b6d7021b16c3d4dd16aef6af06aad1ab56990f250692144766810f87c67fe436467e462e866a00faf6633c4bb65a3f96a641f140362ece91062e4a8246256236e61da8d7c61c4ca09619d587e6170563461437d3a60de9ed75fe8db155f2c42f9
  | 8, 3 => 0xa7451c10a6cdad9ba6b6a45ca69ea38aa6132c8fa5979a20a4dddfcfa35d48d6a2dc573ea23a47c4a22ad984a1227608a0580e3aa01ea3699fdffdca9d99e6009d74f3089d4346a79a1ae87b99f3538199e605dd9856c76d971b78fa971a6f7595ccbce59579d74f95244d0694ba15be93ef512a924c0e4492251e7691bd621791890b869089b0019016997d8f76f72b8f0439188e158a828ca426748c39ef2c8c27b2438bf8ef468bd8affb8b313f378ad60a1f8a59084f88e39233887fc3178836d176873a781286f6d099869920c386870b918679d8ee863e8dca85d3cf878494356b845f52cd84554d618429fe238379858d834f786382912c5381544ac5
  | 8, 4 => 0xc949d226c8f9ad78c74fc98cc66fa402c665ab70c6160ec4c610d8dfc5abd77cc57e8c6bc567de5cc4fea445c4c3a943c3b68ee5c3a8c66bc39c7c4bc397ce49c33e8f23c2935bcdc2797b39c24a4dcbc217ba22c1a239bcc1666d39c068b8e9c01f313fbf45b7d7be9151c1be388ac1bdfb7090bdadf2e6bceb6dddbcd86f7ebca76cc7bc99bf6dba7e2584b7f3667ab6ec6992b6e81122b63c66bbb5c96880b523ad4db3a73663b36f1e86b2eae545b270e6dfb1aaa775b0def860af3dcd76aed3962eaea6f46eae5f719fac857047aba938e9ab5143c1ab31a285aaf8f363aaab0016aa0ea173a990779ba90a9eb1a8cdcb30a8a06769a86d7689a7b45779
  | 8, 5 => 0xe86b9dcae81538b7e7ab016fe7489cb8e6c9add1e6b6c017e65117a9e5e6e061e5d309aae5439b84e4ee52bee4c3df4fe3db6be9e2699555e267e2dce231d891e1e9a166e19a597ce17f6a1ee144e1cae11b01c6dffc3c88dfed4645dfdf8bdfdf80c0bcdf333469deea97d0ded08536dd2676c2dc73032bdc3c4b8bdbfc84aadb9cc1d4db6181a4dad0c3ddda67937ed92f797bd8233b4ed7dd553cd7a8729ed76b586dd7575791d744e4e4d64c5e49d56e1b5dd5489e97d4f48d21d3e96be5d303e22ad2244e5fd2239776d220727dd2093797d0c5d5bfd00e7b05cf7e006acee4c0d7cdfdc547cce12fcccb9ed109cb53f772cb10881bcaa8a944c963e4c0
  | 8, 6 => 0xff350b83fea82cddfe2600bafe1aa226fd6648a9fcfd74c7fc53be82fc1715cdfbd7cab9fb615ed6fa7fc083fa3b72c5f7705476f5d284e5f5cfbdb3f4d26aa8f498f3c6f3af6996f2d80fa1f29d48ebf1551f9cf0af7675ef463ff4eeeb9debee573222ee4e9137ee18f3a5edc89cd9edaebc5deb94363ceb6e52dfe86d6cd7
  | 9, 0 => 0xf98822def7e6f7f4f1b3c92fddcd7784d54d50f2cd3d5fe9cd087d4bc56e85b2b777c4cfb398956eaa83b7fa904481bd85e9baae7be7163e6e80cff64d8b8bdc4328eb013f2081f13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41b37b0251acd78dd19d93785158a5a4a14675938120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00cc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffffff00ff00ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffeeaaeeaaeeaaeeaaffffffffffffffffcc00cc00cc00cc00
  | 0, 1 => 0xffffffffffffffffe0a0e0a0e0a0e0a00000000000ff00ff00000000ffffffff0000000000000000fffffffffffffffff0a0f0a0f0a0f0a0e0a0e0a0e0a0e0a0ffffff00ffffff00ffffcc00ffffcc00fffffffffffffffff0f0f0f0f0f0f0f0ffffffff00000000ffffffff00000000ffffff00ffffff00ffffcc0000000000
  | 0, 2 => 0xffffffff00000000ffffffff000000000000000033ff33ff33ff33ffffffffffff00ff00f0f0f0f0f000f000ffffffffffffffffffffffff00000000ffffffffffffff00ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc000000ffff0000ffff0000ffff0000ffffff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 3 => 0xe0a0e0a0e0a0e0a0e0a0e0a0e0a0e0a0ffffff00ffffff00ffffff00ffffff00ffffaaaa00000000ffffaaaa00000000ccccccccccccccccccccccccccccccccffffffffffffff000000000000000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaaffffffffff00ff00cc00cc00cc00cc00a0a0a0a0f0f0f0f0a0a0a0a0f0f0f0f0
  | 0, 4 => 0xffffffffffffffffccccccccccccccccffffffffff00ff00ffffffffff00ff00ffffaaaaffffaaaaffffaaaaffffaaaa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaaaaaaffffffffa0a0a0a0f0f0f0f0000000ff000000ff000033ff000033ffff00ff0000ff00ffff00ff0000ff00ffffffffffcc00cc00cc00cc00cc00cc00
  | 0, 5 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffffffff0000ffff0000ffff0000000000000000000000000000fffffffff0f0f0f0f0f0f0f0a0a0a0a0f0f0f0f000005555000055550000555500005555ffffffffff00ff00000000000000000000ff00ff00ff00ff00ff00ff00ff00ffffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 6 => 0xa0a0a0a0f0a0f0a0a0a0a0a0f0a0f0a0ffffffaaffffffaaffffeeaaffffeeaaf0f0a0a0f0f0f0f0f0f0a0a0f0f0f0f0f0f0f0f0f0f0f0f0e0a0e0a0e0a0e0a0ff00ff00ff00ff00000000000000000000ff00ff00ff00ff33ff33ff33ff33ffffffcc00ffffcc00ffffcc00ffffcc00ffff0000ffffff00ffff0000ffffff00
  | 0, 7 => 0xffffcc00ffffcc00ffffcc00cc00cc00ffffff00ffffff00ffff0000ffff0000cc00cc00ff00ff00cc00cc00cc00cc00ff00ff00ff00ff00f000f000f000f000aaaaaaaaffffffffaaaaaaaaffffffffffffffff00000000aaaaaaaa00000000ffffffffffffffffff00ff00ff00ff00ffffffffffffffffffffaaaa00000000
  | 0, 8 => 0xffffffffffffffffff00ff0000000000cccccccc33333333cccccccc3333333333333333333333333333333333333333ffffffffff00ff00aaaaaaaaaa00aa0000000000000000005555555555555555ff00ff00ff00ff0000ff00ff00ff00ffffff0000ffff0000ffff0000cccc0000cccccccccccccccc3333333333333333
  | 0, 9 => 0xf0f0f0f0f000f000f0f0f0f0f000f000ffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000ffffffffffffffffa0a0a0a0f0f0f0f000000000000000000f0f0f0f0f0f0f0fa0a0a0a0e0e0e0e0a0a0a0a0e0e0e0e0ffffffffff00ff00ffffffffcc00cc00ffffffff0000000000000000ffffffff
  | 0, 10 => 0xccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffcccccc00cccccc000000000000000000ccccccccccccccccffffeeaaffffeeaaffffeeaaffffeeaacccccccccccccccccc88cc88cc88cc88ccffccffccffccffccffccffccffccffff00ff00ffffffff00000000ffffffff
  | 0, 11 => 0x33ff33ff33ff33ff33ff33ff33ff33ffcc00cc00ff00ff00cc00cc00ff00ff00ffffffffffffffff333333333333333300000000000000003333333333333333ffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00aa00aa00aa00aa000000000000000000cc00cc00cc00cc00aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 0, 12 => 0xcccccccccccccccccc00cc00cc00cc00ffffffffffffffffffff0000ffff0000ffffffffffff0000ffffaaaaffff0000ffffffffffffffffffffaaaaffffaaaaaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaafafafafafafafafcccccc00cccccc00cccccc00cccccc00ff00ff00ff00ff00ee00ee00ee00ee00
  | 0, 13 => 0xffff0000ffff0000ffff5555ffff5555f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0fffffffff0f0f0f0ccccccccc0c0c0c0f0fff0fff0fff0fff0f0f0f0f0f0f0f0ff00ff00ff00ff00fc00fc00fc00fc00cccccccc00000000cccccccc00000000ffffffff000000000000000000000000ffccffccffccffccffccffccffccffcc
  | 0, 14 => 0xcccccccccc00cc00cccccccccc00cc00000033ff000033ff000033ff000033ffffffffffffffffffffffffffccccccccffffffff00000000cccccccc00000000000000000000000000ff00ff00ff00ffff00ff00ff00ff00ff33ff33ff33ff33ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffaaaaffffffffffffaaaaffffffff
  | 0, 15 => 0x555500005555ffffccccffffccccffffccccffffccccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffccccccccf0f0f0f0c0c0c0c0ccccccccccccccccccccccccc0c0c0c033003300330033003300330033003300ff00ff0000000000ff00ff0000000000ccccccccccccccccccc0ccc0ccc0ccc0
  | 1, 0 => 0xccccccccccffccffccccccccccffccfffffff0f0fffff0f0fffff0f0fffff0f0ffccffccffccffccccccccccccccccccffff0000ffff0000ffff000000000000ffffffffffffffffccccccccc0c0c0c0ffffffccffffffccffffffccffffffccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0f
  | 1, 1 => 0xffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00cc00cc000000000000ff00ff00ff00ff00ff00ffffffff0000000000ffffff00000000000000000000000000f0f0f0f0f0f0f0f0ccffccffccffccffcccccccccccccccc0000000055555555555555555555555500000000ffffffff55555555ffffffff
  | 1, 2 => 0xffffffffccccccccccccccccccccccccffffffffffff0000aaaaaaaaaaaa0000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbccffccffccccccccccffccffcccccccc33333300333333003333330033333300fffffffff0f0f0f0fffffffff0f0f0f0ffffffffff00ff00cccccccccc00cc00cccccc88cccccc88cccccc88cccccc88
  | 1, 3 => 0xccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffffff00cccccc00cccccc00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffff0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccc0000000000000000
  | 1, 4 => 0xffffffffffccffccffffffffffccffccffffffffffffffff330033003300330000ff00ff00ff00ff0000000000000000ccccccffccccccffccccccffccccccffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeffffffffffffffffaaaaaaaafffffffff3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ff33ff33ff00ff00ff33ff33ff00ff00
  | 1, 5 => 0xffffffffffffffffcccccccccc00cc000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffff00000000ffffaaaa00000000ffffffffffffffffffffffffaaaaaaaaffffffffffffffffccc0ccc0ccc0ccc033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0fffffffff0f0f0f0f0f0f0f0
  | 1, 6 => 0xff000000ff000000ff000000fffffffffff0f0f0f0aaaaaaaaa0a0a0a0ffff0000ffff0000ffff0000ffffffffffffffff00000000ff00ff0000000000ffffffffccccccccaaaaaaaa888888880f0f0f0f0f000f000f0f0f0f0f000f0000ff00ff00ff00ff00cc00cc00cc00ccffffffff00000000f0f0f0f000000000
  | 1, 7 => 0xff00ff0000000000ff00ffccccccccffffffffccccccccccccccccffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000cccccccccfcfcfcfcccccccccfcfcfcff0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c03333333333003300333333333300330000000000000000005555555500000000
  | 1, 8 => 0xffffffffffffff00ffffffffffffff00ffffaaaaffffaaaaf0f0a0a0f0f0a0a0ccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaffffffffaaaaaaaaaaaaaaaaffffffffffffffffeeeeeeeeeeeeeeeecccccccccccccccc8888888888888888
  | 1, 9 => 0xfffffffffffffffffffffffff0f0f0f0ffffffffcc00cc00ffffffffcc00cc00fffffffffffffffffcfcfcfcfcfcfcfc00000000333333330000000033333333ffffffffffff0000ffffffffffff0000aaaaaaaaaaaaaaaaaaaaaaaafffffffffff0fff0fff0fff0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00cc00ff00cc00
  | 1, 10 => 0x33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00cccccccccc00cc00cc00cc00cc00cc000000ffff0000ffff0000ffff00000000ffffffffffffffffffffccccffffccccffaaffaaffaaffaaaaaaaaaaaaaaaaaa00000000333333333333333333333333
  | 1, 11 => 0xff00ff0000000000ff00ff0000000000003333000033330000333300003333ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccfffffffffffffffffff0fff0fff0fff000005555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ff00ff00ff00ff00f000f000
  | 1, 12 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffccccccccffffffff000000000000000000000000ffffffff0000000033333333000000003333333300000000fff0fff0fff0fff0fff0fff0fff0fff0000000000f0f0f0f000000000f0f0f0fffffffffffffaaaaffffffffffffaaaaffffffffffffffffcccccccc00000000
  | 1, 13 => 0xff00ff00ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeefffffcfcfffffcfcfffffcfcfffffcfcffffffffffffccccffffffffffffccccffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff0000
  | 1, 14 => 0xfffffffffcfcfcfcfffffffffcfcfcfc33333333333333330000000000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffffffffccccffff0000ffffccccffff0000f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0
  | 1, 15 => 0xfffffffffffffffffafafafafafafafaffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffaaffffffaaffffffaaffffffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x14030219065000307181705500030c071705500040302061650009031500065001413021206500090c0711055000903100f0050009030f0705500030200060e5000d09030c07500090b0a0006509080207060560004030201005
  | 6, 0, 0 => 0x907062411056000903100a061660003101c2317056000d0903101f1c6000902070622056000321021c060560014031002200660009101f121105600091e030a0006600091d030207056000d0903101c18614090b020706057000009030c070550009030212061b60009130212060560009030a1a07056
  | 6, 0, 1 => 0x2e10021c062d60009030219060560003101c2c1705600030706241705600090302072b0560009030200062a60003101f1217056000310121817056000d090b02070660009030a0006296000903072824056000310271817056002609030a0006600101c181117056000925030724056000903151206056
  | 6, 0, 2 => 0x903103400056000903020616336000903102718056000903100c2705600142e101c062460009030a0007066000d09030206326000409030200066000903101c23056000931100a000660003020728170560030021206170560014030212062a6002503020717056000903100a2f006000207061117056
  | 6, 0, 3 => 0x92503100a0060009100a0006116000903390a070660003101f1c1705600090b02072805600093803100a1c600090b2502070560003101c3717056000936030207056000903100a010060009360b0207056000903101f2705600142e100212066000d0903021a076000310351c17056000903020107056
  | 6, 0, 4 => 0x9030201003360009030a3c000660009021a07110560003100a000617600030a070617056000903022832056000302073b17056000925030232056002614030200066000902063211056000302070617056000b02070617056140903020007067000903100a0028600090302073a056000004030200065
  | 6, 0, 5 => 0x260347022706600031c1829170560003100246060560003021a0717056000310184517056000903021244056000903020743056000903021c06426000941020706056002609031f1205600030206321705600090310020640600093f100206056003e0212061705600091e031f120560003023d0617056
  | 6, 0, 6 => 0x90307064b0560003101c4a170560049090b02060560009030a0632056001403100a1c3a600030212060e056000310021c06486000302000617336000d03101c18176000903101f00056000d09030706246000903100a00066000d0903101f1260009030c270705600090302073b05600090b0a0706056
  | 6, 0, 7 => 0x90b02000605600142e021c06296000903100f120560003101c4c17056000d030207061760009031000064b600142e100206456
  | 7, 0, 0 => 0x9030200070605700090310025506057000d09031054062470009530310021c057000903100252280570003025106291705700091d03021c29057000903101c432405700091e03120624057000310021c065005700090310020728057002609034f12060570009311002000605700091d03100245057004e4d03100206057000d0903101c064b7
  | 7, 0, 1 => 0x925031c242905700031002065c17057002609031206240570014090310020006700090b1002270605700091c06242911057000903100227430570009035b021c5a0570014090302070605700092503104524057000d0903100259067000910021c431105700091006452411057000310021c5817057000903100a570605700090310021c56057
  | 7, 0, 2 => 0x9031c282429057000910021c3b1105700260902120611057003010021c06170570009031002612805700090302601c28057000903102845240570009031002124305700091e0302122805700091e0302065f0570003021c5e0617057000d09031002065d70009030a0645290570009032706242905700000903020006336000903101c3b24057
  | 7, 0, 3 => 0x26090302065f0570009031002123b057000925030212290570009650310021c0570009021c2829110570009021206291105700096403101c24057000903021c6329057000d091d0310021c70009031002273b057000925030227290570009100228451105700031002070617057000903101c624b0570026092503021205700090227062911057
  | 7, 0, 4 => 0xd0903102706247000339021c0617337000d092503101c247001403100206456970009030212282905700092503680212057000d09101c0624117004e09311002060570009680212061105700091e030267060570009030212285a05714093110021c06058000903022728290570009031002010005700091e6602120605700260903021228057
  | 7, 0, 5 => 0x90368021228057000d09030a1c062970009036b022706057004e250310026a0570009640310021205700031002610617057001403021c0629697000310021c431705714090310021c0006800031006452417057004e10026a0611057001e0302120617057004e090302070605700260931021c060570009031002452b057000d0903100a06457
  | 7, 0, 6 => 0x90372022706057001002064511170570009380310021c05700260903026706057000903100a71060570009700310021c0570003101c3b1817057000d0903101c2824700031c06242917057000d090310120624700096f0310021c057000903106e270605700090310026d060570009036c1c0629057000d0310025406177000903021c292b057
  | 7, 0, 7 => 0x2503021c29170570026030212061705700095331100212057000d09250310021270009031000062405700091e03027706057000910021c067605700021c06291117057000d0910021206117004e0310026a28057000903100a1c3a0570075031002740605700250310024517057000903021c067333700000d0903020706600030212061705337
  | 7, 0, 8 => 0x9250310027a0570026250379021c0570003021c282917057000d0903100212287000d09031002065f7000302120629170570009100200061105700091002067a1105700090327070624057002679021c0611057000903101c1817057000910022f1211057000903100a7806057000903390207060570003100228451705700030227062917057
  | 7, 0, 9 => 0x90310021c7f05700092e021c0629057000d090310021c2b70003680212061705700640310021c1705700097e0302070605700090310470227067000902270706110570003100a1c3b170570003107d1c061705700092e10020645057000d090310022f1c7000903107c1c06057000903100a7b060570026037902270605700092503100200057
  | 7, 0, 10 => 0x9101c064b110570009841002120605700090310021a27057000d093110021c0670009030a5106290570009031002065c05700090310020028057000903100283060570009031002287a05700098203021206057000d03101c062417700260379021c280570009031002814505700093125100212057000903101c068005700092503022707057
  | 7, 0, 11 => 0xd0310022706177000903028a062905700090310021c8905700090310021c88057000d250310021c177000d090310026706700090310028706057000d0903021c0706700093110021228057000903022707280570009031027064b057000d10021c06111770003106e1c061705700092503101c4b0570009860310570605700031002850617057
  | 7, 0, 12 => 0x90310029406057000903100206930570092090302070605700090310029106057000d0310021c28177000925031002900570009038f020645057000d03100212061770009038e022706057000d0903100251067000903101c284b057000903100a065c0570009031012064b057000903021c068d05700268c03021c06057000d0903108b12067
  | 7, 0, 13 => 0xd0903100277067000310021c9a17057000903109912060570009031002065c987008410021c0617057000903100220060570009030297062905700090310021c96057000903020706170570009250310025d0570003100200061705700031002067a17057000310022f121705700091002065d11057000903100a070605700090310021c95057
  | 7, 0, 14 => 0xd090310025706700000903101f12056000903021c9c29057000903100a1c4305700091e030a12060570003101c064b1705700090310029c4505700091d03100227057000d03108b1c0617700090310029b06057000903101c3b180570009031002285d0570075090302070605700311002120617057000302270706170570009037202065c057
  | 7, 0, 15 => 0x925031027240570009031002a406057000310021ca317057000310021c062d697000310021ca2170570009100a0645110570009102706241105700090310a10645057000903a0021c0605700090310029f06057000310029e0617057000903109d1c0605700091d03100212057000d0903104f1c06700260903021206057000903100a6106057
  | 7, 1, 0 => 0xa70903021206057000903100a1c3b057000925030a1c29057002609030a1206057000003101c18170560014092e10021c0670009101c282411057000310991c0617057000910120624110570009030a020706057000903100206a6057000d090302064529700090a1c06291105700090302120605a570000090307062405600092503100a45057
  | 7, 1, 1 => 0x90310122824057000903021c3a29057000903100206aa05700090310a91c060570009030a1c28290570009030a1206290570000092503020705600090310023a4505700031002065d17057000903100a28450570009031027282405700000902070611056000903100a0200067000925031012240570009030a270629057000310a81c0617057
  | 7, 1, 2 => 0x4e03100a6a06057000310023b45170570009036b0a1c0605700ac0310021c3a0570009250310025f057000910022f1c110570009100212281105700091002065f11057000903680a1206057001403101c0624697001d0310021c1705700090372021c060570009533110021c05700000903020728056003e10021c06170570009031002ab06057
  | 7, 1, 3 => 0x9312510021c0570003100a0645170570003102706241705700090b022707060570009031002272b057002503101c24170570009031002285f057000903022706b10570003021c3b291705700920310b01c06057000903021206052a70009031002af0605700101c06241117057000903101c06ae05700090310022f270570009ad0310021c057
  | 7, 1, 4 => 0xd090310021c3a70003101206241705700090310021c44057000910026706110570009031002122b05700030a1c062917057002603b4021c06057000d0903100a1206700090310021cb30570009021c0706110570014031002120669700091e03020706057000903101c06b2057000d09031002710670009311002270605700090310020006057
  | 7, 1, 5 => 0x90310021cb6057000903100a067a057000925031002510570010021c28111705700100212061117057002603790a1c06057000903100a2f1205700091002510611057000003020706170560025031002271705700093110021c280570009b510021c0605700092503100267057001002270611170570003101c28241705700092503021c07057
  | 7, 1, 6 => 0xd0310021c3b17700090310025128057000931100a12060570009030a270706057000903100206b9057000310022728170570026090302070605700090310021cb80570009031002672805700250310021217057000903021206b7057000903021c072805700090302065c29057000903101c064b05700092e101c0624057000903100a0006057
  | 7, 1, 7 => 0x140310021c3a0570009031002bb0605700092e10021206057000310021c2b17057000d03100a1c06177000903100a001206700092503100277057000d090302510629700090b0302070605700091002770611057000310022f1c1705700090310ba270605700090310021ca2057000310021228170570004090302120605700031002065f17057
  | 7, 1, 8 => 0x90310970624057000925031002570570009031002011205700031002670617057000d09031002065c70003021c070617057000310021c06bdbc700091002570611057000903100243450570000142e10021c06600260903026106057000903100277280570009038f1c062405700140903100a1c28700090302940629057003110021c0617057
  | 7, 1, 9 => 0x903a002064505700031002be06170570009038f02120605700090310023b4505700092503024529057000d09031002070670009031002572805700090206452911057000903100a065d057000d090302540629700031002510617057000310021c060e057000903104f27060570009030227063205700098603020706057000903021c4329057
  | 7, 1, 10 => 0xd091e030212067000310021cc21705700096403100245057000310025406170570009031002c1c0057000903021206bf057000903021a27070570009030207065c057000310027706170570000090b020706056000903022845290570009530310021205700091d03100a1c057000903101c9c24057000903021c3b29057002e10021c0617057
  | 7, 1, 11 => 0xd092503100245700091e030200060570003104f1c061705700091e03022f12057000d0910020645117000310025706170570009031002129c057000d09031c062429700c70903021206057000903100ac61c05700096403021c29057000d09031002610670000090302070605600031002c506c4057000d090310064524700090310021cc3057
  | 7, 1, 12 => 0x903100206160570003100297061705700000903100a000660009100a12061105700091e31021206057000d0903022706297000903c802270605700091002710611057000d090310021c3b7000d092503021c297000d2609030212067000009030a0706056000903101c3a24057000d09021c062911700090339100a2706700038f021c0617057
  | 7, 1, 13 => 0x90310027128057000310c91c0617057002609030200060570009031002273a05714093110021206058000d0903021c2829700260903022f1205700000403021206056000d090302120629700260347021c06057000903021c06b105700092503100a12057000910021c3a11057000d09031002284570003020645291705700092503100271057
  | 7, 1, 14 => 0x310026a06cc05714090310020012068000903020006290570000093e0212060560009031002065d5c700260931021206057000903100a2f1c05700cb090302070605700090310021cca057000984100206450570009031002123a057000d09036802120670003101c3b2417057000903100a1228057000903100a065f05700090302740706057
  | 7, 1, 15 => 0x9031006454b05700031002273b1705700cf0310b01c0605700ce093110020605700090310021c6205700000903020632056000d0903108b06457000931100a1c06057000379021c06bf057000d0903106e1c067000d4e0310026a0670010021c3b1117057000903100a1c2b057000984021c0629057000903cd020706057000310021c9c17057
  | 7, 2, 0 => 0x2503100a1c1705700031002123b17057000903100a6706057000910021c06d30570009031c064b290570009030a1c07060570009100212067605700092503025129057000d031002064517700100a1c061117057000d09038b1c062970009d203020706057000310021cd117057000903100206d00570009025106291105700261403021206057
  | 7, 2, 1 => 0x9250310025c057000310021c3a1705700091e7e0212060570003100a1c28170570003100a12061705700091002065c110570009038f02d40605700090302512829057000903100a510605700031002710617057000903100a1c62057000d03021c0629177000903100a1c000670003100a27061705700090310151c0605700090310065c24057
  | 7, 2, 2 => 0x4e031002740605700090310021cd90570003108b1c0617057000903d80a1c06057000903100206d7057000903991c06290570003d6021c06d50570009031002011c0570009030a3c1206057000d090310020006700000903021a07056000d09031002067a7000302120617d505700090310990645057000d260379021c067000d090310022f127
  | 7, 2, 3 => 0x490903020706057000903100a770605700090310cddd0605700092503100207057000903dc02070605700090310022f0005700cb146610021c067000903db3c1c0605700090310021cda057000d093110021206700700310021c17057000d09030227070670009031002285c0570003100227061798700091002070611057
  | 8, 0, 0 => 0x310021c061705988000310021c06291705800090310021c06df05800090310b4021c06058000009030206452905700000903100297060570009860310021c280580009860310021206058000903100a1c6a0605800260310021c061705800090310021c06de058000903100a1c06170580009031002c51c06058000009038f021c0605700090310021c06bd058000310021c120617058
  | 8, 0, 1 => 0x90310021cd105700860310021c0617058004e0903021c0629058000903100227070605800091e0339021c06058004e09031002064505800090310021c06e2058000d14090310021c0680000090310021c9c0570009820310021c0605800036810021c061705800090310790a1c0605800e109250310021c058000903100227065c05800090310021ce0060580000090310c91c06057
  | 8, 0, 2 => 0x4e097e0310020605800000903100a1c2805700000903100a1206057000903391002064505800cb0903101c062405800091e031002610605800000903100271060570026090339021c0605800090310021c06e405800000d0903021c062970009031002971c0605800000903100a27060570000092503100a1c05700000d0903100206457000009100a1c0611057000903e3100a1c06058
  | 8, 0, 3 => 0x910e7021c061105800cb090310021c2805800cb09031002120605800097e03021c062905800e6090310021c0605800090310cd022706058000d4e090310021c068000009031002270698700cb09031002270605800097e03100206450580009035b10021c2805800090310021c06cc058000903100227740605800090339021c06290580000090310021c3a057000d09e50310021c068
  | 8, 0, 4 => 0x903100a1c1206058000d09033910021c06800090310e7021c280580009e80310021c06058000003100a1c06170570092098603101c06058000903100a271c060580000090302510629057000d0903101c06240580009d2031002270605800090310e702270605800090310021c064b0580009250310e7021c058000d090310021c0645800091e03100a1c0605800000310021c3b17057
  | 8, 0, 5 => 0x90310021c06ea058000d090310021206058000d097e0310021c06800920903021c06290580009031099021c06058000009031002065c05700a7090310021c06058000903100a1c064b058004e090310026a06058009209031002064505800260903100a1c0605800090310021c062d05800e9090310021c0605800cb096610021c0605800ce09031002120605800ac090310021c28058
  | 8, 0, 6 => 0x140910021c061105800098603100a1c0605800140903101c0624058000310e7021c061705800090339100267060580026090379021c060580009031047021c0605800cf090310021c0605800eb090310021c0605800090368100a1c060580000090310020706057000903dc10022706058000903021c06291705800cb0310021c0617058000903100a1c06290580009031002064517058
  | 8, 0, 7 => 0x903100a02064505800096603021c06290580000090310026106057000d0310021c061705800090310021c065c058000903021c0629df05800090310020012060580000090310021c43057001409031002270605800000903100645240570000091e03021206057000d92090310021c068001409250310021c05800cf0903100a1c060580000090339021c063370009660310020645058
  | 8, 0, 8 => 0x26090302120605700090310021c06b7058000310021c061705bc8000009021c06291105700000925031002450570000090302120605337000d090310021c6a0680009030a021c06290580014090310021c2805800000910020645110570009031002b01c060580014090310021206058000d090310021c0617800ec090310021c06058000009031c06242905700000d0903100254067
  | 8, 0, 9 => 0x9640310021c05700000903107d1c0605700090310020645e405800000903021c2829057000d09031079021c0680000090302120629057004e0903101c06240580004090310021c06058000903021c062905698000903100ab01c0605800000903100228450570009ed0310021c06058000903100206450569800000903022706290570000090310021c3b0570000092503021c29057
  | 8, 0, 10 => 0x4e0310026a0605700091e0310020645058000009031002850605700090310021c7406058000d090310021c54068000d0903100a021c0680026091e03021c0605800140310021c0617058004e090310022706058004e09250310021c05800000d0903101c0624700091e03021c1206058000931031002120605800000903680212060570009ee250310021c058004e0910021c0611058
  | 8, 0, 11 => 0x3100206451705700094d0310021c060580003d610021c061705800000d0903100227067000903100227064505800090310cd021c0605800091e03021c062905800000d09250310021c700090339101c06240580009250310021c45058004e090310021c28058004e09031002120605800000d0910021c06117000d0903e310021c068000910021c06451105814090310021c1206059
  | 8, 0, 12 => 0xce090310021c060580009038f10021c0605800090339100227060580009d20310021c0605800cb0903100a1c06058002609031002064505800097e03101c0624058000925033910021c05800000d090310021c28700090310021c2845058000003021c06291705700000d090310021206700093910021c061105800090310021c28c005800090302271c062905800260903021c1206058
  | 8, 0, 13 => 0x9030227070605700090310e70a1c0605800090310021c06bf05800097e03100227060580000090310021c9a057001409660310021c0680009033910021c28058000903391002120605800000903100200060570092090310025706058000009031002067a0570000260379021c060570000090310022f1205700260903021c062905800090310cd0a1c06058000d090310ef021c068
  | 8, 0, 14 => 0x14090310021c06698000986031002064505800000d0310021c06177000903dc10021c06058000310021c064517058000d09031002271c06800c7090310021c0605800000903101c064b05700000d0903108b1c06700090310021c283a05800097e0310021c2805800097e0310021206058000d091e0310021c068004e0310021c0617058000903021c062905a580000093110021206057
  | 8, 0, 15 => 0x310f1021c0617058000903100a1cdd060580000040310021c06057000d090310021c06298000910021c06111705800090310021c00060580000090310991c0605700920903100227060580009f00310021c06058009209250310021c05800033910021c061705800098603021c0629058000903101c062417058000d26090310021c06800920910021c0611058000d090310021c12068
  | 8, 1, 0 => 0x903100212061705800750903100227060580000093e10021c06057000d09036810021c06800090310021c06730580009f20310021c060580009031002276a0605800090302271c0706058007e0310021c06170580009250310021c6a05800090310022706170580092090310021c28058000009031002065d05700920903100212060580009250310021c17058000910021c6a0611058
  | 8, 1, 1 => 0x9e50310021c060580009031079021c28058000009101c0624110570009f40310021c060580009031079022706058000d09860310021c0680026140310021c06058000925031079021c05800140903100a1c0605800f30310021c061705800091079021c061105800096603101c0624058000903d610021c060580000091d0310021c05700090310021c6a2805800090310021c2817058
  | 8, 1, 2 => 0x903101206240570009f403100a1c0605800092503e310021c058000903101c062405698000009030a1c062905700091e7e10021c060580009660310021206058000903100a0227060580009e310021c061105800092503100a021c05800920310021c061705800000903100a064505700000903102706240570009310310021c060580009100a021c06110580000092503101c24057
  | 8, 1, 3 => 0x903e310021c28058000009100212061105700098c0310021c060580000000903020706056000310021c6a0617058000903100a021c280580000092503100227057000903100a0212060580026090310027706058000903100a3c1c060580009031002064505f6800f5090310021c06058000009100227061105700000903101c2824057000903e310022706058000310021c0617d5058
  | 8, 1, 4 => 0x91e03101c06240580000090310021228057000009031002065f05700031079021c061705800260903104f1c060580009031002120605698004e0903100a1c0605800cb0903021c062905800031002c51c0617058000310021c06bd17058000009031002272805700cb090310020645058000009250310021205700090310021c2843058000903db10021c0605800000910021c2811057
  | 8, 1, 5 => 0x3100a021c0617058000964250310021c0580000093110021c0605700090310f1021c06058000003101c0624170570000090310021c2b05700000d0903100a1c067000903100a1c064505800090310271c062405800660310021c061705800f7090310021c060580000140310021c06697000310021c0617c4058000903db100a1c060580014098410021c060580000090310022f1c057
  | 8, 1, 6 => 0x91e0310021c280580009031002c11c2805800091e03100212060580000250310021c170570000090310026706057000d09031002064505800090339100a1c0605800000903021c0706057000925031002271c05800260903101c0624058000010021c0611170570003e310021c061705800091002271c0611058004e0903106e1c0605800091e03100227060580009f8250310021c058
  | 8, 1, 7 => 0x2609031002270605800000310021c28170570000031002120617057002609250310021c0580009f30310021c06058000310021c0617056980009031002271c2805800090310022712060580000090310025106057000dcb090310021c06800260910021c06110580009250310021c12058000d0903021c0629058000910021c12061105800000310022706170570009640310021c28058
  | 8, 1, 8 => 0x90310021c2829058000925036810021c05800f9090310021c06058000009031002770605700096810021c061105800090310021c285a058000d090310e7021c06800090310022706290580000092e10021c0605700091e6610021c060580026090310021c280580009250310021c29058002609031002120605800090310021c1228058000910021c06291105800097e03100a1c06058
  | 8, 1, 9 => 0x9860310022706058000310021c061705338000009031002570605700140903021c062905800090310fb021c280580075090310021c0605800920903100a1c0605800090310021c3b1705800031002271c061705800cb140310021c060580009036810021c280580014090310020645058001e0310021c06170580009fa0310021c0605800000903100254060570009036810022706058
  | 9, 0, 0 => 0x90310021c1206058090310021c0605338000310021c061705709031002271c06058091e0310021c0605800090310021c2805700090310021206057090310021c0605698000903100227060570009250310021c057000910021c06110570903e310021c060580903100a021c06058000903101c062405709660310021c0605809031079021c06058
  | 9, 0, 1 => 0x9033910021c06058000d090310021c067090310021c06450584e090310021c06058000903021c06290570009031002064505714090310021c060580d090310021c06058090310e7021c06058cb090310021c06058000903100a1c0605709860310021c0605809036810021c06058090310021c0605988090310021c062905826090310021c06058
  | 9, 0, 2 => 0x90310021c6a06058090310021c061705892090310021c06058097e0310021c06058
  | 10, 0, 0 => 0x90310021c06057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 52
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
  | 0, 0 => 0xfc0000007e071c71c07801e39c719c666738b7fffffc00000000000000000000000001fffffff800000000000000000000000003ffffffff00007ff800780fe001f801ff807c03ffffffc3c00f1ce3fce33339fdbfffffe000000001f8000000fc0
  | 0, 1 => 0xffffff0000000380038c00e006ffffff80000001ffffffffffffc000003ffffffffffffffffffffc700000000000700071801c00d00000000000003ffffffff07e07ffffff80fe001f801ff807c03c000003fffffff000000000000000000000000000000000000000
  | 0, 2 => 0xffffff00000003ffffffffffff8000007ffffffff81ffffffc0fc000003c07f000fc0000003e001fffffffffffff800000000000000000000000003ffffffff00000000000000000007e0000003f03fffffffffffff000000003fffe000001ffc00007fff80001fff0
  | 0, 3 => 0xe380000000000380038c00e0068000007ff00001fffffffffffc00000003c00f1c0000000000001f81f80003c7f001f87e1e00fce0000000000000000000000000071c71c07801e39c7f9c66673fb4000000000000003f0000001f81ffe00000000007e007fe01f00f
  | 0, 4 => 0xffffff001e3f800fc3f0f007e70000007ffffffffffe00007ffc38e38e03c00f1cfffffffff9c5a001ffe1fc07ff81ff801fe0ff0ffffff00000003f003ff00f807fffffffffffffe000000007c0ffffffffff800000000ffffc001e000000000000001f8000000fc0
  | 0, 5 => 0xe38e380f003c738ff38ccce7f680000000000001ffffffff800000000000000000fffffffffffffffe00000000007e007fe01f00f1c71c7f0ffc38c0000000018e9000000000000000000000000003fffffc007ffff0000ffffc001ffffffe1e0078e71c671999ce2d
  | 0, 6 => 0xe3800000000003f0038c00f806f1c71c07801e39fffffffff3fb7ffc0000000000fc00ffc03e01fffe0000000000700071801c00d000000000000000000000000007ffffffffffffff81ffffffc0fc0000000000000ffffffffc1f8000000000000007fffffffffff0
  | 0, 7 => 0xfc0000007e000000000000001ffffffff80000000000000000003f0000001f80000001e0000007e0000001f000ffffff0f003c73ffffffffffff80000007801e380000000000003ffffffff80000ffff00003ffe1fffffe1e0078e0000000000000
  | 0, 8 => 0xffffffffe0000000000000000001f81f800f1fc1f81e0787fc0c40fc0ffff8701ffc0f03c3fe0620000001e0078e71c600001ce20000000f0ffc38c71cc733318e9000000000ffffe0001ffff8003c000000000000003f0fc3c00001f81f81ffc380ffe0781e1ff031
  | 0, 9 => 0xf01fc003f0000000f8007e07e07ffffffe07e1f87803f380000000078fe00000000000001fffffe00000007e007fe01f00f0000000fe03ffc0ffc00ff07f87fc00000000001c001fe007003c000003fffffff03f0000001f8000000000000007ffffffffffff
  | 0, 10 => 0xfc0000001e3f800003f000000771c7ff87801e39c7ffc67ff3ff7fffffc000000003f0fc3c01f80000000003c7f001f87e1e00fcee38e380f003c73ffffffffe7f6fe07e000001e0007e1c06003f33fffffc007ffff03f0ffffc1f9ffffffe00000007ffffffffffff
  | 0, 11 => 0xfffffffffffffff03ffffff81f80000000000001fffe00007ffc3ffffffff8701ffc0f03c3fe062000001ffc380ffe0781e1ff031ffffffffe03c73ffff8cccfffe80000007800001c718000073880000000000000003f0000001f81c71c701e0078e7ffff1999fffd
  | 0, 12 => 0xfc0fc0000000000fc0000007e07fffff80000001ffffffff800000000003c00f1cffffffffc0001fffffe1e0078e7ffffffffce2dffffff0f003c738e338ccce716f1c71c07f01fffc7ffc67ff3ff4000000000000003f0fc3c01f800000001e0000071fe00001cfe0
  | 0, 13 => 0xf0ffc38fffffffff18e97e0000780fe0000001f8000003bffc0000078fe00000fc000001dffffffe03f8007e007fe01f00f000000f0000003ffc00000ffe0000000000f1fc0000000000000000000000000000000000000001f81f81fffc7f07ffffe1e1fffe
  | 0, 14 => 0x1e3f800fc0000007e07ffffffffffffe000000007c0fffffffffffffff03f0fc3c01f9c000000003c7f00000000000000000000001ffffc0003ffff00078000007ff0e03ffffe0787fffc7f00000007800003f0fc0001f9dfffffe1e0078e7ffffffffffff
  | 0, 15 => 0xf0ffc38c0000000018e97e07e0000f1fc1ffffffff83f3bffff03c07f000fc00ffc03e01ff81f81e03f80000007e000000efc0fc0001e3f800003f00000070000007ff00001f81e00007c0c0000003ff800000000000000001f81f80003c00001f87e0000fce
  | 1, 0 => 0xffffff001e3f800fc3ffff07e7fff800780fe001fffffffffc03ff03f000078fe003f0fc3c01f9c00000000000000000000000000ffffff001e3f800003f00000077e07e07fff1fc1ffffffffffffb8ff8fc3c00f1ce38ce33339c5a001ffe1fc07ff81ff801fe0ff0
  | 1, 1 => 0xffe00003fffc0000fff80000007ff0000007e0000003f03fffffc007ffff0000ffffc001e000001ffc00000000000000000000000f01fc003f003ff00f807ffffff800f1fc007e1f87803f3871c71fc3ff0e31c731cccc63a5ffffffe1ff871fffffffffffff
  | 1, 2 => 0xfc0fc0001e3f800fc3f0f007e700000007801e39c719c666000038ff8fc3c00f1cff8fe3f3ffc7bf81f80003ffff81f87e1e00fce000000ffe00003f03c0f0ff8187ff8007ffffffff801ff807c03c0000000078fe003f0000001f81c01c00000078001f87e1e00fcc
  | 1, 3 => 0xfc0fc0001ffffc0fc3ffff07e7fe07e00000000007e1f87803f3bffc0ffc07f000fc0fffc3fe07fc71c701e0078e71c671999ce2d000000000000000fc3f0f007e07fc7fc07801e39c719c666738b7ffc003c07f000fc00ffc03e01ff81f8000000000000000000000
  | 1, 4 => 0xfc0fc0fffffffffffff0f0ffff7ffffffff00001f81e00007c0c3fffffc00000000000000000001fffffe003ffff81f87e1e00fcfff8ff80f003c738ff3fcfce7f7ffffff87801e39fffffffffffffffc0ffc07f000fc00ffc03e01e000001ffc380fffff80001fff0
  | 1, 5 => 0xffffff001e3f800fc0000007e00007e007f01ffe07e0007803f000000003c00f1c0000000000001ffffffffffffff1c671999ce2dffffff001e00000fc3f00007e701f81ffff00001f81e00007c0c3ffffffc07f000fc00fffffe01fffffffe03f8007e007fe01f00f
  | 1, 6 => 0xffffff001ffffc000000000007fff80007801e39c001c600700340000000000000ffffffffffffe000001ffc00000000000000000fc0fc00f003c700e0380c0070600000007f01ffe07fe000003fc3fffffc0078fe00000fc3c0001c000001e03f8000000000000000
  | 1, 7 => 0xffffff000000000003ffff0007ffffff800f1fc007e1f87803f3bfffffc0000000ffffffffffffffffffe00000000000000000000fc0fff001e3f800ffff0ff07ff7ff800780fe0000001f80000038000003ff8701ffc0f00003e060000001e1ff8718000000000000
  | 1, 8 => 0xfffffffffffffffffff871c71c00000001f801ff8070037fffffc0078fe0ffffffffffffff81f80000000001f87e1e00fceffffff0f003c738e338cccffffffffff87801e39c719c666738b7fffffc3c78ffce3fcff3f39fdff81f80000078001c0701800e0c
  | 1, 9 => 0xfffffffffffffff003ff00f8078000007ffffffe07e0000003f03ffffffc07ffe0fff0fffc3ff9e07e07e00000007e0781e1ff031000000ffffffffffffffff000071c71c07801e39fffffffffffffffc003c07f000fc00ffc03e01e00000000000007fff800000fc0
  | 1, 10 => 0x3f000ffe1c07ff0000f00f800fffffffff00001ffffffffffffc0000000000000ffff00003ffe0000000000000001f8000000fc0fffffffffffffc0000000000007fffff800f1fc1ffffffff83f3b8e38e03c00f1ce38ce33339c5a07e07fffc380ffe0781e1ff031
  | 1, 11 => 0x1ffffc00000000000001f81ffff0e03e000000007c0c7f03f0000780000000fc000001dfffffffffc7f07ffffe1e1fffeffffffffffc003ffffff00ffff800000787fe1c60000000000003fffffc3c00f1ce38cfffff9c5e000001ffc00007e0000001f000
  | 1, 12 => 0xffffc0f01fff83ffc3fff0ffe7fe07e07ffffffe0000000000000000003fffffff0000000000000000001ffc380f8000000000000fff000ffffc003ffffff00ffff8007ff8000000007fe007f83fc38e38e3ffffffffffffffff9c5bfffffe003c7f00000000000000
  | 1, 13 => 0xffe00003fffc0000fff87fc7fc078f1ff9fffffffff3fbfffff03c07ffe0fffffffffff9ff81f81fffffffffffffffe0fcefffffffffffffffffc0000fff87fffff80000000000000007ffffffc003fffffffffffffc03fffe000001ffc00007fffffffe0000
  | 1, 14 => 0xffffc0ffffffffffc3fff0ffe781f81f800000000000000000003fffffffffffffffffffffc0001ffffffe03f8007fffffffff00fffffff00000003ffffffffffff800000000f1fc1ffffffff80003ffffffc07f000fffffffffffffffe001ffff8007ffffffffffff
  | 1, 15 => 0xffffffff1ffc73fe33ffccff17fffffffff00001fffffffffffc3ffc003ffffffffffffffffe01fc71c71ffc078e7fffffffffffd
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249249a9a40882dfe89000bffb71c71c0f813e39c719c666738b7fffffe2244892924a92aaa52616db6dbfffffffedb7a4aabadb949249244489127ffffffff00007ff800790fe209f921ff807c93ffffffefeddfbef7fef7bbbffffffffff536a5595bfd5b5557ff6
  | 0, 1 => 0xffffffba97665bdb6bdeaafdbfa492490000000049216d5514918000001ddbb76d6db56d555ad9fcf2001640c8827a4873801f24f6db6dbedec99a7ffffffffbffb7ffffffd4ff32dfdb5ffd57edfe492493fffffff4925495550912db6db7dbd9334edb7edfff2db0
  | 0, 2 => 0x6db6db00000002db6adaaabdbb0000002b256a9a900a92aaa0026db6db7ea7f996feda6d403f6fffffffffffffffedb7edfffadb9ffffffccd9b36fffffffff9498120120109204404fe0480017f1adb6db6eeddbb6000000003fffe492493ffc81107fff92001fff6
  | 0, 3 => 0xe780003206441392439c00e927b6db6dfff64cd3fffffffffffda0820817d2bf5d4925495550813f81f80427c7f013f87e1e05fceffffff8891224a492a4aaa949873cf3cdfd33e79effdce667fffedb6db6a6d4ab2b7fa24002ffeddf600024048827a487bc01f24f
  | 0, 4 => 0xffffffa9bf3fcadfebfafabfff5b6db6fffffffffffedaaafffffaebae97d2bf5dfffffffff9c5a001ffe1bc077d81b7801fe0db0efbefb1a026453db6bdeaafdbfc924920909b32c000000002002524924bff90220492592aa909016c96c9536a55913f8120005fc6
  | 0, 5 => 0xe78e783f267cf39ff39ccceff7edb6db666cd9b7ffffffff800000000000000000249024000a48dffe00124268827a487bc01f24f145145a0b502880000000018e95b6db6c4489125249400004a4c36db6d8006fddf0000dbffc0013ffffff3f26fcf79e779dddef3d
  | 0, 6 => 0xe7900012024413d2439c00f927f7df7dfff77efbfffffffffffffbec001482b104fc90ffc03e49fffe001642e8827a487bc01f24f249249888000024928000094986db6db2b2dfbbe900bb7ffa0025b49b4995b2669ffffffffcbf8cdb6db68891224fffffffff7b76
  | 0, 7 => 0x6d26d2656c99a7ffffffff2fe336db6de6644893ffffffffca4c09249248490220b7fa24002ffec492493f5080007f6d12001fb76efbefb1f027c73df7bdeeeffbfc924924fc9bf3c8208822221027ffffffffd4ab2ffffb6aabffedffffffbfb7fefedb7edfffad39
  | 0, 8 => 0xfffffffff52acb6dbe4aaad6d848dc8d909f1fc12254952d492e00fc0ff7b0701fd80f03c3f40636db6db3f26fcf79e730889ef3d000000606c818430c431110861124924c4456a9b249492aaca4e52492491122449ffffffffc0001f81f80aca1c46a522c8b4a8901
  | 0, 9 => 0xb6d000f21fc413f241b500f927ff27f27ffffffedfebfafab7f3e40240195fafe94925495540911ffffff3526ccb7b6d7bd55fb7f000000056019a404940055024077c00009012209c921ee007493edb6db7fffffffffff6d557ffff24924911224491248120005246
  | 0, 10 => 0xfc0900213e3f8096c3f0502b6771c77d8f813e39c79dc67773cf7fffffea6f4ef2b7fafebeaffec000000425c3b012d8360a056ceefaefa7f6efdf7ffffffffeff7fe07e0109b1f404fe1e87017f3bfdbfd884fffff27f0ffffcbf9edb6db711000005b6d5b5557b76
  | 0, 11 => 0xdbfdbfdedbf77f603f6fffd01c924924909204416ff448005ffdbffffff7b4789fda4f93ebf5262000000ac81806a40280a0a8001fffffffff77efbffffdeeeffff924924cfc00401e79c40007bcd0000000849022025b024000ad8dcf3cf23e04f8e7bef73999ff7f
  | 0, 12 => 0xfc0fc021342a809fc2d0a02fe37fffffe66cd9b7ffffffffca4c36db6db7f6ffdfffffffffd0813ffffffbfb7feffffffffffef3dfbefbe1f137e7b8e33ceeee716f1c71c0fb13efbc75bc66ef3ab5b01b0084b066027f0fc3c0bf8c4924937f481107bff12001fff6
  | 0, 13 => 0x492492646c91a7ffffffff08617f2000790fe208d921fa803493fffe492a6fcff2b5b0fe942ed9dfffb6de43fccb7e487ff55f24f249249fba40883ffe89000fffb480480109f1fc0024090280122249249222448920000000000001f93f93fffc7f07ffffe1e1fffe
  | 0, 14 => 0xb40b40213e3f809fc1b0502fe7496c96cd49b32c00000000680e7ffffffffffffffffffffffffff249249537e7f90090240a00488000000000ad534000125550004924924fff2645bfffe4a82fffdff0090084f832027f0fc000bf9ddf7df6be95faefffffffffff7f
  | 0, 15 => 0x202400800000000008617e97e932bf5fd3ffffffff97f3bffff03c87f984fed0ffe83f69ffc9fc9f53fccb37687eb40db4ffc0fc0213e3f809fc3f0f02fe7004804ef600001b01e0000680c0000003ff902204925000010901f81f80427c5d013f87e1405fce
  | 1, 0 => 0xfd2fd2213e3f809fc3fafa2fe77ffa497b2fea9bfffffffffc93ff27f26a6f8fe0b7fafc3c2fffc9249248891224edb7edffe0000ffffffa9bf3fcadfebfafabfff7edfedffff5fd3ffffffffffffb8ff8fe7e0df1ef38ee3b3bdc7a000db60ac033481b7801fe0db0
  | 1, 1 => 0xb6db6dfff52acbfffc9000fffb124924fff20441fffe48007ffd9249248002b54d0000dbffc0012000001ffd9334a492a4aaa8480000000720ec411b241b5006927ffb7fb109f9fe44fe1fd7d17f3830c30d81b20611c731cccc63a4db6db6c0d9030df7ddf7777bf6
  | 1, 2 => 0xfe4fe4a9bf3fc89fc3f0f02fe76db6db4fc9bf3de79de777210278ef8ec7c09f1cf38ee3b3bdc7bfc9fc8427ffff93f87ebea5fcf01b01bdec08027603c0f0fd0187ffc927ffffffffb6bffaafdb3edb6db6a6fcff2b7fa6c142fffdd81d80425c7b013f87e1e05fce
  | 1, 3 => 0xfc0fc0213effb49fc3f5f52fe7b60360109204404fe1685017f1bffc06fc87f104fc9affc2be4ffe79e793f26fcf71c671999ce2d6db6dba9ac1982dfebfafabffb7fc7fc0f893f39c799e67673cb7ffe493ea7f996fc90ffc03e49ff81f8000204400120481400900
  | 1, 4 => 0xfedfedfffffffffffff5f5ffffffffffef689125b49f25556a4c36db6d80044892000092aa80001fc9fc8427effb13f87e1e05fcfef8ef81f027c739f73dcecefb7ffffffcfc9bf3defbdef777fdffffc0ffea7f116fc9affc2be4fe4da4dbffcb91fffff92a0bfff7
  | 1, 5 => 0xffffffa9bf3fcadfebfafabfff0007f206f01df606ca007a836024924937f6ffdf4925495550813ffffffffffffffdf7fdfffefbdffffffa9bf2ecadfebfaaabfff01f81fef608025b01e0505680c3ffd24bc87f104fc90ffeabe49fffedb7e43f8827f6d7ff55fb7f
  | 1, 6 => 0x92492400136658000000000004fffc924fc9bf3de309e722798352492491122449ffffffffca48d249249ffea5592492800008480fe4fe49f937e798f13c4e467868005b686f01df606de002a836c36db6d8006cdd20000dabe80011249249f53fccb240024a008009
  | 1, 7 => 0x4924920000000000024aaa00007edfed909f1fc16ff5fd7d5fffbfffffe2244892b6dab6aaaf6ecdb6db600000004925495552930fc0fdb213e3f809febf0fa2fff7ff800790fe209f921ff807c93c0b40b77b0701fd80f014174062000000c0d90308410842220080
  | 1, 8 => 0xfffffffffffffffffffffffffff5d75d2d057229fdb5ffd5728b7f6ff6c84f8fe0b7fafebeafffcd80d80000000013685a1405b46e79e791f027c738e338cccffbff7df7d8f813e39e79de7777bcf7fffffefefdffef7feffbfbfffff81f8002247c011e0781c04f0c
  | 1, 9 => 0xffffffffffffffffffffffffffdb25b27ffffffedfeadaaab7f3fffffffeeffff6fffafffebfffe03603600000004805014152030db6db6ffffffffffffffff4244f1c71c0f813e39cf39ce66779bfffc927ea7f104fedaffc03f6fe492493dbc81107fff920017ff6
  | 1, 10 => 0x3f024dec1c07f60140f05d000b6db6dfff20441ffff6d557ffd89249240000000b6da24002f6ed681680426855013f8120005fc6b6db6dbbb76ed800000000d6dcfffffff6ffdff7ffffffffdfffb9e79e67e09f1cf3cee3333de7a036036ac81806ec0781e1fa031
  | 1, 11 => 0x924924001bf77c000125550004816816cd40a02c00000000680c7f03f00807898026d0fc280b69dfffffffffe7f97fffff5f5fffeffffffffffeedbffffffaaffff882082505a81440000000000203aebae87c09f1ce38cf3bbb9c5a492493ffc81107fff92001fff6
  | 1, 12 => 0xffffc0f33fff93ffc3fff0ffe7ff27f27ffffffe96cbb2faa3624000001ddbb76d4925495550912048049bd8380fa40280a0a8001fff249ffffcc93ffffff00ffff80036d8000000004940055024c3efbefbffffffffffffffff9d5bffffff537e7f949b56d5f52db8
  | 1, 13 => 0x77640881b6d490006b637fd7fd3fbf7ffbfffffffff7fbfffff4bddfffedfffffffffff9ffedfedfffffffffffffffedfcfffffffffffffffffffffffffff92492480000000000000005eddbffedb7fffffffffffffd57fffe924925ffd9334ffffffffe8480
  | 1, 14 => 0xffffe4ffffffffffd7fff5ffe781f81fc440802520140505480c3ffffffffffffffffffffff5b73fffffffdbfeefffffffffffb7f6db6db44489127ffffffffbdbb6c96c932bf5fd3ffffffff81223ffdb6fc87f104fedaffeabf6ffffedb7ffffbb6fffffffffffff
  | 1, 15 => 0xffffffff9ffe7bff7bffeeffbffffffffffeddf7fffffffffffdbfff6dbffffffffffffffffed9fdf7df7ffddfbefffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 252 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 252 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 252 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 252 then wireAt i else 0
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
  | 4 => 1
  | 5 => 23
  | 6 => 197
  | 7 => 1052
  | 8 => 756
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x5329849b
  | 5, 0 => 0xfe699f66fe686909fd12c317f933a019f20c7308e684ed9cde3d848ac35cb804a857740ca558d3439b33b132936d27ea862c00b35ddd804c436c311436b27f483458354e2e9d16f924af20da130d23ac0f7a649207b8439e058f961a
  | 6, 0 => 0x4ec8d25b4ebfab854e70b7f34ced89d04aa748264933228748de3baa47f65bb947e17a6345e81bab446364a84317be4041356e673fdaa34d3e2adf183d7c0c7f3d7357763d5f8d3c3d5666663a6c1e9b395c42e538db27a83831d60a37464a0736fbdd8e36783544362f395535f68c58341972ab3168863e30de5e8b2fcc29482f84db582bf2ae1f2aeaeba626c890eb2522573222bfe61321b11b4a1fa163da1ec117201cb26db51bdff5f519e4157819d73bab186a9c541509a07214a2ced413df903c13ba53d51331168311a722e9114000a210f13d1310ccefa80e4050a60b2345cf0a33eef809418e9d076e9b6e066c56ba03a05b530331bee301560e4f
  | 6, 1 => 0xa5cdff66a5297a3fa1abe264a008ba1d9df45a5a9c4451e29a3d456096d88be696d7d4fd938770c7902516318f8ff5a18f2fbea38f2f07ba8e0045088ddbf25788666ed7885f67b6882fe9dc8826c30687f2ccaa87a639c686aa302a86051dbc83f943bd82fa8e6d819617ea814891e48049ff677f3bcdf07f1a7cf17f1095c87dc679847c69908476f6229775e68433749bd89d71c99b317198ed8b711539bd6ee0ba486cfce09969de1ae367b98d3764d8650263b00b9861b6bd76612752205f7df2f45eaa8ee85c75f1265c1618795bbe979e568886ca566878c855dbd72455cc16925415ca5b538807635355aeda518cc2e750dbefca501687d44f8a47a6
  | 6, 2 => 0xf862d6f5f85b8644f705bbb1f5834414f4e1350af3b4a471f3a6197df13e3b36f0e07929f02e465aee5c1703ee0a9ba3ede87bc8ebfe8095eb973a3aeb829b01ea49dfcaea21abb7e7fb1037e7cafcc5e722fecae58f2ec2e278de74e052a7dddf81b664de6801b1de5ae1c1de40d812ddf85de3dd74217bd8655979d7d8e921d60e8205d4f4c586d10f9955d07de3e5d05875c8d01f3af8cf39a731c929f96fc896d624c6e64333c66fa402c1c67f37c16660d8c0023525bfb60236bfb1b562bf6c353dbf4876f1bb0b7d23bb01e2b3ba423703b9b116e8b74bba70b498433eb1cc8feeaf8a68baadebc6c8ac117199aaca58e6aaa909efa82da27fa6b2ebac
  | 6, 3 => 0xfc792e42fb046958fa045c7af9bad62ef8c0646b
  | 7, 0 => 0xd03cc140cb865910ca660d80c51f0e90c3b8f3e0c18f2de0c1013f00c0f1ef80b5dff560b4e86960aec1de60a731c6f0a57795009e145440975d7d2095ced4b0926b8190918394f08a4247b0891d3ec086fcdea085e96e2080ed28007a961d3079798d6078f1ee8070f91450703f3cf06931115062a64c905f4b6be05a9839f059368410536ccb80508f76c04c274a204b3b9c50488472a046c56c70439375004311bd203a05b5303688d65030e74a702d6b59702bf725f02af43b602a5da0702884e510285c8da0218019b020c792f01f65bcb01c5f35901701e9d00e7463600e3454100ddacaa00bd3370009cca1d006fb306006f4674005a07ef002483ea
  | 7, 1 => 0x19edad7f19011df918fa93691874ded0185335d21813dd1218017b2e17bbf6e51749637516d5794f1683187b166030cc165968a3162e6cfb162a77ff160187df15c435b3158a5a4a1581e159150e0c8d149189b6146759381447746a137d159a137367a5134c178f132f3bae12b5d2ba124f981e124b489e12456c1d1243219912373fbc12344f2212210860120d0f3e11ef46d711bc74d311a3e9221164664f11523d8b11191dab1101aadf10d0e74110b8574d10811720105fae6e101329a20fe8f2f00fb2c18e0f9bb3750f6354fd0f5e160e0f544ec70f1f23940ef32bf10ed0b87e0eb85e880ea00bde0e3a65150e0131d90dac57240da8d0900d587794
  | 7, 2 => 0x26c7b7642680b93b267858ab266ac8c325ba81a22586f8f4254634032529384d252081eb24dbb8c024d2d63e24b64aa32490f636247d0fd3240f7bce23f4142323d89a0723a126b023977c0c231266172303c0fb22ee67972270a70b226f8be62239875a21ef650521abed4120e5525020a24590208cfc252086e9f0205b4efb2014f6c61fb48d941f989a2d1f951b0b1f83d1e61f732c101f39f1401ef4430f1e9177aa1e545d791e509fbc1e502afe1e4bb9171d9d66c01d1043301cbc460c1cadccc41c71e4881c2ddfdb1c1b4f211bf5e1041bf30c731bc4a2331bbca6341b61e0a31b37b0251ad7126d1ad6e1dd1acd78dd1a43be921a4307a919fed26a
  | 7, 3 => 0x34fe19b334ee810e34b1ebf2348a55733449c64133a2557d3347b6d533472065331534613300750432c06a06327c845f32607e9c325712c7323c2d9e32041ec831d1f65631b8a78d31554b2230f2eb1130e893b330e7574830be63353065364c30166e86300dcf042fce003c2f9746aa2f890e292f6d5e252f3605002edc79862e67ae092e51cea52e516d002d5eedfb2d3c4e342d13142b2ce16d0d2c70379f2c0bc31d2bf013192bb5200b2ba14e5f2b87e9732b6bd6b12aafe87f2a887ea82a84f43529ea6020295b615629529a61293a71f929118cb728bfbbf2285584aa282aaa3b27e6dd3527dc8a7c27bb9ff527805611277ca5ed273beb0a26c890eb
  | 7, 4 => 0x448c1b35446036eb44557dd64434ab204410d9a143f8f18043c02be142d1484942c0cfc5427466a4422c28b8421ddd714173eeaf416478b34158701540b0f8cf40adb8bf405f465d403878c8400f8be33ffb2f713ff50f153fe06fdc3fa462ac3f6c34e13f61959f3f48fca23f4384b93f0ca2f23ed82e5f3ea0d5ee3e8956f83e7a741d3db910c83d6d90453d5666663d459d153d306db33bcbb1963b989cbb3b56b80b3b4aeb913b29b0c63ab1f0823a9d51493a6dfa2b3a6769953a2e785d398866643969f3d638fe7c863862d5173836422537ffac0337754f5e36e9b4de36c2c61036b1bf2b36a54b323652973f363db5123521c3ed351f4d2535179ab5
  | 7, 5 => 0x56d087e556c64e4356b5173b56875f765628aa9c55e5f96d55d15a3455645e6454f0ea9854e2d8f7548765b6547a41505476faa353877f18530a146a52f9014652f635d452bede43522f72ed51bceae651b78641513ee17650ffbcde50bcc399508cb8124f27baa24edfaee24ec417a04eb01f0b4e50438c4e04f6154d3320ad4d2392674cafc42b4c39fd774becba3f4afb74aa4af6c6034add0e754abd17144966a7df495d7fa1491380b0490a59da48ce6b284819e6114803ee5847a1cc1a47763c8c4763d51246ec3db946aed44446533b7a46343317462bf693462bb23745f0d75245c7f05645a8854c4567e38b45553f884512d066449610f044902830
  | 7, 6 => 0x637fdd1c62fb681962d50a1d62d1bbfe62ccf2c462a1485e629e25816279d816625362f7624bcccb61c90b8661b2090b61434150611354e86105ed1760c2b5c860c1d93160ad96c66008f1465fd6dc105f57bf115f2c42f95ef28c9d5ed797795e91c3d35e84028c5e7eeda35e3f459e5e0d79de5e0501665ded0e415da342965d6411ef5d5b06ee5d448e255d2738d75d2251fb5cb9cc0e5c64ed535c34b5515c16ec3d5bb510a95b56835f5af3ee065ae63bb05a7d058d5a5319465a25d2055a1bbdbb59ddbbe259cbb913594ea54059307d9c58e63e3958bfacda58a4eb68586024035801c42a57e3f66c57b3b768577907a6573d22f1573ac32c57070c4f
  | 7, 7 => 0x770b5dba7708dc6a769aab27768856e2763e52c07604072c7567283f7514684f750cc31e7481c603743d0d7a73dba243729972dc71e38252719afeef7168e67070abd6ca70833a4e706e7105706079156f61bd9c6f4ed3d16f4873c36e80cff66e0f47026e05440d6df680d76dd17aba6d8cde636d71b1516d6ce8176d0af16d6d08985e6cb680176b828e3b6b7f01cc6b5988376b04a4196af397156acca3e369d17f0b69cc384c699281f069840b4f68825ff86861f127681828b06810f87c67f50e0767d1b34a67c7435b678eeb5e678a283067886c836770f194675ce0b8673ef0156604f7c465b64721654c0fd9653df486650594a464e4a61b63e0daa3
  | 7, 8 => 0x842ce8478422344c83fff40483e2b03383d5cc5e8395fa128341da2383374c6b82e821148159c9f0812d36fe80ea673580b9fb4580b06233809a22398094519480833c86803e2e71800a23d0800721cb7ffcc4f07f570ff07f48c0817f16c98d7ed6bbf57e9f91a07e36f1407e1fadf97e1641fe7e0913087deab6337ddc08ac7d7fd5b67d4e079d7d0d2faf7d05f17a7ccf0fb37c6800e47c5a822b7c27f26a7bf5e21c7b4e07a07b4d9d897b34023b7b2ffd067b2246947b0d64677a94adbc7a05a1ee79fe75a079f6d08479a807f879802c0d797f781b79739b36796f77757904a62478c3b67878975718788f0fd978645c807856e101783066ec7713c9a1
  | 7, 9 => 0x96a08176966ae86f95ccbce59539aad9950e478c94596daa93dbdd189393c6f59258c13691bd621791890b869181ceca913ddb9f9126458f9117501e9113a2ba9110daea90fc68cc90faa9729085ce4d901e67d38f7116658f342abe8f203fe48eced4328e8f709d8e441ff08e1bccad8de4625f8dc0fb368da787ef8da333cb8d4c72af8d31ab898cd24d598c29a43b8bd8affb8ad60a1f8a6c67b3898c180c8986d4e3896d434e896c9c9e896ab4c8887f83d58863d3d18850a225881bae0987f5ddf087ef607b86d2dcde8698f625864f6fe9861c2e0f860a47fc860989d785c65b19852758b685082156849e6af38494ef12848f9194847892e4846c584a
  | 7, 10 => 0xa5c2b2c9a5b7b460a5ae07a4a5297a3fa5151a39a4e4364da4dddfcfa4a9a228a46037bda3fbf24ea3e230dda3120dc9a2d4b0bba2b7fc6fa2a2bdaba1af4b50a189e56fa0649b20a04cf94aa01da061a000b1c99fd0e7a39f6208409f25729f9ef5815a9ef1b5419ee8402f9e40d3f99e36d2649dede79d9dbfc3e49d693aad9d46d0fb9d3b690a9d2c109c9d1992669d09b6859cec36ec9c5cfa4a9c5430949bb745719b25c3a09b11dea19b0e5f319ac265ae9a63a1d99a552cae9a53094c9a018e7999d39a8b99c2e0bf99a42e6b998be164996a544a993a630598f1a51d98e5c7fa983f724e97bb0c7997acbdb1979656a297111201970a5a1796cc2a19
  | 7, 11 => 0xb89c9b0fb89a4bd5b7ae08a2b78a7264b777c4cfb745e89db72f2cf1b67ec999b6149251b5a4d64fb58526fbb530286ab48a66c7b398956eb3199e44b30c7f63b30ac071b2df2d80b26e81a5b2451aecb1f69d32b17be717b15699afb0e010e0b0b93c27b07e5a4db050b63ab0420868afeeef04afae72acafa095e0af9c5338ae999dc1ae98a93cae8f5244ae5f719fad6b800cad5428b2ad269335acde8e7dacc4bd5cac9d4b7eac93430fac92ea60ac5bd2c7ab951a5aab4a57d0aa1d5a1ca9ec8547a9c19100a8cdcb30a84df81ca84c7657a8093000a7e5dc3ea778ff00a76b286fa749462ba70ff54ba6d67604a6b6a45ca6971700a6563c48a651fbc7
  | 7, 12 => 0xc909674cc871f6cbc861f688c83d4fd1c8341cbfc806fbc0c7185bc7c627700cc5fce653c5e376ecc5baed76c55a2a10c5032ca6c4ffd09cc498f55ec43be9b6c439c78cc345d5f9c3376a2fc320bfdbc25ee56dc21db6f2c1dcdf04c18604b2c1609695c15ab574c1275bc5c120a13bc10ff2eac0e45179c047c27ec041c7fec03691f8bf852fe2bf55d6cbbede166dbe5ac951be3befbebe32d5b9bdd6c696bda6d551bd816734bd7b3ee4bd67066dbd5007a4bd482c64bd343ab3bcb499b3bc62989dbc1796e1bc0dfd92bbd88bbfbbacd4a2bb424277bafba5bcbace1b3bbabe8c3aba700658b9b84eddb9889b00b9279b05b8ff66f2b8f8d12bb8c6f41f
  | 7, 13 => 0xd8571898d7ef3692d7e235f8d79fc674d796074cd781251fd7547389d74b9fccd72631afd6ecf6dfd633f60ad621e117d613055dd6076318d4fca1f7d4ce59d2d4a41cafd46a395dd44b26c6d4472276d43ee6d4d42cda16d4123b35d411b917d409145fd403da13d313fa05d2fd7436d2f57a52d2b771aad29bd30dd28a48fcd1c1d359d14c61b5d0c7655fd0b0ce32d07c3b97d02833bacf8fac33ceee1968cebd4ff2ceb9c2d7ce7c4248ce568438ce143b7dcdb5eb8acd955fcccd745317cd6bcaf0cd679067cd3d5fe9cd34dec0cd338326cc496e56cc493475cc218056cbedf5bbcb8446cccb761153cad6874bca9d12e7c9f7080bc97a315fc9586994
  | 7, 14 => 0xe519b546e4ae3a4ae482eb0ce47c4251e453c108e3e75bade3e115d3e3e02e5be35cd5d9e35afae6e2e25028e2dbfd61e2a2270fe29b2344e2269ec9e21090ece20e9720e1db0a1ce19c86b9e1366727e11b01c6e0ec539ce0cf0ae9e01c9ac7e00806dadfdf8bdfdfc005fcdf6f9a27df3fcc79df2f56a6df0df2f6decb254cdebbf3e3de6cf44bde495e59de23db54dd5737c6dcdc3decdc9f5b07dc8abbcedc713916dc1e7956dc185a64dbef145fdbc2816ddb8b9fa6db620d20db33a2eadb126aabdae8fa02dad63e3adad0c3dddac56bb6da576289d9ec8cf9d9dcd24ad9d3ab74d9c529f5d9b8e341d969bdaed90dbaecd8c02ba6d8b85eced8ab8c6d
  | 7, 15 => 0xf766e720f75ce064f72cb833f71cb87af6fc0241f66e5f27f625a9cef5fd26dcf5cfbdb3f5cda1f4f5aa601df4e3d6c4f4b1b0cff4ab13bdf494a606f4668ef8f431bfd3f3c3f0e4f2d34b1cf29d48ebf264f621f25056e8f2164f00f1e1f86ff16413b5f148d0fef0f93e04f0efa983f0e53804f0a226bdef237065eefdf988ee9f484bee5db8d9ee587d50ee573222ee232b98ed9e5d65ec809f2cec319ce4ebea2dceeb9028f0eb8d1f50eb8a2c20eb5f082aeb5b6847eb3b1900eb31f22ae9605b10e878840de84f7ceae7e545a2e7e1bd1ee772088ce7583973e73c13c8e6b84fb7e618b202e5fe8281e5eb0704e5d309aae5661d35e5544c43e54b256d
  | 7, 16 => 0xffb18372ff6babe3ff487173feff169ffed01455fe172c6afde20363fcef2995fccf5712fca4dc33fc792c06fc64b55cfc5978d2fb993357fb694212fb3c0fc5fb2c27e1fb10c087fb0763e3fa82cad5fa73d564fa4d8e88f8f72775f8f19e41f860be5ef7aedcd5f7ae3510f7735c5e
  | 8, 0 => 0x1795e897168f19c115ecdf7b15c9f8f41519c452143b447a13f1825713d5d6711398ef5013741cbf133beb4813172ba712afea60127e084311f56dd811aa665d11a74fbc1134d98b1133706110fb98ac10cf47f70fd78a7a0f597a970f3fa5900f3ad1d20f0eb80d0e0815b50df8ccb50dd52f760dcb36fc0c96cc030c773f860c5d09e50c0d30c80b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a0a39349c0a332f510a165c04089092cb0833f08107db97c8074f616d074f5184072b4421069910f8068a02260650719205dedabf053879fc04d926380449746d02aad2c5029f3d0302364b0c01dbcf0800e34df100ddf2a300274461
  | 8, 1 => 0x2c54b4db2b7606152b6edaf12b61d0852adb030f2a7f57d22a709c152a4383fa2a134ad929c14690299e18fb298a64c92946da27292cd5a028c93b4a27b71d74277001772629e4ba25c7729b254a64ef24ebbc02247c3e7f24792cd82406283b23c8f7f12337f35b22a83ace224ab559223364cd2192b39b216a7a5e20e98c7920d53b2f209f6777207f55312075887420413c611f6c42e51f598dcd1f233dd11e1533201dedaf2f1d6cc1251d29cf891d2594431c4f9d401c4f95081b7a5e6c1b3c369e1b23c1681afe2ed51aea0a4d1ac0a6871a19358c1a18ad0219dac72519cec221198c7073194af0fa18d249fc1884162217d0b1b817beeb92179e9253
  | 8, 2 => 0x41063c8740fbaa5140cb0052404f1c0b404bf1994005044c3ff68f7c3f3c68383ef803273e95daab3e8e344a3e70b6583e26646d3d79f0be3d5b38783d4653de3d421e443cecc7523ceb48163cd658e83c82caf53c6a999e3c5548163bef7fd43ac240543ab903833a5d6d8d39b5888339a40a08394fb8b4394f0793392c4c5d379bce51378e462f37839df3375cae6736b8da2f36703f89360b263135a63ddb35758c3a353ad8eb351f28e73517af4534f24128340a2dc33380ffa73281b02f326090e23242a89b322fe9df3157935130f8a7682ee480802e8161812e5e87332e5ad0f42de250752d964cd22d616a342d3e919c2d194d4a2c70379f2c6d94d3
  | 8, 3 => 0x57b36da45709eed657071c3856f6dacc56cab36256bc14ea55802c5954faa4b654c439e754b439e8547a381d536d36bc52d9dbb352bb119b5288adbf520cb61851fdb13b51e8ca485169f3c250af687a4f47666b4f3dc68f4f23b3f54d654bd94d1f0d0a4ca88dbe4c976bcf4c5ed48b4c3413564c197ce34beff0934b8bd0864b68370a49c077444982a83a493fdda9490f85aa488128734875c71448729a87485d335648262bfc47e83f4847aa8650479b573f4732c7a14719203d467d24f3465f8381460f7327455186bb451cc42c44bce07c44a1f9124424224d43ef3faf43cc671743007ac44273a13c4231548841ee016441bedf3841579f7d41270551
  | 8, 4 => 0x6c7230226c3fb0cc6c2af9786c21c35c6be59fe46b6945db6ad2bbe86a43e06669dfb63469a020e9698745fb696c7d4d68cac957689a8b93687be4eb686b79bd67c38335670c27f966ef4261668492776673a3f3661c891c65a9e554659bd6d4658d4dec6589e6d0657e3cb1650d0185649c97a1640b0b2163e72fb763e0daa3637cf86f632cf898630cd1b0623d59bb61ea5a3f61aab76f616e6cfb611f4c95610435b35ffebdc45f0070025ed797795ec4e5225e46c38d5e39d9dc5dfdfb1f5df314645d9313835d16d8ca5c2d31435bc117205b642e405ad63cb15abc8ed05ab1743c5a9e160e5a07587a59e10fc758d9d41758d3deb9583fe4dd57fe302e
  | 8, 5 => 0x7c493b477c29ac4f7bf5a68f7be224367b560a617b2665c67b0410d47ae5581c7a915ed17a72d5957a4f05177a32246e79eac4a479e4cdcf796de2c7781b5a2d77e7dc9d775fe21d7703944876f5200b769239d8767fbeac7656ba3b7610422375e3473375a3384475835276757993917546e97a75460ab475001a6b74b531aa74a1af3c74a06e047433b9e77432ac4a73f2d57473d6544573c806ee737eae2a7265fc27724be98d723112c2722f1a60716e180b712eded3709007b3706ee5426ffb47d66ff842d26fe334a96fc605806fbcfbd86f96aa0c6f18262b6efb5b9c6ecdba586def1a866dc9ac696d9071996ce1db266ccba2d86caaddd26ca5b774
  | 8, 6 => 0x90bff9e990bdf7529073265d904481bd8fd5b8278f532f108f50254b8ed83cbc8e53f6198e51afca8dbb17a38d9f7cfb8d8d8c8c8d7050208cf9d90f8ca08ee28c711cae8c564a1f8bf9ac1f8bd5dd3d8b44b64e8af104c38aebb8cd8abc432d8a80765f8a31c075897f98c8891d8b73890870db88f3d1a288d9bf0887d44ae6879cb8be878f7c00878bfb77873abcfc8635074885a5fba685618e7785096e7584a4eb09847d64f584515c62843c7a3583f51b858335bccb82af41db8245fc6c81c436db81825f168160916380f8674380bf2f298059a2527fd0a08c7fb76cb07f3218677e66cd0b7ddf8e827d7af2fe7d6c23487cd1c3137c5cd0ed7c513942
  | 8, 7 => 0xaa8f5ebaa9dcb0daa9167427a8b166afa87d0737a854886da8249728a7a52599a787170ba7325707a6ccf1cda693bdeea5e1048ba570bcdca54897d8a44f8f04a445f1fca390573ea381d7eaa2856c09a2801d8da1f93924a1798e489fe86e8d9f796eda9f7083209f665d639e7fde839d9b0b2d9d88b8ae9d7dd3be9d5b548d9cc2dcc39c702a6a9c2db8489b2729919af4a6149ae477109a6fb1559a24df7599563c299953801d98a02c33980b9786973ed5bb971b0b0c971576b396bfd52d96207c3895f6170295cf9faa95b644f095a5e4029575775e94964da393ed392e936e5d7d92e0a5cc92b76c1d9223913491b43b41916cbbed913ca0a89117501e
  | 8, 8 => 0xbf344d4bbeaa9bedbe46a967be3cff8dbd930d4dbd29a123bcfc50b1bc61b383bc493651bc2f8825bc25a7b5bc234ea6bbe65413bb004d94baf6b536bac7e909ba6412eaba5dd02cba193071ba0fad65b94a71c2b917cd8fb91526ddb8d96746b8a6039ab87c35b6b7687b7fb7304f88b6e1f9a3b6b87180b6074455b5f3d32ab4b78cccb428e0a8b4005fd8b359fd8cb30751c1b29d1a79b1b9b89cb1835a13b12b8a76b0ba412eb0a24d24b074c118afe6373aaf18598aae13f666adeac070ade478c5adbaaf93adb40031ada8e087ad59fbe6ac905a35ac4113c9ac36fad4ac0707d9ac03c689abd6dc81abb18747aba72f48ab8343f3ab2d49f4ab24231e
  | 8, 9 => 0xd422d79ed4029aa7d3803890d3261dd9d2ffd68cd2ef3c3dd18f0176d170931fd136118ed134612bd1300d07d0a04b2ccf2bfc21cf1e1ca8ced9bcdfce88a557cd9824e8cd75390ecd087d4bccf611f9ccc2315bccaea0ebcb82b72ccb4cccc0cb0bf4d2cad798a1caada87dca61dc07ca5fb61aca247a61c9dc7472c9a9074bc9723d2ac93813c2c8df9adec8b37184c88e04d1c85c2247c8200e9bc8056c20c7b2b977c78ef939c77f12c8c749d4ecc6961c3bc5abd254c51ebd74c4724e40c42f1e97c401c7bcc3c94e1ec35c2706c31a71ffc30c1d85c2938dd3c28895cfc25b793ec23db30dc2054b3fc1d0a481c1c961a3c1c7c6d9c1a17268bf932072
  | 8, 10 => 0xed4cb68ced407379ec49cb77ec06ed34ec02065ceb9a0147eb937f53e9b49d18e9b0e5b2e98d012ee9699c09e955a311e92179cde90c618ae8b74285e7b46f4be7919837e646e807e642a797e605e7c2e5b9d19ce5b3348ae59bb07ae567925ae548998ee4f1973be48b24f7e3e7eb29e39c45fae37423f2e2b31bb3e25122e0e1daa23be1b418c1e05891e7e052c65fe02ff8c6dff6d8e6dfdc66f4df7e4a35df632782df3590d5df3041e7dd4e61d9dd32efe1dcdb46dbdcae7700dc400327dbed03a1db9620ccdb22e5a3db194a79da3e4308da3bba91d9d02d79d980a4dad965f631d8bf007fd8a058a1d85ec19bd66298f4d5a17579d4950c5cd46d5c29
  | 8, 11 => 0xff8a339aff4ee851ff42f187ff27f417feb4916afe9888c1fe4a5a22fe120a71fdcbb131fdae81a5fcd07d12fc519ce6fc481500fbb7c077fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9cf5244f9305a69f9073b8ff8213c27f7e6f7f4f7e43a7df6ba45b7f6b1a46cf6775773f65a6128f60d202bf5fca222f589f083f50052a3f4eb2b32f4ea3e47f4d53b27f4c26ffbf4a87c20f42ebc7ef3481209f2d2750bf2cdd8a2f110d2ecf0fa02bdf0f93e04f0ca0198f0c94cbff09d6ea6f09436ceefa70086ef7f5168ef56e089ee7ae469
  | 9, 0 => 0xfbb07c3ff4ea3e47dec9a6b6dac79d07d292fa8ecbc2a3a1c439c78cc2f82f95be137c31b2f317faac905a35aa179779a31aba40a11191f49222e7707b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d475dbbe83dd5d1c12eaf1240227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2cc020a6020070119154c0400000aa8a10080000000000050022a4c02a60200000d815481c006e9300a9808000000040109001b2401286020075580414c04008c9004a1808010526015301000000018820c0065455200c04002a9300a980800d945514301001380a8246020015580414c040000000000010001e26015301003b2401286020067015414c040062b0082980c65d5200944010000000000009952705520100400000a80890280000000000030000000188204000000010040c002e1300a9808000000000000
  | 1 => 0x20020e0000109420804000002a07100800000000000100000000000120000080018804000000001082800000180e201000000001c20a0072119154c04004e0aa401808009915011305002024c02a6020046498054c04004e02a071808009c05406301000000000000c000005804880400e020a091808010d26015301002124c02a602000000030041400caa2a40180801c04140e301000000008020a0031498054c0400000000000380059260153010002c4c02a602000000000002000ea9004a1808011d26015301
  | 2 => 0xa8244020000055058804000022a8a1008000000095107000000000c20e000000e048804000018a2a9008000005812201000000002220a000001a20080400002320a9008000036494201000000d0aa4020000000028414000000c09100800004341220100000ca804402000018405880400001b24010080000000c410700000c08aa4020000119250804000021209100800002000e201000000001c2020000059450804000000003082800002601520100000ca9004020000098008804000020a05100800000000000a
  | 3 => 0xaa2020000180058804000002c031008000060109201000002082a402000004103880400000000b0838000036514201000000002a20e000000045040400002322a9008000040480201000000a90a402000001902880400000aa051008000000055107000000028220e0000115028804000010a071008000040415201000002a804402000001501880400003004a9008000045402201000008081c4020000080048804000000009082800000000a107000000b20a40200001050088040000000070838000040406201
  | 4 => 0xa828402000010520080400000aa40100800000550520100000c010a4020000015154804000020a07100800003140a201000002a81c40200000c500880400000b2091008000005855201000002c9284020000041048804000000040882800001550d201000000010a20a00000160288040000004051008000015509201000000ca28402000001600880400000b20a1008000021412201000004ca284020000016200804000021240100800000001210700000c020a4020000101048804000002c8a9008000000012101
  | 5 => 0xa82c4020000080250804000002c07100800000080e201000000301440200001181548040000300649008000045412201000000100c40200000c9200804000012a4a100800004340a2010000084814402000010d008804000000040080800004240220100000208aa40200001844048040000202801008000045480201000000d02a4020000015454804000010a2a9008000041412201000008a81c402000005540480400000000b0808000045406201000008c900402000001631480400000aa091008000036455201
  | 6 => 0x8298a402000010d200804000002a869008000006905201000000aa124020000109038804000002c209008000043406201000008480c402000001621480400000aa8a900800000590120100000c221240200000c504880400001302a900800004040a20100000629004020000101008804000020a2a90080000054c5201000000502440200000192508040000004091008000020480201000002c82a402000008002880400001322a9008000060055201000000b21a4020000015028804000002c84900800000280e201
  | 7 => 0x31440400000004a080800000010d101000000008220200000000504040000000840808000000081101000000020a202000000032440400000006a88080000000851010000000182202000000025440400000008488080000001151010000000200202000000005440400000000508080000000021010000000202202000000001840400003200b1008000063115201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x802080000080008070605000402000303000202000001
  | 6, 0 => 0x1b03140b1a0c101918171316000015041005051413120411100f0e0d0c0b0a09
  | 6, 1 => 0x415211c12131311040c200713171f1e13040b130d1315041c04191d12111c13
  | 6, 2 => 0x1311031a0311211c002326000725000524220c07130417030313232200131504
  | 6, 3 => 0x52e2d2c002b0413041a231c1304000413030421002a29031b28030400031227
  | 6, 4 => 0x331130f05333013130d0f03050032030304130231000704310207302f2a0323
  | 6, 5 => 0x413350407340f040305042507001a3103131007130413030404181a03000704
  | 6, 6 => 0x1937073600
  | 7, 0 => 0x7463b451c3b2f452f444043004241403f3b3e04043b2f3d393c0d3b2f3a3938
  | 7, 1 => 0x52131a514c402f2f004c0d0d504c1c3d4f4e4d0d440d2a274c4b4a2f49484744
  | 7, 2 => 0x523c3c5a592f2f040403582f0757252f040d1c251c5605045554482f532f4c0d
  | 7, 3 => 0x4641c632f624d2f2f002f513b1c6160275f445e1c3c1c5d03002f5c2f5b3707
  | 7, 4 => 0x654f5f0d0d576c4a6b6a2f1c694a4407682f2f5a524146671c3c381366130465
  | 7, 5 => 0x7675002f041a540d1c663b275a743d1c733b3a2f72077100700d6f3c446e046d
  | 7, 6 => 0x43c44253b0d2f4e7a79373b781c043b0d3c2f4813222f3b0d77042f044c0044
  | 7, 7 => 0x3b80047f00003c07617e0d563b5c1c1c07632f7737705a043b7d7c047b0d5b40
  | 7, 8 => 0x1c8584443b0d525c833b4d703d8200075104712f5e25073c22075d812f446b3c
  | 7, 9 => 0x278d8c8b0d0d3b045f533b04692a1a8a2f7744220d4c483b895d575a88258786
  | 7, 10 => 0x2f5b04440d1c939204833b569190668f2f25041c0d0472043b250d1c8404048e
  | 7, 11 => 0x44252f7e845a0d3b0d4058043b0d007c0045044d07951c3b0007947839255d
  | 7, 12 => 0x49a993c4c72572f044c07759837008a22971c5f3b3b3b0d2f69002f1a0d0496
  | 7, 13 => 0x42557713c839d049757871c04043e2f9c9b2f3f527e6b1c664083052f8e0704
  | 7, 14 => 0x37e042504649f2f4c2f6b7c1c572780650444270d8d3b8b1c9e2f04782f523c
  | 7, 15 => 0x2f2f7299a544a41a8300702fa3251c3ba22f072f044665a11c930d2f1371a01a
  | 7, 16 => 0x378a2f97a9130707a861041c5ca70d079c2f3b044c131c2f3b1c94a14487a604
  | 7, 17 => 0xad3c04ac9b37075e7e048e2fab5b04229a0725000d2f9e3b1aaa1c0d8d378b07
  | 7, 18 => 0xb3b2448304b13c072fb03c44af0d00252f640d2f472f930d9d2f1a2fae610d1c
  | 7, 19 => 0x44c65a84c138a972f4d4407053c8079b440373c40842f13070d009f073b0d2f
  | 7, 20 => 0x252f3bbbb1057e9da1ba57074c9b79b92fb8722f1c7db70db61c8e3cb59a0404
  | 7, 21 => 0x13042f1c852f2f9f3b0dabc1c01cbf133b444cbe2f0425bdbc2f3c071c04043c
  | 7, 22 => 0x89c7392f13222f4452613b4484c6c00405043b253bc58603bcc41cc32f2a0dc2
  | 7, 23 => 0x80bdad0dcb04ca1c0704270d40c92f221c7d45a10dc82f3b041c7257561c000d
  | 7, 24 => 0x3c7e2f442fcf0d58c939b9971cce3c40b7bfb60d3c1c442fb5abcd4e0d2fcc2f
  | 7, 25 => 0x427c3e856597049dc0d1a52f2f0404003cbe2f4403bc0dcb4586d03bbd9a5bbb
  | 7, 26 => 0x89b59d0d0d641c4dc644000d043b042f3b6558445c138005279a3775070dc243
  | 7, 27 => 0xac4c0704d52f8a5865d4073c7e7dd383c82553132fd23b2fb90daa4e0404b62f
  | 7, 28 => 0x3b040d44390d61c0043ca10dbdd6228e3c04ad3b2fca7904be654064255b04bc
  | 7, 29 => 0x2fcb86043b4a1c22072f1c137004d777460004453b2fc92fc2043704bf257785
  | 7, 30 => 0x43c042f3b0743420454dc3edb3c3bc82500774cda3b04d9a12f4fd8724004c6
  | 7, 31 => 0xe0c93b0765044e043bbf3bdf440084de3b40133b79bd4d44ad04a53cca85dd1c
  | 7, 32 => 0xd3c710462043b3ccd052f04845e6bcb6a861ce158042f042f380d53
  | 8, 0 => 0x3b25e880252547a5e4e7e63b3b1ce43ca547e51c1c3c3b1ce4e325473ce245
  | 8, 1 => 0x3b61652f0d37e425e879b1e25bea3be5072f3b040de3b13b3c471ce63ce4e9a5
  | 8, 2 => 0x2f04277fec80e5047f1c2f005ca5e6e4571ceb3c041c0d7f254004471ce5522f
  | 8, 3 => 0x79ee252fede480e62547253c25802525a5e5e3803c402fe2043b1ce42fb1e81c
  | 8, 4 => 0x2225803ce73765ea3c3ca5801ca579b16107400425ef5be51c2fa5e4e65c1c25
  | 8, 5 => 0x3c1c0d475b401c253c1c2f0deb3c1c3be53bef071c2fe3a5f02f1c3c22841c00
  | 8, 6 => 0x3b2fe23bb1617f802f792fed2f3b1c0df27f1c1c3c5ba5e4e61cf1b12f252525
  | 8, 7 => 0x4776e41c252ff404e6ebe52504e664ef1c251c7f4547ec25043b255ceaf37fe2
  | 8, 8 => 0x27e47f5b3b0077474c2f801cf479572f073c1c9170e22f520425b1e7042f80b1
  | 8, 9 => 0x2547e6f12564ed3bb1251ce525ef3c1ceee57fe23c6104f1e4000465e61c1c3c
  | 8, 10 => 0x702fe21ce90d642547ec5b3cb12525e700801c3be68f7ff580801c3c0404e277
  | 8, 11 => 0x2ff1047907b1e21c2fe57776e94c371c3b04ef843b3b2f61e6ea3c072f7fb13b
  | 8, 12 => 0x3ce83b647f7f041c043c3ce63b2fb145b104ed2547f080efa5393c3be6a504f2
  | 8, 13 => 0x76e470a584e6253b25253b1ce4070422e63c2579b180eef6252fb1f62547ec04
  | 8, 14 => 0x7f253b2f452f041c2f2f80652fe9390477043c4c3be5b13b040404f5b1e50d80
  | 8, 15 => 0x255225f52fa5e4801ca52570e625042f3b3bf0253b07eef3f2801c2fe53b3764
  | 8, 16 => 0x5ce5a5041c3b2f0d1c651c3be53c1c00f67f00e957e2771ce4e54c7f84043bb1
  | 8, 17 => 0x43ce2e57f452f611c04700de22564041ce47ff039f4043b253b2f1ce61cf2e2
  | 8, 18 => 0x4c2f007f37ef3b0d3b1ce6253ca5e6f670471cebf325253b253b2f0da584473b
  | 8, 19 => 0x70a53bf5256500257f0d2f1ce5e37f045ca5e43cb11c2fe4763ca5b10d25772f
  | 8, 20 => 0xe4045780040d2f25841c043b7f5207f4e62f0425e20077004c25453b7f072f07
  | 8, 21 => 0xd3b805747003b2f25045cec2fe504e807e2f31ce500277f2fa51c2f042f800d
  | 8, 22 => 0x5725801c04e52f253b1c520440473cb1e5043be4f43cf6a52fe4a5250de6844c
  | 8, 23 => 0x5c25041c1c1c27253961f31c392537a53b045b04
  | 9, 0 => 0x1c25253c3c3c3c253c3c1c253c3c3c3c3c1c3c3c3c1c3c1c253c3c25
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_112 roots_112 4 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 2 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 3 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 5 => checkCutEntry dom_122 roots_122 7 s ws hint
  | 6 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 7 => checkCutEntry dom_111 roots_111 8 s ws hint
  | 8 => checkCutEntry dom_106 roots_106 5 s ws hint
  | 9 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 10 => checkCutEntry dom_110 roots_110 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_112 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_106 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 119 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 119 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_560 : ∀ i, 560 ≤ i → i < 575 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 560 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 575 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 416 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 36 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 4 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 36 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920938458759454847336016035840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101428__k11_aux

theorem PEqualNP.Outside.V_meta_101428__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759454847336016035840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938458759454847336016035840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101428__k11_aux.upper, PEqualNP.Outside.V_meta_101428__k11_aux.lower⟩
